//! Objects as sums of indecomposable pieces.
//!
//! A *kind* is an indecomposable object, up to isomorphisms and shifts of the degree.  [`split`]
//! writes every object of a list as a sum of shifted kinds, with the maps to the kinds and back.
//!
//! The method uses that, in normalized degrees, between two kinds there are no morphisms of
//! negative degree, and none of degree 0 but the multiples of the identity of a kind
//! (`docs/plan-type-e.md`, 11.36).  So for an object `x` and a kind `k` the products `y ; z` of
//! the maps `y : k -> x` of degree `-d` and `z : x -> k` of degree `d` are numbers, and the rank of
//! this matrix is the number of times that `k` occurs in `x` with the shift `d`.
//!
//! The kinds are found in three ways:
//!
//! * an object given by runs is a kind if the double cosets show that the identity is its only
//!   endomorphism of degree at most 0.  Candidates arise from the runs of `x` by moving one
//!   strand to another run of its label, several times;
//! * what is left of an object after all known kinds are split off is a new kind if the number of
//!   its endomorphisms of degree at most 0 is 1 ([`Class`]).  It is then given by the remaining
//!   idempotent of `x`.  If only sums of several unknown kinds are left, then other runs are tried
//!   in the same way ([`Search`]);
//! * if this does not help, then an endomorphism of degree 0 with two different eigenvalues gives
//!   a smaller idempotent ([`eigenpart`]).
//!
//! Every use of the assumption is tested, modulo the prime: that the products are multiples of the
//! identity, and that what is left is a kind.  A failure gives an error.

use super::block::{add_scaled, combination, Calculus, Object};
use super::class::Class;
use super::modular::{inverse, plus, times, Echelon, Vector};
use super::thick::{arranged, exchange, expand, joins, merged, Cosets, Runs};
use crate::grading::Deg;
use crate::types::{Elt, Strand, Word};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::Arc;

/// A kind in an object `x`.
#[derive(Clone)]
pub struct Part {
    /// The number of the kind.
    pub kind: u32,
    /// The map from `x` to the kind.
    pub to: Elt,
    /// The map from the kind to `x`; `from ; to` is the identity of the kind.
    pub from: Elt,
}

/// The pieces of the objects of a list.
pub struct Pieces {
    /// The kinds.
    pub kinds: Vec<Arc<Object>>,
    /// The parts of every object.
    pub parts: Vec<Vec<Part>>,
}

/// The coefficients of elements as vectors, with numbers for the words.
#[derive(Default)]
struct Coordinates(FxHashMap<Word, u32>);

impl Coordinates {
    fn of(&mut self, x: &Elt) -> Vector {
        let number = |w: &Word, map: &mut FxHashMap<Word, u32>| {
            let next = map.len() as u32;
            *map.entry(w.clone()).or_insert(next)
        };
        x.iter().map(|(w, c)| (number(w, &mut self.0), *c)).collect()
    }
}

/// A basis of the morphisms from `x` to `y` of a normalized degree, and with `exact` only those of
/// this multidegree, up to monomials in the parameters.
pub fn morphisms(
    calc: &mut Calculus,
    x: &Object,
    y: &Object,
    cosets: &Cosets,
    degree: i32,
    exact: Option<&Deg>,
) -> Vec<Elt> {
    let maps = morphisms_with_words(calc, x, y, cosets, degree, exact);
    maps.into_iter().map(|m| m.1).collect()
}

/// The morphisms of [`morphisms`] with words `w`: the morphism is `x ; w ; y`.
fn morphisms_with_words(
    calc: &mut Calculus,
    x: &Object,
    y: &Object,
    cosets: &Cosets,
    degree: i32,
    exact: Option<&Deg>,
) -> Vec<(Word, Elt)> {
    let mut words = cosets.words(degree);
    if let Some(d) = exact {
        let d = calc.grad.class(d);
        words.retain(|w| calc.grad.class(&calc.grad.ops(&x.state, w)) == d);
    }
    if words.is_empty() {
        return Vec::new();
    }
    // the words are a basis if both objects are given by runs; otherwise the number of elements of
    // a basis is known if the objects are known as sums of runs
    let most = match (&x.class, &y.class) {
        (Some(a), Some(b)) if !(x.whole && y.whole) => a.morphisms(calc, b, degree) as usize,
        _ => words.len(),
    };
    let first = calc.first(&x.state, &x.idem);
    let (mut system, mut coordinates) = (Echelon::default(), Coordinates::default());
    let mut out = Vec::with_capacity(most);
    for w in words {
        if out.len() == most {
            break;
        }
        let mut z = calc.after(&first, &Elt::from_terms(vec![(w.clone(), 1)]));
        if !y.whole {
            z = calc.mul(&x.state, &z, &y.idem);
        }
        if !(x.whole && y.whole) {
            let rank = system.rank();
            system.push(rank as u32, &coordinates.of(&z));
            if system.rank() == rank {
                continue;
            }
        }
        out.push((w, z));
    }
    out
}

/// The number `c` with `x = c * e`.
pub fn multiple(x: &Elt, e: &Elt) -> Option<i64> {
    if x.is_empty() {
        return Some(0);
    }
    let (word, c) = &e.terms()[0];
    let value = x.terms().iter().find(|t| t.0 == *word)?.1;
    let c = times(value, inverse(*c));
    let same = |((w, a), (v, b)): (&(Word, i64), &(Word, i64))| w == v && *a == times(c, *b);
    (x.len() == e.len() && x.iter().zip(e).all(same)).then_some(c)
}

/// Whether the identity is the only morphism of degree at most 0 of the object of some runs.
fn is_kind(calc: &Calculus, runs: &[(Strand, u8)]) -> bool {
    Cosets::new(calc, runs, runs).up_to(0).len() == 1
}

/// An isomorphism to a kind and its inverse.
struct Known {
    kind: u32,
    to: Elt,
    from: Elt,
}

/// The least degrees of the morphisms to some fixed runs.
type Signature = [i8; 32];

/// The kinds that were found so far, for one collection of strands.
struct Kinds {
    list: Vec<Arc<Object>>,
    /// The signatures of the kinds that are given by runs.
    signatures: Vec<Option<Signature>>,
    /// Isomorphisms from arranged runs to the kinds.
    known: FxHashMap<Runs, Known>,
    /// The runs for the signatures.
    probes: Vec<Runs>,
    /// The kinds that are given by runs, by their signatures.
    buckets: FxHashMap<Signature, Vec<u32>>,
}

/// An object of which some pieces are split off.
struct Rest {
    /// The number of the object, and its signature.
    object: usize,
    signature: Signature,
    /// The pieces with the degrees of the maps to them.
    parts: Vec<(i32, Part)>,
    /// The idempotent of what is left.
    left: Elt,
    /// What is left as a sum of runs, if it is known.
    class: Option<Class>,
    /// The number of kinds that were tried.
    tried: usize,
    /// Whether what is left is known not to be a kind.
    several: bool,
}

/// The occurrences of the kind `k` in `x` with the normalized degree `d`: pairs of maps, dual to
/// each other.
fn pairs(
    calc: &mut Calculus,
    x: &Object,
    (k, kind): (u32, &Object),
    (there, back): (&Cosets, &Cosets),
    d: i32,
) -> Result<Vec<Part>, String> {
    let (mut to, mut from) = (Vec::new(), Vec::new());
    // the maps of negative degree first: there are few, and often none
    for first in [d <= 0, d > 0] {
        if first {
            to = morphisms_with_words(calc, x, kind, there, d, None);
        } else {
            from = morphisms(calc, kind, x, back, -d, None);
        }
        if to.is_empty() && from.is_empty() {
            return Ok(Vec::new());
        }
    }
    let degrees: Vec<Deg> = to.iter().map(|(_, z)| calc.degree(&x.state, z)).collect();
    // `from` ends with the idempotent of `x`, so the words of `to` give the same products
    let short = |(w, z): &(Word, Elt)| match (x.whole, kind.whole) {
        (true, _) => z.clone(),
        (_, true) => Elt::from_terms(vec![(w.clone(), 1)]),
        _ => calc.mul(&x.state, &Elt::from_terms(vec![(w.clone(), 1)]), &kind.idem),
    };
    let short: Vec<Elt> = to.iter().map(short).collect();
    let mut to: Vec<Elt> = to.into_iter().map(|m| m.1).collect();
    // the matrix of the numbers `from ; to`
    let mut matrix: Vec<Vec<i64>> = Vec::with_capacity(from.len());
    for y in &from {
        let degree = calc.grad.class(&-calc.degree(&kind.state, y));
        let y = calc.first(&kind.state, y);
        let mut row = vec![0; to.len()];
        for (j, z) in short.iter().enumerate().filter(|(j, _)| degrees[*j] == degree) {
            let c = multiple(&calc.after(&y, z), &kind.idem);
            row[j] = c.ok_or("a kind has further endomorphisms of degree 0")?;
        }
        matrix.push(row);
    }
    let mut out = Vec::new();
    loop {
        // a unit of the integers if possible, then short maps
        let entries = (0..from.len()).flat_map(|i| (0..to.len()).map(move |j| (i, j)));
        let best = entries
            .filter(|&(i, j)| matrix[i][j] != 0)
            .min_by_key(|&(i, j)| (matrix[i][j].abs(), from[i].len() + to[j].len(), i, j));
        let Some((i, j)) = best else { return Ok(out) };
        let scale = inverse(matrix[i][j]);
        let (pivot, column): (Vec<i64>, Vec<i64>) =
            (matrix[i].clone(), matrix.iter().map(|row| row[j]).collect());
        let y = std::mem::take(&mut from[i]);
        let mut z = std::mem::take(&mut to[j]);
        z.map_coefficients(|c| times(c, scale));
        for (a, &c) in column.iter().enumerate().filter(|(a, c)| *a != i && **c != 0) {
            let c = times(c, -scale);
            add_scaled(&mut from[a], scaled(&y, c), 1);
            for (b, &p) in pivot.iter().enumerate() {
                matrix[a][b] = plus(matrix[a][b], times(c, p));
            }
        }
        for (b, &p) in pivot.iter().enumerate().filter(|(b, p)| *b != j && **p != 0) {
            add_scaled(&mut to[b], scaled(&z, times(p, -1)), 1);
        }
        matrix[i].iter_mut().for_each(|c| *c = 0);
        matrix.iter_mut().for_each(|row| row[j] = 0);
        out.push(Part { kind: k, to: z, from: y });
    }
}

impl Kinds {
    fn signature(&self, calc: &Calculus, runs: &Runs) -> Signature {
        let mut out = [0; 32];
        for (d, p) in out.iter_mut().zip(&self.probes) {
            *d = Cosets::new(calc, runs, p).least() as i8;
        }
        out
    }

    /// Splits off the kind `k`.  With the degree `d` it also occurs with the degree `-d`; so it
    /// does not occur if it has morphisms of smaller degree than `x` to some runs.
    fn split_off(
        &self,
        calc: &mut Calculus,
        x: &Object,
        k: usize,
        rest: &mut Rest,
    ) -> Result<(), String> {
        let less = |s: &Signature| s.iter().zip(&rest.signature).any(|(a, b)| a < b);
        if self.signatures[k].as_ref().is_some_and(less) {
            return Ok(());
        }
        let kind = &self.list[k];
        if let (false, Some(left), Some(class)) = (kind.whole, &rest.class, &kind.class) {
            if !left.may_contain(calc, class) {
                return Ok(());
            }
        }
        let there = Cosets::new(calc, &x.runs, &kind.runs);
        let most = -there.least();
        if most < 0 {
            return Ok(());
        }
        let back = Cosets::new(calc, &kind.runs, &x.runs);
        for d in (-most..=most).step_by(2) {
            for mut part in pairs(calc, x, (k as u32, kind), (&there, &back), d)? {
                self.correct(calc, x, d, &mut part, rest);
                let gone = calc.mul(&x.state, &part.to, &part.from);
                add_scaled(&mut rest.left, gone, -1);
                match (&mut rest.class, &kind.class) {
                    (Some(own), Some(class)) => own.subtract(class, d),
                    (own, _) => *own = None,
                }
                rest.several = false;
                rest.parts.push((d, part));
            }
        }
        Ok(())
    }

    /// Changes the maps of a new piece such that the products with the other pieces are 0.
    fn correct(&self, calc: &mut Calculus, x: &Object, d: i32, part: &mut Part, rest: &Rest) {
        let state = |k: u32| &self.list[k as usize].state;
        let own = state(part.kind);
        let (to, from) = (part.to.clone(), part.from.clone());
        // all other products have a negative degree
        for (e, p) in &rest.parts {
            if *e < d {
                let c = calc.mul(state(p.kind), &p.from, &to);
                add_scaled(&mut part.to, calc.mul(&x.state, &p.to, &c), -1);
            } else if *e > d {
                let c = calc.mul(own, &from, &p.to);
                add_scaled(&mut part.from, calc.mul(own, &c, &p.from), -1);
            }
        }
    }

    /// Splits off all kinds that were not tried.
    fn split_all(&self, calc: &mut Calculus, x: &Object, rest: &mut Rest) -> Result<(), String> {
        while rest.tried < self.list.len() && !rest.left.is_empty() {
            self.split_off(calc, x, rest.tried, rest)?;
            rest.tried += 1;
        }
        Ok(())
    }

    /// Adds the kind of arranged runs, unless it is isomorphic to a kind of the list.
    fn add(&mut self, calc: &mut Calculus, runs: &Runs) -> Result<(), String> {
        let x = Object::of_runs(calc, runs.clone());
        let signature = self.signature(calc, runs);
        let bucket = self.buckets.entry(signature).or_default().clone();
        for k in bucket {
            let mut rest = Rest::new(calc, 0, signature, &x);
            self.split_off(calc, &x, k as usize, &mut rest)?;
            if let Some((_, part)) = rest.parts.pop() {
                if !rest.left.is_empty() {
                    return Err("a kind has a proper part".into());
                }
                self.known.insert(runs.clone(), Known { kind: k, to: part.to, from: part.from });
                return Ok(());
            }
        }
        let kind = self.list.len() as u32;
        let (to, from) = (x.idem.clone(), x.idem.clone());
        self.known.insert(runs.clone(), Known { kind, to, from });
        self.buckets.entry(signature).or_default().push(kind);
        self.signatures.push(Some(signature));
        self.list.push(Arc::new(x));
        Ok(())
    }

    /// Adds the kind of a part of `x`.
    fn add_part(&mut self, x: &Object, idem: Elt, class: Option<Class>) {
        self.signatures.push(None);
        self.list.push(Arc::new(Object { idem, whole: false, class, ..x.clone() }));
    }

    /// The kind of an object, if it is given by runs that are a kind.
    fn as_kind(&self, calc: &mut Calculus, x: &Object) -> Option<Part> {
        let runs = arranged(calc, &x.runs);
        let known = self.known.get(&runs).filter(|_| x.whole)?;
        let word = exchange(calc, &x.runs);
        let back = calc.word(&expand(&runs), &word.iter().rev().copied().collect::<Word>());
        let to = calc.mul(&x.state, &Elt::from_terms(vec![(word, 1)]), &known.to);
        let from = calc.mul(&self.list[known.kind as usize].state, &known.from, &back);
        Some(Part { kind: known.kind, to, from })
    }
}

impl Rest {
    fn new(calc: &Calculus, object: usize, signature: Signature, x: &Object) -> Rest {
        let class = x.class.as_ref().map(|c| c.arranged(calc));
        let (parts, left) = (Vec::new(), x.idem.clone());
        Rest { object, signature, parts, left, class, tried: 0, several: false }
    }

    /// Whether the kind with the sum `k` may occur in what is left.
    fn may_contain(&self, calc: &Calculus, k: &Class) -> bool {
        self.class.as_ref().is_none_or(|left| left.may_contain(calc, k))
    }

    /// Whether what is left of `x` is a kind.
    fn is_kind(&mut self, calc: &mut Calculus, x: &Object) -> bool {
        if self.left.is_empty() || self.several {
            return false;
        }
        let kind = match &self.class {
            Some(class) => class.is_kind(calc),
            None => is_kind_part(calc, x, &self.left, &self.left),
        };
        self.several = !kind;
        kind
    }
}

/// The runs that are kinds and arise from the objects by moving strands to other runs of their
/// label.
fn candidates(calc: &Calculus, objects: &[Arc<Object>]) -> Vec<Runs> {
    let mut seen: FxHashSet<Runs> = FxHashSet::default();
    let mut list: Vec<Runs> = objects.iter().map(|x| merged(calc, &x.runs)).collect();
    list.retain(|runs| seen.insert(runs.clone()));
    let mut i = 0;
    while i < list.len() {
        let new = joins(calc, &list[i]);
        list.extend(new.into_iter().filter(|runs| seen.insert(runs.clone())));
        i += 1;
    }
    list.retain(|runs| is_kind(calc, runs));
    list
}

/// The search for runs that contain only one unknown kind, near to the runs of some objects.
#[derive(Default)]
struct Search {
    seen: FxHashSet<Runs>,
    /// The runs that were found and not used, with the number of endomorphisms of degree at most 0:
    /// the smallest first.
    found: BinaryHeap<Reverse<(i64, Runs)>>,
    /// Runs that contain unknown kinds.
    objects: Vec<Arc<Object>>,
    waiting: Vec<Rest>,
}

impl Search {
    /// Adds the runs of an object.
    fn add(&mut self, calc: &Calculus, runs: Runs) {
        if self.seen.insert(runs.clone()) {
            let numbers = Cosets::new(calc, &runs, &runs).numbers(0);
            self.found.push(Reverse((numbers[numbers.len() - 1], runs)));
        }
    }

    /// The next runs that are not kinds.
    fn next(&mut self, calc: &Calculus) -> Option<Runs> {
        loop {
            let Reverse((size, runs)) = self.found.pop()?;
            joins(calc, &runs).into_iter().for_each(|new| self.add(calc, new));
            if size > 1 {
                return Some(runs);
            }
        }
    }
}

/// Whether the part `p` of the idempotent `e` of `x` is a kind: whether there are no morphisms of
/// negative degree between `p` and `e`, and only the multiples of `p` as endomorphisms of degree 0.
/// The test uses one combination of the basis for each degree.
fn is_kind_part(calc: &mut Calculus, x: &Object, p: &Elt, e: &Elt) -> bool {
    let cosets = Cosets::new(calc, &x.runs, &x.runs);
    let mut seed = 1i64;
    for d in cosets.least()..=0 {
        let terms = cosets.words(d).into_iter().map(|w| {
            seed = times(seed, 48_271);
            (w, seed)
        });
        let y = Elt::from_terms(terms.collect());
        let (py, yp) = (calc.mul(&x.state, p, &y), calc.mul(&x.state, &y, p));
        let fine = if d == 0 {
            multiple(&calc.mul(&x.state, &py, p), p).is_some()
        } else {
            calc.mul(&x.state, &py, e).is_empty() && calc.mul(&x.state, e, &yp).is_empty()
        };
        if !fine {
            return false;
        }
    }
    true
}

/// A kind in the idempotent `e` of `x`, which is not a kind; `None` if none is found.
fn smaller(calc: &mut Calculus, x: &Object, e: &Elt) -> Option<Elt> {
    let words = Cosets::new(calc, &x.runs, &x.runs).words(0);
    let mut left = vec![e.clone()];
    while let Some(p) = left.pop() {
        for w in &words {
            let y = calc.mul(&x.state, &p, &Elt::from_terms(vec![(w.clone(), 1)]));
            let y = calc.mul(&x.state, &y, &p);
            let Some(q) = eigenpart(calc, &x.state, &p, &y) else { continue };
            let mut other = p.clone();
            add_scaled(&mut other, q.clone(), -1);
            for q in [q, other] {
                if is_kind_part(calc, x, &q, e) {
                    return Some(q);
                }
                left.push(q);
            }
            break;
        }
    }
    None
}

/// The quotient of a polynomial by `x - a`, and its value at `a`.  The coefficient of `x ^ j` is the
/// one with the number `j`.
fn divide(polynomial: &[i64], a: i64) -> (Vec<i64>, i64) {
    let mut quotient = vec![0; polynomial.len() - 1];
    let mut value = 0;
    for (j, &c) in polynomial.iter().enumerate().rev() {
        value = plus(times(value, a), c);
        if j > 0 {
            quotient[j - 1] = value;
        }
    }
    (quotient, value)
}

/// An idempotent in `e` that is a polynomial in the endomorphism `z` of `e`: the projection to the
/// part where `z - a` is nilpotent, for the first small fraction `a` for which this is not 0 and
/// not all of `e`.
fn eigenpart(calc: &mut Calculus, st: &[Strand], e: &Elt, z: &Elt) -> Option<Elt> {
    let (mut system, mut coordinates) = (Echelon::default(), Coordinates::default());
    let mut powers = vec![e.clone()];
    let minimal = loop {
        let (m, last) = (powers.len() - 1, &powers[powers.len() - 1]);
        let column = coordinates.of(last);
        if let Some(relation) = system.solve(&column) {
            let mut out = vec![0; m + 1];
            out[m] = 1;
            relation.iter().for_each(|&(j, c)| out[j as usize] = -c);
            break out;
        }
        system.push(m as u32, &column);
        powers.push(calc.mul(st, last, z));
    };
    let numbers = (1..=4).flat_map(|d| (0..=8).flat_map(move |n| [(n, d), (-n, d)]));
    for a in numbers.map(|(n, d)| times(n, inverse(d))) {
        let (mut rest, mut next) = (minimal.clone(), divide(&minimal, a));
        while next.1 == 0 {
            rest = next.0;
            next = divide(&rest, a);
        }
        if rest.len() == 1 || rest.len() == minimal.len() {
            continue;
        }
        let scale = inverse(next.1);
        let mut t = combination(powers.iter().zip(&rest).map(|(x, &c)| (x, times(c, scale))));
        // `t` is the projection plus a nilpotent element; 3 t^2 - 2 t^3 removes the latter
        loop {
            let square = calc.mul(st, &t, &t);
            if square == t {
                return Some(t);
            }
            let cube = calc.mul(st, &square, &t);
            t = combination([(&square, 3), (&cube, -2)]);
        }
    }
    None
}

/// The element `c * x`.
fn scaled(x: &Elt, c: i64) -> Elt {
    combination([(x, c)])
}

impl Kinds {
    /// The kinds that are given by runs and arise from the objects.
    fn of_runs(calc: &mut Calculus, objects: &[Arc<Object>]) -> Result<Kinds, String> {
        let probes = objects.iter().step_by(1 + objects.len() / 32);
        let mut kinds = Kinds {
            list: Vec::new(),
            signatures: Vec::new(),
            known: FxHashMap::default(),
            probes: probes.map(|x| x.runs.clone()).collect(),
            buckets: FxHashMap::default(),
        };
        for runs in candidates(calc, objects) {
            kinds.add(calc, &runs)?;
        }
        Ok(kinds)
    }

    /// Splits off all known kinds from some objects, and adds what is left of an object if it is a
    /// kind; with `only` just those that may occur in what is left of these objects.  Returns
    /// whether there is a new kind.
    fn extend(
        &mut self,
        calc: &mut Calculus,
        objects: &[Arc<Object>],
        waiting: &mut [Rest],
        only: Option<&[Rest]>,
    ) -> Result<bool, String> {
        let kinds = &*self;
        let split = |calc: &mut Calculus, rest: &mut Rest| {
            let x = &objects[rest.object];
            kinds.split_all(calc, x, rest)?;
            let wanted = |class: &Class| {
                only.is_none_or(|list| list.iter().any(|r| r.may_contain(calc, class)))
            };
            Ok(rest.class.as_ref().is_none_or(wanted) && rest.is_kind(calc, x))
        };
        let new: Result<Vec<bool>, String> =
            waiting.par_iter_mut().map_init(|| calc.fresh(), split).collect();
        let before = self.list.len();
        for (rest, _) in waiting.iter_mut().zip(new?).filter(|x| x.1) {
            // it can be one of the kinds that were added just now
            let x = &objects[rest.object];
            self.split_all(calc, x, rest)?;
            if !rest.left.is_empty() {
                self.add_part(x, rest.left.clone(), rest.class.clone());
                self.split_all(calc, x, rest)?;
            }
        }
        Ok(self.list.len() > before)
    }

    /// Adds kinds that occur in the waiting objects and are all that is left of some other runs.
    /// Returns whether there are any.
    fn search(
        &mut self,
        calc: &mut Calculus,
        objects: &[Arc<Object>],
        waiting: &[Rest],
        search: &mut Search,
    ) -> Result<bool, String> {
        for rest in waiting {
            search.add(calc, merged(calc, &objects[rest.object].runs));
        }
        loop {
            let before = self.list.len();
            self.extend(calc, &search.objects, &mut search.waiting, Some(waiting))?;
            search.waiting.retain(|rest| !rest.left.is_empty());
            if self.list.len() > before {
                return Ok(true);
            }
            let new: Vec<Runs> = std::iter::from_fn(|| search.next(calc)).take(64).collect();
            if new.is_empty() {
                return Ok(false);
            }
            for runs in new {
                let x = Object::of_runs(calc, runs);
                let signature = self.signature(calc, &x.runs);
                search.waiting.push(Rest::new(calc, search.objects.len(), signature, &x));
                search.objects.push(Arc::new(x));
            }
        }
    }
}

/// Writes every object of the list as a sum of kinds.  All objects must have the same strands.
pub fn split(calc: &mut Calculus, objects: &[Arc<Object>]) -> Result<Pieces, String> {
    let mut kinds = Kinds::of_runs(calc, objects)?;
    let mut parts: Vec<Vec<Part>> = vec![Vec::new(); objects.len()];
    let (mut waiting, mut search): (Vec<Rest>, Search) = Default::default();
    for (i, x) in objects.iter().enumerate() {
        match kinds.as_kind(calc, x) {
            Some(part) => parts[i].push(part),
            None => waiting.push(Rest::new(calc, i, kinds.signature(calc, &x.runs), x)),
        }
    }
    while !waiting.is_empty() {
        let new = kinds.extend(calc, objects, &mut waiting, None)?;
        for rest in waiting.iter_mut().filter(|r| r.left.is_empty()) {
            let own = std::mem::take(&mut rest.parts);
            parts[rest.object] = own.into_iter().map(|p| p.1).collect();
        }
        waiting.retain(|rest| !rest.left.is_empty());
        if !waiting.is_empty() && !new && !kinds.search(calc, objects, &waiting, &mut search)? {
            let part = waiting.iter().find_map(|rest| {
                let x = &objects[rest.object];
                Some((x, smaller(calc, x, &rest.left)?))
            });
            let (x, part) = part.ok_or("an object has a piece that was not found")?;
            kinds.add_part(x, part, None);
        }
    }
    Ok(Pieces { kinds: kinds.list, parts })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn division_of_polynomials() {
        // (x - 2) (x^2 + 3) = x^3 - 2 x^2 + 3 x - 6
        assert_eq!(divide(&[-6, 3, -2, 1], 2), (vec![3, 0, 1], 0));
        assert_eq!(divide(&[3, 0, 1], 2), (vec![2, 1], 7));
    }
}
