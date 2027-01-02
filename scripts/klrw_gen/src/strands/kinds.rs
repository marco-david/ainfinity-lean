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
//! The kinds are found in two ways:
//!
//! * an object given by runs is a kind if the double cosets show that the identity is its only
//!   endomorphism of degree at most 0.  Candidates arise from the runs of `x` by moving one
//!   strand to another run of its label, several times;
//! * what is left of an object after all known kinds are split off is a new kind if the number of
//!   its endomorphisms of degree at most 0 is 1 ([`Class`]).  It is then given by the remaining
//!   idempotent of `x`.  If only sums of several unknown kinds are left, then other runs are tried
//!   in the same way ([`Search`]).
//!
//! Every use of the assumption is tested, modulo the prime: that the products are multiples of the
//! identity, and that what is left is a kind.  A failure gives an error.

use super::block::{add_scaled, combination, one, Calculus, Object};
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

/// A map between an object `x` with the idempotent `e` and a kind.
#[derive(Clone)]
pub struct Map {
    /// The map.
    pub map: Elt,
    /// An element whose product with `e`, on the side of `x`, is `map`; it is often shorter.
    pub short: Elt,
}

impl Map {
    /// Adds `c * y`.
    fn add_scaled(&mut self, y: &Map, c: i64) {
        add_scaled(&mut self.map, scaled(&y.map, c), 1);
        add_scaled(&mut self.short, scaled(&y.short, c), 1);
    }

    /// Uses the map as the short form if that is not shorter.
    fn shorten(&mut self) {
        let size = |x: &Elt| x.terms().iter().map(|t| 1 + t.0.len()).sum::<usize>();
        if size(&self.map) <= size(&self.short) {
            self.short = self.map.clone();
        }
    }

    fn scale(&mut self, c: i64) {
        self.map.map_coefficients(|x| times(x, c));
        self.short.map_coefficients(|x| times(x, c));
    }
}

/// A kind in an object `x`.
#[derive(Clone)]
pub struct Part {
    /// The number of the kind.
    pub kind: u32,
    /// The map from `x` to the kind.
    pub to: Map,
    /// The map from the kind to `x`; `from ; to` is the identity of the kind.
    pub from: Map,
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
    maps.into_iter().map(|m| m.1.map).collect()
}

/// The morphisms of [`morphisms`] with words `w`: the morphism is `x ; w ; y`, and the short form is
/// `x ; w`.
fn morphisms_with_words(
    calc: &mut Calculus,
    x: &Object,
    y: &Object,
    cosets: &Cosets,
    degree: i32,
    exact: Option<&Deg>,
) -> Vec<(Word, Map)> {
    let mut words = cosets.words(degree);
    if let Some(d) = exact {
        let d = calc.grad.class(d);
        words.retain(|w| calc.grad.class(&calc.grad.ops(&x.state, w)) == d);
    }
    if words.is_empty() {
        return Vec::new();
    }
    // the words are a basis if both objects are given by runs
    let most = match x.whole && y.whole {
        true => words.len(),
        false => x.class.dimensions(calc, &y.class, degree..=degree)[0] as usize,
    };
    let first = calc.first(&x.state, &x.idem);
    let (mut system, mut coordinates) = (Echelon::default(), Coordinates::default());
    let mut out = Vec::with_capacity(most);
    for w in words {
        if out.len() == most {
            break;
        }
        let short = calc.after(&first, &Elt::from_terms(vec![(w.clone(), 1)]));
        let map = if y.whole { short.clone() } else { calc.mul(&x.state, &short, &y.idem) };
        if !(x.whole && y.whole) {
            let rank = system.rank();
            system.push(rank as u32, &coordinates.of(&map));
            if system.rank() == rank {
                continue;
            }
        }
        out.push((w, Map { map, short }));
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
    to: Map,
    from: Map,
}

/// The least degrees of the morphisms to some fixed runs.
type Signature = [i8; 32];

/// The kinds that were found so far, for one collection of strands.
struct Kinds {
    list: Vec<Arc<Object>>,
    /// The signatures of the kinds.
    signatures: Vec<Signature>,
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
    /// What is left as a sum of runs, and its size.
    class: Class,
    size: i64,
    /// The number of kinds that were tried.
    tried: usize,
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
            from = morphisms_with_words(calc, kind, x, back, -d, None);
        }
        if to.is_empty() && from.is_empty() {
            return Ok(Vec::new());
        }
    }
    let degrees: Vec<Deg> = to.iter().map(|(_, z)| calc.degree(&x.state, &z.map)).collect();
    let shorten = |(w, Map { map, .. }): (Word, Map)| {
        let word = Elt::from_terms(vec![(w, 1)]);
        let short = if kind.whole { word } else { calc.mul(&x.state, &word, &kind.idem) };
        Map { map, short }
    };
    let mut to: Vec<Map> = to.into_iter().map(shorten).collect();
    let mut from: Vec<Map> = from.into_iter().map(|m| m.1).collect();
    // the matrix of the numbers `from ; to`
    let mut matrix: Vec<Vec<i64>> = Vec::with_capacity(from.len());
    for Map { map, .. } in &from {
        let degree = calc.grad.class(&-calc.degree(&kind.state, map));
        let y = calc.first(&kind.state, map);
        let mut row = vec![0; to.len()];
        for (j, z) in to.iter().enumerate().filter(|(j, _)| degrees[*j] == degree) {
            let c = multiple(&calc.after(&y, &z.short), &kind.idem);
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
            .min_by_key(|&(i, j)| (matrix[i][j].abs(), from[i].map.len() + to[j].map.len(), i, j));
        let Some((i, j)) = best else { return Ok(out) };
        let scale = inverse(matrix[i][j]);
        let (pivot, column): (Vec<i64>, Vec<i64>) =
            (matrix[i].clone(), matrix.iter().map(|row| row[j]).collect());
        let (y, mut z) = (from[i].clone(), to[j].clone());
        z.scale(scale);
        for (a, &c) in column.iter().enumerate().filter(|(a, c)| *a != i && **c != 0) {
            let c = times(c, -scale);
            from[a].add_scaled(&y, c);
            for (b, &p) in pivot.iter().enumerate() {
                matrix[a][b] = plus(matrix[a][b], times(c, p));
            }
        }
        for (b, &p) in pivot.iter().enumerate().filter(|(b, p)| *b != j && **p != 0) {
            to[b].add_scaled(&z, times(p, -1));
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
    /// does not occur if it has morphisms of smaller degree than `x` to some runs, and for `d > 0`
    /// only if it was found for `-d`.
    fn split_off(
        &self,
        calc: &mut Calculus,
        x: &Object,
        k: usize,
        rest: &mut Rest,
    ) -> Result<(), String> {
        if self.signatures[k].iter().zip(&rest.signature).any(|(a, b)| a < b) {
            return Ok(());
        }
        let kind = &self.list[k];
        let there = Cosets::new(calc, &x.runs, &kind.runs);
        let most = -there.least();
        if most < 0 {
            return Ok(());
        }
        // between runs the maps themselves are known at once
        let numbers = match kind.whole {
            true => vec![1; most as usize + 1],
            false => rest.class.dimensions(calc, &kind.class, -most..=0),
        };
        if numbers.iter().all(|&n| n == 0) {
            return Ok(());
        }
        let back = Cosets::new(calc, &kind.runs, &x.runs);
        let before = rest.parts.len();
        for d in (-most..=most).step_by(2) {
            let possible = match d <= 0 {
                true => numbers[(most + d) as usize] != 0,
                false => rest.parts[before..].iter().any(|p| p.0 == -d),
            };
            if !possible {
                continue;
            }
            for mut part in pairs(calc, x, (k as u32, kind), (&there, &back), d)? {
                self.correct(calc, x, d, &mut part, rest);
                rest.size -= rest.class.share(calc, &kind.class, d);
                rest.class.subtract(&kind.class, d);
                if rest.size < 0 {
                    return Err("an object has too many pieces".into());
                }
                rest.parts.push((d, part));
            }
        }
        Ok(())
    }

    /// Changes the maps of a new piece such that the products with the other pieces are 0.
    fn correct(&self, calc: &mut Calculus, x: &Object, d: i32, part: &mut Part, rest: &Rest) {
        let state = |k: u32| &self.list[k as usize].state;
        let own = state(part.kind);
        let (to, from) = (part.to.short.clone(), calc.first(own, &part.from.map));
        let mut change = [false; 2];
        // all other products have a negative degree
        for (e, p) in &rest.parts {
            if *e < d {
                let c = calc.mul(state(p.kind), &p.from.map, &to);
                change[0] |= !c.is_empty();
                add_scaled(&mut part.to.short, calc.mul(&x.state, &p.to.short, &c), -1);
            } else if *e > d {
                let c = calc.after(&from, &p.to.short);
                change[1] |= !c.is_empty();
                add_scaled(&mut part.from.short, calc.mul(own, &c, &p.from.short), -1);
            }
        }
        if change[0] {
            part.to.map = calc.mul(&x.state, &x.idem, &part.to.short);
        }
        if change[1] {
            part.from.map = calc.mul(own, &part.from.short, &x.idem);
        }
        part.to.shorten();
        part.from.shorten();
    }

    /// Splits off all kinds that were not tried.
    fn split_all(&self, calc: &mut Calculus, x: &Object, rest: &mut Rest) -> Result<(), String> {
        while rest.tried < self.list.len() && rest.size != 0 {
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
                if rest.size != 0 {
                    return Err("a kind has a proper part".into());
                }
                self.known.insert(runs.clone(), Known { kind: k, to: part.to, from: part.from });
                return Ok(());
            }
        }
        let kind = self.list.len() as u32;
        let to = Map { map: x.idem.clone(), short: one() };
        self.known.insert(runs.clone(), Known { kind, from: to.clone(), to });
        self.buckets.entry(signature).or_default().push(kind);
        self.signatures.push(signature);
        self.list.push(Arc::new(x));
        Ok(())
    }

    /// Adds what is left of `x` as a kind.
    fn add_rest(&mut self, calc: &mut Calculus, x: &Object, rest: &Rest) {
        let mut idem = x.idem.clone();
        for (_, part) in &rest.parts {
            add_scaled(&mut idem, calc.mul(&x.state, &part.to.map, &part.from.map), -1);
        }
        let least = |p: &Runs| rest.class.least(calc, p) as i8;
        self.signatures.push(std::array::from_fn(|i| self.probes.get(i).map_or(0, least)));
        let class = rest.class.clone();
        self.list.push(Arc::new(Object { idem, whole: false, class, ..x.clone() }));
    }

    /// The kind of an object, if it is given by runs that are a kind.
    fn as_kind(&self, calc: &mut Calculus, x: &Object) -> Option<Part> {
        let runs = arranged(calc, &x.runs);
        let known = self.known.get(&runs).filter(|_| x.whole)?;
        let word = exchange(calc, &x.runs);
        let back = calc.word(&expand(&runs), &word.iter().rev().copied().collect::<Word>());
        let word = Elt::from_terms(vec![(word, 1)]);
        let [map, short] = [&known.to.map, &known.to.short].map(|y| calc.mul(&x.state, &word, y));
        let to = Map { map, short };
        let state = &self.list[known.kind as usize].state;
        let [map, short] = [&known.from.map, &known.from.short].map(|y| calc.mul(state, y, &back));
        Some(Part { kind: known.kind, to, from: Map { map, short } })
    }
}

impl Rest {
    fn new(calc: &Calculus, object: usize, signature: Signature, x: &Object) -> Rest {
        let class = x.class.arranged(calc);
        let size = class.size(calc);
        Rest { object, signature, parts: Vec::new(), class, size, tried: 0 }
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
            kinds.split_all(calc, &objects[rest.object], rest)?;
            let occurs = |r: &Rest| r.class.may_contain(calc, &rest.class);
            Ok(rest.size == 1 && only.is_none_or(|list| list.iter().any(occurs)))
        };
        let new: Result<Vec<bool>, String> =
            waiting.par_iter_mut().map_init(|| calc.fresh(), split).collect();
        let before = self.list.len();
        for (rest, _) in waiting.iter_mut().zip(new?).filter(|x| x.1) {
            // it can be one of the kinds that were added just now
            let x = &objects[rest.object];
            self.split_all(calc, x, rest)?;
            if rest.size != 0 {
                self.add_rest(calc, x, rest);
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
            search.waiting.retain(|rest| rest.size != 0);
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
        for rest in waiting.iter_mut().filter(|rest| rest.size == 0) {
            let own = std::mem::take(&mut rest.parts);
            parts[rest.object] = own.into_iter().map(|p| p.1).collect();
        }
        waiting.retain(|rest| rest.size != 0);
        if !waiting.is_empty() && !new && !kinds.search(calc, objects, &waiting, &mut search)? {
            return Err("an object has a piece that was not found".into());
        }
    }
    Ok(Pieces { kinds: kinds.list, parts })
}
