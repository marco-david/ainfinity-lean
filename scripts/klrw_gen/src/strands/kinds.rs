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
use smallvec::SmallVec;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};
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

/// A basis of the morphisms from `x` to `y` of a multidegree, up to monomials in the parameters,
/// with the normalized degree `degree`.
pub fn morphisms(
    calc: &mut Calculus,
    x: &Object,
    y: &Object,
    cosets: &Cosets,
    degree: i32,
    exact: &Deg,
) -> Vec<Elt> {
    let mut words = cosets.words(degree);
    let d = calc.grad.class(exact);
    words.retain(|w| calc.grad.class(&calc.grad.ops(&x.state, w)) == d);
    if words.is_empty() {
        return Vec::new();
    }
    // the words are a basis if both objects are given by runs
    let whole = x.whole && y.whole;
    let most = match whole {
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
        let mut map = calc.after(&first, &Elt::from_terms(vec![(w, 1)]));
        if !y.whole {
            map = calc.mul(&x.state, &map, &y.idem);
        }
        if !whole {
            let rank = system.rank();
            system.push(rank as u32, &coordinates.of(&map));
            if system.rank() == rank {
                continue;
            }
        }
        out.push(map);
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

/// The words that give maps between two objects, one of which is a kind.
struct Candidates<'a> {
    ends: [&'a Object; 2],
    /// Which of the two objects is the kind.
    kind: usize,
    words: Vec<Word>,
    /// The maps that were needed so far, with their degrees; `None` inside if a map is 0.
    maps: Vec<Option<Option<(Map, Deg)>>>,
    /// For every map the numbers by which the pairs found so far are subtracted.
    steps: Vec<SmallVec<[i64; 4]>>,
}

impl<'a> Candidates<'a> {
    /// The words of a normalized degree, the short ones first.
    fn new(ends: [&'a Object; 2], kind: usize, cosets: &Cosets, degree: i32) -> Candidates<'a> {
        let mut words = cosets.words(degree);
        words.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
        let n = words.len();
        Candidates { ends, kind, words, maps: vec![None; n], steps: vec![SmallVec::new(); n] }
    }

    /// Computes the map number `i`, and returns whether it is not 0.  The short form has only the
    /// idempotent of the kind.
    fn compute(&mut self, calc: &mut Calculus, i: usize) -> bool {
        if self.maps[i].is_none() {
            let [x, y] = self.ends;
            let word = Elt::from_terms(vec![(self.words[i].clone(), 1)]);
            let after = |calc: &mut Calculus, map: Elt| match y.whole {
                true => map,
                false => calc.mul(&x.state, &map, &y.idem),
            };
            let (map, short) = if self.kind == 0 {
                let short = calc.mul(&x.state, &x.idem, &word);
                (after(calc, short.clone()), short)
            } else {
                let short = after(calc, word);
                (calc.mul(&x.state, &x.idem, &short), short)
            };
            let degree = (!map.is_empty()).then(|| calc.degree(&x.state, &map));
            self.maps[i] = Some(degree.map(|d| (Map { map, short }, d)));
        }
        matches!(self.maps[i], Some(Some(_)))
    }

    fn map(&self, i: usize) -> &(Map, Deg) {
        self.maps[i].as_ref().and_then(|m| m.as_ref()).expect("the map was computed")
    }
}

/// The products of the maps from a kind to an object with the maps back.  They are multiples of the
/// identity of the kind, so they form a matrix of numbers.  Its rank is the number of occurrences
/// of the kind, and its entries are computed only until there are enough pivots.
struct Pairing<'a> {
    kind: &'a Object,
    from: Candidates<'a>,
    to: Candidates<'a>,
    numbers: FxHashMap<(usize, usize), i64>,
    /// The pivots: the numbers of the two maps, and the entry after the steps before.
    pivots: Vec<(usize, usize, i64)>,
}

impl Pairing<'_> {
    /// The product of the map number `i` from the kind with the map number `j` to it.
    fn number(&mut self, calc: &mut Calculus, i: usize, j: usize) -> Result<i64, String> {
        if let Some(&c) = self.numbers.get(&(i, j)) {
            return Ok(c);
        }
        let (kind, (y, e), (z, f)) = (self.kind, self.from.map(i), self.to.map(j));
        let product = if calc.grad.class(&(*e + *f)) != Deg::ZERO {
            Elt::new()
        } else if y.map.len() * z.short.len() <= y.short.len() * z.map.len() {
            calc.mul(&kind.state, &y.map, &z.short)
        } else {
            calc.mul(&kind.state, &y.short, &z.map)
        };
        let c = multiple(&product, &kind.idem);
        let c = c.ok_or("a kind has further endomorphisms of degree 0")?;
        self.numbers.insert((i, j), c);
        Ok(c)
    }

    /// The entry of the matrix after the first `n` steps of the elimination.
    fn reduced(
        &mut self,
        calc: &mut Calculus,
        i: usize,
        j: usize,
        n: usize,
    ) -> Result<i64, String> {
        let c = self.number(calc, i, j)?;
        let steps = self.from.steps[i][..n].iter().zip(&self.to.steps[j]);
        Ok(steps.fold(c, |s, (a, b)| plus(s, times(*a, -*b))))
    }

    /// The next pivot.  Maps with short words come first, until there is an entry 1 or -1.
    fn pivot(&mut self, calc: &mut Calculus) -> Result<Option<(usize, usize, i64)>, String> {
        let (m, n) = (self.from.words.len(), self.to.words.len());
        let mut best: Option<(usize, usize, i64)> = None;
        let sums = if m == 0 || n == 0 { 0..0 } else { 0..m + n - 1 };
        for (i, j) in
            sums.flat_map(|s| ((s + 1).saturating_sub(n)..m.min(s + 1)).map(move |i| (i, s - i)))
        {
            let used = self.pivots.iter().any(|p| p.0 == i || p.1 == j);
            if used || !self.to.compute(calc, j) || !self.from.compute(calc, i) {
                continue;
            }
            for l in self.from.steps[i].len()..self.pivots.len() {
                let (_, b, c) = self.pivots[l];
                let step = times(self.reduced(calc, i, b, l)?, inverse(c));
                self.from.steps[i].push(step);
            }
            for l in self.to.steps[j].len()..self.pivots.len() {
                let step = self.reduced(calc, self.pivots[l].0, j, l)?;
                self.to.steps[j].push(step);
            }
            let c = self.reduced(calc, i, j, self.pivots.len())?;
            if c != 0 && best.is_none_or(|b| c.abs() < b.2.abs()) {
                best = Some((i, j, c));
            }
            if c.abs() == 1 {
                break;
            }
        }
        Ok(best)
    }
}

/// The occurrences of the kind `k` in `x` with the normalized degree `d`: pairs of maps, dual to
/// each other.  There are at most `most`.
fn pairs(
    calc: &mut Calculus,
    x: &Object,
    (k, kind): (u32, &Object),
    (there, back): (&Cosets, &Cosets),
    d: i32,
    most: usize,
) -> Result<Vec<Part>, String> {
    let to = Candidates::new([x, kind], 1, there, d);
    let from = Candidates::new([kind, x], 0, back, -d);
    let (numbers, pivots) = (FxHashMap::default(), Vec::new());
    let mut pairing = Pairing { kind, from, to, numbers, pivots };
    let mut out: Vec<Part> = Vec::new();
    while out.len() < most {
        let Some((i, j, c)) = pairing.pivot(calc)? else { break };
        let (mut y, mut z) = (pairing.from.map(i).0.clone(), pairing.to.map(j).0.clone());
        for (l, pair) in out.iter().enumerate() {
            y.add_scaled(&pair.from, times(-1, pairing.from.steps[i][l]));
            z.add_scaled(&pair.to, times(-1, pairing.to.steps[j][l]));
        }
        z.scale(inverse(c));
        pairing.pivots.push((i, j, c));
        out.push(Part { kind: k, to: z, from: y });
    }
    Ok(out)
}

impl Kinds {
    fn signature(&self, calc: &Calculus, runs: &Runs) -> Signature {
        let mut out = [0; 32];
        for (d, p) in out.iter_mut().zip(&self.probes) {
            *d = Cosets::new(calc, runs, p).least() as i8;
        }
        out
    }

    /// Splits off all occurrences of the given kinds.  A kind that occurs with the degree `d` also
    /// occurs with `-d`, so it does not occur if it has morphisms of smaller degree than `x` to
    /// some runs.
    ///
    /// The lowest degrees come first.  If all kinds in `x` are given, then the number of morphisms
    /// of degree `d` from what is left to a kind is the number of its occurrences: all other pieces
    /// have morphisms of larger degrees only.
    fn split_off(
        &self,
        calc: &mut Calculus,
        x: &Object,
        kinds: impl Iterator<Item = usize>,
        rest: &mut Rest,
    ) -> Result<(), String> {
        let mut waiting: BTreeMap<i32, Vec<(usize, Cosets)>> = BTreeMap::new();
        for k in kinds {
            if self.signatures[k].iter().zip(&rest.signature).any(|(a, b)| a < b) {
                continue;
            }
            let there = Cosets::new(calc, &x.runs, &self.list[k].runs);
            if there.least() <= 0 {
                waiting.entry(there.least()).or_default().push((k, there));
            }
        }
        while let Some((d, list)) = waiting.pop_first().filter(|_| rest.size != 0) {
            for (k, there) in list {
                let kind = &self.list[k];
                let most = rest.class.dimensions(calc, &kind.class, d..=d)[0] as usize;
                if most > 0 {
                    let back = Cosets::new(calc, &kind.runs, &x.runs);
                    let mut count = most;
                    for d in [d, -d].into_iter().take(if d == 0 { 1 } else { 2 }) {
                        let found = pairs(calc, x, (k as u32, kind), (&there, &back), d, count)?;
                        count = found.len();
                        for mut part in found {
                            self.correct(calc, x, d, &mut part, rest);
                            rest.size -= rest.class.share(calc, &kind.class, d);
                            rest.class.subtract(&kind.class, d);
                            if rest.size < 0 {
                                return Err("an object has too many pieces".into());
                            }
                            rest.parts.push((d, part));
                        }
                    }
                }
                if d + 2 <= 0 {
                    waiting.entry(d + 2).or_default().push((k, there));
                }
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
        let runs = |k: u32| &self.list[k as usize].runs;
        // all other products have a degree that is too small
        let zero = |calc: &Calculus, k: u32, l: u32, degree: i32| {
            degree < 0 || Cosets::new(calc, runs(k), runs(l)).least() > degree
        };
        for (e, p) in &rest.parts {
            if *e < d && !zero(calc, p.kind, part.kind, d - e) {
                let c = calc.mul(state(p.kind), &p.from.map, &to);
                change[0] |= !c.is_empty();
                add_scaled(&mut part.to.short, calc.mul(&x.state, &p.to.short, &c), -1);
            } else if *e > d && !zero(calc, part.kind, p.kind, e - d) {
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
        let before = std::mem::replace(&mut rest.tried, self.list.len());
        self.split_off(calc, x, before..self.list.len(), rest)
    }

    /// Adds the kind of arranged runs, unless it is isomorphic to a kind of the list.
    fn add(&mut self, calc: &mut Calculus, runs: &Runs) -> Result<(), String> {
        let x = Object::of_runs(calc, runs.clone());
        let signature = self.signature(calc, runs);
        let bucket = self.buckets.entry(signature).or_default().clone();
        for k in bucket {
            let mut rest = Rest::new(calc, 0, signature, &x);
            self.split_off(calc, &x, std::iter::once(k as usize), &mut rest)?;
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
