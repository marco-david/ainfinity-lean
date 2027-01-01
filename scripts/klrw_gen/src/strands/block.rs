//! The arithmetic of matrices over the KLRW algebra, and complexes of summands with an
//! augmentation.

use super::modular::{plus, times, PRIME};
use crate::algebra::{residue, Algebra, FirstFactor};
use crate::grading::{Deg, Multigrading};
use crate::types::{Elt, Op, State, Strand, Word};
use crate::MinusculeWeight;
use std::collections::BTreeMap;

/// A row or a column of a matrix: the entries that are not 0, by their index.
pub type Line = BTreeMap<u32, Elt>;

/// The identity: the empty word.
pub fn one() -> Elt {
    Elt::from_terms(vec![(Word::new(), 1)])
}

/// Whether `x` is the identity.
pub fn is_one(x: &Elt) -> bool {
    matches!(x.terms(), [(w, 1)] if w.is_empty())
}

/// Adds `c * y` to `x`.
pub fn add_scaled(x: &mut Elt, y: Elt, c: i64) {
    if x.is_empty() && c == 1 {
        *x = y;
    } else {
        x.absorb(y, c);
        x.map_coefficients(|c| residue(c, PRIME));
    }
}

/// Adds `c * y` to the entry `key` of a line; an entry that becomes 0 is left out.
pub fn add_to(line: &mut Line, key: u32, y: Elt, c: i64) {
    if y.is_empty() {
        return;
    }
    let x = line.entry(key).or_default();
    add_scaled(x, y, c);
    if x.is_empty() {
        line.remove(&key);
    }
}

/// The element with `by` strands added on the left.
pub fn moved(x: &Elt, by: usize) -> Elt {
    let word = |w: &Word| w.iter().map(|o| o.moved(by)).collect();
    Elt::from_terms(x.iter().map(|(w, c)| (word(w), *c)).collect())
}

/// The algebra modulo the prime with its multigrading.  Every thread needs its own copy.
pub struct Calculus {
    alg: Algebra,
    /// The multigrading.
    pub grad: Multigrading,
    wt: MinusculeWeight,
}

impl Calculus {
    /// The arithmetic for two red strands with the given labels.
    pub fn new(wt: &MinusculeWeight, reds: [u8; 2]) -> Calculus {
        let alg = Algebra::new(&wt.diagram, &reds).modulo(PRIME);
        Calculus { alg, grad: Multigrading::new(wt, &reds), wt: wt.clone() }
    }

    /// A copy with its own working memory.
    pub fn fresh(&self) -> Calculus {
        let reds = self.grad.red_labels();
        Calculus::new(&self.wt, [reds[0], reds[1]])
    }

    /// The normal form of a word from `st`.
    pub fn word(&mut self, st: &[Strand], word: &[Op]) -> Elt {
        self.alg.nf(st, word)
    }

    /// The product `x ; y`, for `x` from `st`.
    pub fn mul(&mut self, st: &[Strand], x: &Elt, y: &Elt) -> Elt {
        if x.is_empty() || y.is_empty() {
            return Elt::new();
        }
        if is_one(y) {
            return x.clone();
        }
        if is_one(x) {
            return y.clone();
        }
        self.alg.mul(st, x, y)
    }

    /// The element `x` from `st`, prepared for several products.
    pub fn first(&mut self, st: &[Strand], x: &Elt) -> FirstFactor {
        self.alg.first_factor(st, x.words(), 0)
    }

    /// The product `x ; y` for a prepared `x`.
    pub fn after(&mut self, x: &FirstFactor, y: &Elt) -> Elt {
        self.alg.times(x, y.words(), 0)
    }

    /// Adds `c * (x ; row)` to `out`, for `x` from `st`.
    pub fn mul_line(&mut self, st: &[Strand], x: &Elt, row: &Line, out: &mut Line, c: i64) {
        if is_one(x) {
            row.iter().for_each(|(&b, y)| add_to(out, b, y.clone(), c));
        } else if !row.is_empty() && !x.is_empty() {
            let x = self.first(st, x);
            for (&b, y) in row {
                let xy = self.after(&x, y);
                add_to(out, b, xy, c);
            }
        }
    }

    /// The degree of an element that is not 0.
    pub fn degree(&self, st: &[Strand], x: &Elt) -> Deg {
        self.grad.ops(st, &x.terms()[0].0)
    }
}

/// A summand of a complex: the projective module of an idempotent of a state.
#[derive(Clone)]
pub struct Summand {
    /// The state.
    pub state: State,
    /// The homological degree.
    pub h: u32,
    /// The idempotent.
    pub idem: Elt,
    /// The degree of an element from the summand to the state of the block.
    pub shift: Deg,
}

/// A complex of summands with an augmentation to the module of the state `point`, and a lift of the
/// generator of this module.
#[derive(Clone)]
pub struct Block {
    /// The state of the module that is resolved.
    pub point: State,
    /// The summands.
    pub summands: Vec<Summand>,
    /// The differential, by rows.
    pub d: Vec<Line>,
    /// The augmentation: for a summand of degree 0 an element to `point`.
    pub u: Line,
    /// The lift: for a summand of degree 0 an element from `point`.
    pub v: Line,
}

impl Block {
    /// The block with the one summand `point`.
    pub fn single(point: State) -> Block {
        let summand = Summand { state: point.clone(), h: 0, idem: one(), shift: Deg::ZERO };
        let line = Line::from([(0, one())]);
        Block { point, summands: vec![summand], d: vec![Line::new()], u: line.clone(), v: line }
    }

    /// The number of summands.
    pub fn len(&self) -> usize {
        self.summands.len()
    }

    /// Whether there are no summands.
    pub fn is_empty(&self) -> bool {
        self.summands.is_empty()
    }

    /// The largest homological degree.
    pub fn top(&self) -> u32 {
        self.summands.iter().map(|s| s.h).max().unwrap_or(0)
    }

    /// The block with the strands `before` and `after` added on the two sides of every state.
    pub fn place(&self, before: &[Strand], after: &[Strand]) -> Block {
        let state = |st: &[Strand]| [before, st, after].concat();
        let line = |l: &Line| l.iter().map(|(&b, x)| (b, moved(x, before.len()))).collect();
        let summand = |s: &Summand| Summand {
            state: state(&s.state),
            idem: moved(&s.idem, before.len()),
            ..s.clone()
        };
        Block {
            point: state(&self.point),
            summands: self.summands.iter().map(summand).collect(),
            d: self.d.iter().map(line).collect(),
            u: line(&self.u),
            v: line(&self.v),
        }
    }

    /// The cone of the chain map `f` from `left` to `self`, given by its rows.  The summands of
    /// `self` come first.
    pub fn cone(mut self, left: Block, f: &[Line]) -> Block {
        let n = self.len() as u32;
        for ((s, row), f) in left.summands.into_iter().zip(left.d).zip(f) {
            let sign = if s.h % 2 == 0 { 1 } else { -1 };
            let mut out: Line = row.into_iter().map(|(b, x)| (n + b, x)).collect();
            f.iter().for_each(|(&b, x)| add_to(&mut out, b, x.clone(), sign));
            self.summands.push(Summand { h: s.h + 1, ..s });
            self.d.push(out);
        }
        self
    }

    /// The product of two blocks side by side, where the states of `second` have no common red
    /// strand with those of `first`.  The summand `(a, b)` has the number `a * second.len() + b`,
    /// and the differential is `d ; 1 + (-1)^h 1 ; d`.
    pub fn product(calc: &mut Calculus, first: &Block, second: &Block) -> Block {
        let (by, n) = (first.point.len(), second.len() as u32);
        let second = Block { point: second.point.clone(), ..second.place(&first.point, &[]) };
        let mut out = Block {
            point: [&first.point[..], &second.point].concat(),
            summands: Vec::new(),
            d: Vec::new(),
            u: Line::new(),
            v: Line::new(),
        };
        for (a, s) in first.summands.iter().enumerate() {
            let sign = if s.h % 2 == 0 { 1 } else { -1 };
            for (b, t) in second.summands.iter().enumerate() {
                let state = [&s.state[..], &t.state[by..]].concat();
                let mut row = Line::new();
                for (&a2, x) in &first.d[a] {
                    row.insert(a2 * n + b as u32, calc.mul(&state, x, &t.idem));
                }
                for (&b2, y) in &second.d[b] {
                    let y = calc.mul(&state, &s.idem, y);
                    add_to(&mut row, a as u32 * n + b2, y, sign);
                }
                let idem = calc.mul(&state, &s.idem, &t.idem);
                let (h, shift) = (s.h + t.h, s.shift + t.shift);
                out.summands.push(Summand { state, h, idem, shift });
                out.d.push(row);
            }
        }
        for (&a, x) in &first.u {
            for (&b, y) in &second.u {
                let st = &out.summands[(a * n + b) as usize].state;
                out.u.insert(a * n + b, calc.mul(st, x, y));
            }
        }
        for (&a, x) in &first.v {
            for (&b, y) in &second.v {
                out.v.insert(a * n + b, calc.mul(&out.point, x, y));
            }
        }
        out
    }

    /// The columns of the differential: for every summand the sources of the components to it.
    pub fn sources(&self) -> Vec<Vec<u32>> {
        transposed(&self.d, self.len())
    }
}

/// For every column of a matrix with `n` columns the rows with an entry.
pub fn transposed(rows: &[Line], n: usize) -> Vec<Vec<u32>> {
    let mut out = vec![Vec::new(); n];
    for (a, row) in rows.iter().enumerate() {
        row.keys().for_each(|&b| out[b as usize].push(a as u32));
    }
    out
}

/// The sum of `x[i] * c[i]` for elements from one state.
pub fn combination<'a>(terms: impl IntoIterator<Item = (&'a Elt, i64)>) -> Elt {
    let mut out: BTreeMap<&Word, i64> = BTreeMap::new();
    for (x, c) in terms {
        for (w, y) in x {
            let z = out.entry(w).or_default();
            *z = plus(*z, times(c, *y));
        }
    }
    Elt::from_terms(out.into_iter().map(|(w, c)| (w.clone(), c)).collect())
}
