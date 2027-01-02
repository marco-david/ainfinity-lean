//! The arithmetic of matrices over the KLRW algebra, and complexes of summands with an
//! augmentation.

use super::class::Class;
use super::modular::{plus, times, PRIME};
use super::thick::{expand, idempotent, Runs};
use crate::algebra::{residue, Algebra, FirstFactor};
use crate::grading::{Deg, Multigrading};
use crate::types::{Elt, Op, State, Strand, Word};
use crate::MinusculeWeight;
use std::collections::BTreeMap;
use std::sync::Arc;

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
    /// The degrees of the crossings, by the numbers of the strands.
    links: [[i8; 2 * LABELS]; 2 * LABELS],
}

/// A bound for the numbers of the labels and of the red strands.
const LABELS: usize = 16;

/// The number of a strand.
fn number(s: Strand) -> usize {
    match s {
        Strand::Black(c) => c as usize,
        Strand::Red(m) => LABELS + m as usize,
    }
}

impl Calculus {
    /// The arithmetic for two red strands with the given labels.
    pub fn new(wt: &MinusculeWeight, reds: [u8; 2]) -> Calculus {
        let alg = Algebra::new(&wt.diagram, &reds).modulo(PRIME);
        let grad = Multigrading::new(wt, &reds);
        assert!(wt.diagram.rank < LABELS, "the rank is too large");
        let black = (1..=wt.diagram.rank as u8).map(Strand::Black);
        let all: Vec<Strand> = black.chain([0, 1].map(Strand::Red)).collect();
        let mut links = [[0; 2 * LABELS]; 2 * LABELS];
        for (&a, &b) in all.iter().flat_map(|a| all.iter().map(move |b| (a, b))) {
            links[number(a)][number(b)] = grad.cross(a, b)[0] as i8;
        }
        Calculus { alg, grad, wt: wt.clone(), links }
    }

    /// The degree of the crossing of two strands: 0 if they do not interact.
    #[inline]
    pub fn link(&self, a: Strand, b: Strand) -> i32 {
        self.links[number(a)][number(b)] as i32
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

    /// The degree of an element that is not 0, up to monomials in the parameters.
    pub fn degree(&self, st: &[Strand], x: &Elt) -> Deg {
        self.grad.class(&self.grad.ops(st, &x.terms()[0].0))
    }
}

/// The projective module of an idempotent of a state.
#[derive(Clone)]
pub struct Object {
    /// The runs of the state, with which the idempotent `idem` is a part of that of the runs.
    pub runs: Runs,
    /// The state.
    pub state: State,
    /// The idempotent.
    pub idem: Elt,
    /// Whether the idempotent is that of the runs.
    pub whole: bool,
    /// The object as a sum of runs, if it is known.
    pub class: Option<Class>,
}

impl Object {
    /// The object of the idempotent of some runs.
    pub fn of_runs(calc: &mut Calculus, runs: Runs) -> Object {
        let idem = idempotent(calc, &runs);
        let class = Some(Class::of_runs(runs.clone()));
        Object { state: expand(&runs), idem, whole: true, class, runs }
    }

    /// The object with further strands on the two sides.
    pub fn place(&self, before: &[Strand], after: &[Strand]) -> Object {
        let single = |s: &[Strand]| s.iter().map(|&s| (s, 1)).collect::<Runs>();
        let place = |runs: &Runs| [single(before), runs.clone(), single(after)].concat();
        Object {
            runs: place(&self.runs),
            class: self.class.as_ref().map(|c| c.map(place)),
            state: [before, &self.state, after].concat(),
            idem: moved(&self.idem, before.len()),
            whole: self.whole,
        }
    }
}

/// A summand of a complex.
#[derive(Clone, Copy)]
pub struct Summand {
    /// The number of the object.
    pub object: u32,
    /// The homological degree.
    pub h: u32,
    /// The degree of an element from the summand to the state of the block.
    pub shift: Deg,
}

/// A complex of summands with an augmentation to the module of the state `point`, and a lift of the
/// generator of this module.
#[derive(Clone)]
pub struct Block {
    /// The state of the module that is resolved.
    pub point: State,
    /// The objects of the summands.
    pub objects: Vec<Arc<Object>>,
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
        let runs: Runs = point.iter().map(|&s| (s, 1)).collect();
        let class = Some(Class::of_runs(runs.clone()));
        let object = Object { runs, state: point.clone(), idem: one(), whole: true, class };
        let line = Line::from([(0, one())]);
        Block {
            point,
            objects: vec![Arc::new(object)],
            summands: vec![Summand { object: 0, h: 0, shift: Deg::ZERO }],
            d: vec![Line::new()],
            u: line.clone(),
            v: line,
        }
    }

    /// The object of a summand.
    pub fn object(&self, a: usize) -> &Object {
        &self.objects[self.summands[a].object as usize]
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
        let line = |l: &Line| l.iter().map(|(&b, x)| (b, moved(x, before.len()))).collect();
        Block {
            point: [before, &self.point, after].concat(),
            objects: self.objects.iter().map(|x| Arc::new(x.place(before, after))).collect(),
            summands: self.summands.clone(),
            d: self.d.iter().map(line).collect(),
            u: line(&self.u),
            v: line(&self.v),
        }
    }

    /// The cone of the chain map `f` from `left` to `self`, given by its rows.  The summands of
    /// `self` come first.
    pub fn cone(mut self, left: Block, f: &[Line]) -> Block {
        let (n, objects) = (self.len() as u32, self.objects.len() as u32);
        self.objects.extend(left.objects);
        for ((s, row), f) in left.summands.into_iter().zip(left.d).zip(f) {
            let sign = if s.h % 2 == 0 { 1 } else { -1 };
            let mut out: Line = row.into_iter().map(|(b, x)| (n + b, x)).collect();
            f.iter().for_each(|(&b, x)| add_to(&mut out, b, x.clone(), sign));
            self.summands.push(Summand { h: s.h + 1, object: objects + s.object, ..s });
            self.d.push(out);
        }
        self
    }

    /// The product of two blocks side by side, where the states of `second` have no common red
    /// strand with those of `first`.  The summand `(a, b)` has the number `a * second.len() + b`,
    /// and the differential is `d ; 1 + (-1)^h 1 ; d`.
    pub fn product(calc: &mut Calculus, first: &Block, second: &Block) -> Block {
        let (by, n) = (first.point.len(), second.len() as u32);
        let second = second.place(&first.point, &[]);
        let mut objects = Vec::with_capacity(first.objects.len() * second.objects.len());
        for x in &first.objects {
            for y in &second.objects {
                let state = [&x.state[..], &y.state[by..]].concat();
                objects.push(Arc::new(Object {
                    runs: [&x.runs[..], &y.runs[by..]].concat(),
                    idem: calc.mul(&state, &x.idem, &y.idem),
                    state,
                    whole: x.whole && y.whole,
                    class: x.class.as_ref().zip(y.class.as_ref()).map(|(x, y)| x.product(y, by)),
                }));
            }
        }
        let mut out = Block {
            point: [&first.point[..], &second.point[by..]].concat(),
            objects,
            summands: Vec::new(),
            d: Vec::new(),
            u: Line::new(),
            v: Line::new(),
        };
        for (a, s) in first.summands.iter().enumerate() {
            let sign = if s.h % 2 == 0 { 1 } else { -1 };
            for (b, t) in second.summands.iter().enumerate() {
                let object = s.object * second.objects.len() as u32 + t.object;
                let state = &out.objects[object as usize].state;
                let mut row = Line::new();
                for (&a2, x) in &first.d[a] {
                    row.insert(a2 * n + b as u32, calc.mul(state, x, &second.object(b).idem));
                }
                for (&b2, y) in &second.d[b] {
                    let y = calc.mul(state, &first.object(a).idem, y);
                    add_to(&mut row, a as u32 * n + b2, y, sign);
                }
                out.summands.push(Summand { object, h: s.h + t.h, shift: s.shift + t.shift });
                out.d.push(row);
            }
        }
        for (&a, x) in &first.u {
            for (&b, y) in &second.u {
                let xy = calc.mul(&out.object((a * n + b) as usize).state, x, y);
                out.u.insert(a * n + b, xy);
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
