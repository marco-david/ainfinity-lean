//! Smaller retracts of a complex by cancellation.
//!
//! Let `x` be a component of the differential from the summand `a` to the summand `b`, and let `y`
//! be an element back with `p = x ; y` and `q = y ; x` idempotent and `y = y ; p`.  Then `x` is an
//! isomorphism between the parts `p` of `a` and `q` of `b`, and these parts can be removed.  With
//! `r = 1 - p - q`, the projections are `r ; (1 - d ; y)` and `(1 - y ; d) ; r`, and the new
//! differential is `r ; (d - d ; y ; d) ; r`.
//!
//! Such a `y` exists if and only if `x` is not in the radical.  It is found from the basis
//! elements `w` of degree 0 back from `b` to `a`: if all products `x ; w` are nilpotent, then `x`
//! is in the radical.  Indeed, nilpotent elements of a finite-dimensional algebra have trace 0 in
//! every module, and a right ideal on which all traces vanish is nilpotent (in characteristic 0,
//! or if the prime is larger than the dimensions).  If `x ; w` is not nilpotent, a polynomial in
//! it is the idempotent `p`.  So at the end every component is in the radical.  This is an
//! argument on paper for the complex modulo the prime: neither this program nor Lean tests that
//! the complex is minimal.

use super::block::{add_scaled, add_to, combination, one, Block, Calculus, Line};
use super::modular::{fraction, inverse, times, Echelon, Vector};
use crate::basis::hom_basis;
use crate::types::{Elt, Strand, Word};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

/// A smaller block `small` with the chain maps `f` to the given block and `g` back, `f ; g = 1`,
/// and the row `h` with `v ; f + h ; d = v'` for the lifts `v` of `small` and `v'` of the given
/// block.
pub struct Retract {
    /// The smaller block.
    pub small: Block,
    /// The rows of the map to the given block.
    pub f: Vec<Line>,
    /// The rows of the map from the given block.
    pub g: Vec<Line>,
    /// The row by whose boundary the lifts differ.
    pub h: Line,
}

/// What a cancellation did.
#[derive(Clone, Copy, Default, Debug)]
pub struct Counts {
    /// The cancelled components between two whole summands.
    pub whole: usize,
    /// The other cancelled components: a proper part of a summand is removed.
    pub parts: usize,
    /// The components that were tested.
    pub tested: usize,
}

/// The parts of two summands between which a component is an isomorphism.
struct Iso {
    p: Elt,
    y: Elt,
    q: Elt,
}

/// The working data: the differential by rows with the sources of its columns, `f` by rows and `g`
/// by columns.
struct Work<'a> {
    calc: &'a mut Calculus,
    big: &'a Block,
    idems: Vec<Elt>,
    d: Vec<Line>,
    sources: Vec<BTreeSet<u32>>,
    f: Vec<Line>,
    g: Vec<Line>,
    u: Line,
    v: Line,
    h: Line,
    /// The pairs of summands without elements of degree 0 back.
    hopeless: FxHashSet<(u32, u32)>,
    counts: Counts,
}

/// The coefficients `e` such that, with `s = e[0] + e[1] z + ...`, the element `z ; s` is an
/// idempotent and `z` is invertible on its part; `None` if `z` is nilpotent.  `powers` are
/// `z, z ; z, ...` and are extended as far as necessary.
fn fitting(calc: &mut Calculus, st: &[Strand], powers: &mut Vec<Elt>) -> Option<Vec<i64>> {
    let mut rows: FxHashMap<Word, u32> = FxHashMap::default();
    let mut vector = |x: &Elt| -> Vector {
        let mut out = Vector::new();
        for (w, c) in x {
            let next = rows.len() as u32;
            out.push((*rows.entry(w.clone()).or_insert(next), *c));
        }
        out
    };
    let mut system = Echelon::default();
    let mut m = 1;
    // the least m for which z^m depends on the lower powers
    let relation = loop {
        if powers[m - 1].is_empty() {
            return None;
        }
        let column = vector(&powers[m - 1]);
        if let Some(c) = system.solve(&column) {
            break c;
        }
        system.push(m as u32, &column);
        let next = calc.mul(st, &powers[m - 1], &powers[0]);
        powers.push(next);
        m += 1;
    };
    // z^m = sum c_j z^j, and a is the least j with c_j not 0
    let mut c = vec![0; m + 1];
    relation.into_iter().for_each(|(j, x)| c[j as usize] = x);
    c[m] = -1;
    let a = (1..m).find(|&j| c[j] != 0)?;
    // t ; inv = 1 modulo r(t) = -(c_a + c_(a+1) t + ... + c_m t^(m-a))
    let scale = -inverse(c[a]);
    let inv: Vec<i64> = c[a + 1..].iter().map(|&x| times(x, scale)).collect();
    let mut s = vec![1];
    for _ in 0..a {
        s = product(&s, &inv);
        // reduce modulo r
        while s.len() > m - a {
            let top = s.pop().expect("longer than m - a");
            let from = s.len() - (m - a);
            for j in 0..m - a {
                s[from + j] = times(1, s[from + j] + times(top, c[a + j]));
            }
        }
    }
    let mut out = vec![0; a - 1];
    out.extend(s);
    Some(out)
}

/// The product of two polynomials.
fn product(x: &[i64], y: &[i64]) -> Vec<i64> {
    let mut out = vec![0; x.len() + y.len() - 1];
    for (i, a) in x.iter().enumerate() {
        for (j, b) in y.iter().enumerate() {
            out[i + j] = times(1, out[i + j] + times(*a, *b));
        }
    }
    out
}

/// The size of an element, for the choice between several: integers are better than fractions.
fn size(x: &Elt) -> (bool, usize) {
    (x.iter().any(|(_, c)| fraction(*c).is_none_or(|f| f.1 != 1)), x.len())
}

impl Work<'_> {
    /// The parts of `a` and `b` between which the component is an isomorphism, if there are any.
    /// Of several possibilities the shortest.
    fn iso(&mut self, a: u32, b: u32) -> Option<Iso> {
        if self.hopeless.contains(&(a, b)) {
            return None;
        }
        let big = self.big;
        let (sa, sb) = (&big.summands[a as usize], &big.summands[b as usize]);
        let words = hom_basis(&self.calc.grad, &sb.state, &sa.state, &(sb.shift - sa.shift));
        if words.is_empty() {
            self.hopeless.insert((a, b));
            return None;
        }
        self.counts.tested += 1;
        let calc = &mut *self.calc;
        let x = &self.d[a as usize][&b];
        let first = calc.first(&sa.state, x);
        let mut best: Option<((bool, usize), Iso)> = None;
        for w in words {
            let y = calc.mul(&sb.state, &self.idems[b as usize], &Elt::from_terms(vec![(w, 1)]));
            let y = calc.mul(&sb.state, &y, &self.idems[a as usize]);
            if y.is_empty() {
                continue;
            }
            let mut powers = vec![calc.after(&first, &y)];
            let Some(s) = fitting(calc, &sa.state, &mut powers) else { continue };
            let p = combination(powers.iter().zip(s.iter().copied()));
            let unit = one();
            let tail = std::iter::once(&unit).chain(&powers).zip(s);
            let y = calc.mul(&sb.state, &y, &combination(tail));
            let y = calc.mul(&sb.state, &y, &p);
            let q = calc.mul(&sb.state, &y, x);
            let (s, t) = (size(&y), size(&p));
            let score = (s.0 || t.0, s.1 + t.1 + q.len());
            if best.as_ref().is_none_or(|b| score < b.0) {
                let done = score <= (false, 3);
                best = Some((score, Iso { p, y, q }));
                if done {
                    break;
                }
            }
        }
        best.map(|b| b.1)
    }

    /// Adds `c * z` to the component of the differential from `a` to `b`.
    fn add_d(&mut self, a: u32, b: u32, z: Elt, c: i64) {
        let row = &mut self.d[a as usize];
        add_to(row, b, z, c);
        if row.contains_key(&b) {
            self.sources[b as usize].insert(a);
        } else {
            self.sources[b as usize].remove(&a);
        }
    }

    /// Replaces the idempotent of a summand, of which a part was removed, in the matrices that do
    /// not absorb it: the components to the summand, or from it, if `source`.
    fn cut(&mut self, a: u32, source: bool) {
        let big = self.big;
        let st = &big.summands[a as usize].state;
        let e = self.idems[a as usize].clone();
        if source {
            let row = std::mem::take(&mut self.d[a as usize]);
            let mut new = Line::new();
            self.calc.mul_line(st, &e, &row, &mut new, 1);
            for b in row.keys().filter(|b| !new.contains_key(b)) {
                self.sources[*b as usize].remove(&a);
            }
            self.d[a as usize] = new;
            let row = std::mem::take(&mut self.f[a as usize]);
            self.calc.mul_line(st, &e, &row, &mut self.f[a as usize], 1);
            if let Some(x) = self.u.remove(&a) {
                let x = self.calc.mul(st, &e, &x);
                add_to(&mut self.u, a, x, 1);
            }
        } else {
            for c in std::mem::take(&mut self.sources[a as usize]) {
                let x = self.d[c as usize].remove(&a).expect("a source has a component");
                let x = self.calc.mul(&big.summands[c as usize].state, &x, &e);
                if !x.is_empty() {
                    self.d[c as usize].insert(a, x);
                    self.sources[a as usize].insert(c);
                }
            }
            for (c, x) in std::mem::take(&mut self.g[a as usize]) {
                let x = self.calc.mul(&big.summands[c as usize].state, &x, &e);
                add_to(&mut self.g[a as usize], c, x, 1);
            }
            if let Some(x) = self.v.remove(&a) {
                let x = self.calc.mul(&big.point, &x, &e);
                add_to(&mut self.v, a, x, 1);
            }
        }
    }

    /// Removes the summand `a` from all matrices.
    fn remove(&mut self, a: u32) {
        for b in std::mem::take(&mut self.d[a as usize]).into_keys() {
            self.sources[b as usize].remove(&a);
        }
        for c in std::mem::take(&mut self.sources[a as usize]) {
            self.d[c as usize].remove(&a);
        }
        self.f[a as usize].clear();
        self.g[a as usize].clear();
        self.u.remove(&a);
        self.v.remove(&a);
    }

    /// Removes the parts of `a` and `b`, and returns the other summands whose components changed.
    fn cancel(&mut self, a: u32, b: u32, iso: Iso) -> Vec<(u32, u32)> {
        let Iso { p, y, q } = iso;
        let whole = [(a, &p), (b, &q)].map(|(c, x)| self.idems[c as usize] == *x);
        if whole == [true, true] {
            self.counts.whole += 1;
        } else {
            self.counts.parts += 1;
        }
        let big = self.big;
        // the rows after the isomorphism, which the summands `c` with a component to `b` get
        let sb = &big.summands[b as usize].state;
        let (mut forth, mut f_a) = (Line::new(), Line::new());
        let y_first = self.calc.first(sb, &y);
        for (&d, w) in &self.d[a as usize] {
            if !(whole[1] && d == b) {
                add_to(&mut forth, d, self.calc.after(&y_first, w), 1);
            }
        }
        for (&d, w) in &self.f[a as usize] {
            add_to(&mut f_a, d, self.calc.after(&y_first, w), 1);
        }
        if let Some(w) = self.v.get(&b).cloned() {
            self.calc.mul_line(&big.point, &w, &f_a, &mut self.h, 1);
            self.calc.mul_line(&big.point, &w, &forth, &mut self.v, -1);
        }
        let mut changed = Vec::new();
        for c in self.sources[b as usize].clone() {
            if whole[0] && c == a {
                continue;
            }
            let st = &big.summands[c as usize].state;
            let z = self.calc.first(st, &self.d[c as usize][&b]);
            for (&d, w) in &forth {
                let zw = self.calc.after(&z, w);
                self.add_d(c, d, zw, -1);
                changed.push((c, d));
            }
            for (&d, w) in &f_a {
                let zw = self.calc.after(&z, w);
                add_to(&mut self.f[c as usize], d, zw, -1);
            }
        }
        let g_b = std::mem::take(&mut self.g[b as usize]);
        for (c, z) in &g_b {
            let z = self.calc.first(&big.summands[*c as usize].state, z);
            for (&d, w) in &forth {
                let zw = self.calc.after(&z, w);
                add_to(&mut self.g[d as usize], *c, zw, -1);
            }
        }
        // the entry of `g_b` itself was changed through `forth[b]`, which is `q`
        for (c, z) in g_b {
            add_to(&mut self.g[b as usize], c, z, 1);
        }
        for (c, x, whole) in [(a, p, whole[0]), (b, q, whole[1])] {
            add_scaled(&mut self.idems[c as usize], x, -1);
            if whole {
                self.remove(c);
            } else {
                // the rows from `a` and the columns to `b` are already those of the smaller parts
                self.cut(c, c == b);
            }
        }
        changed
    }

    /// The cost of a cancellation: the number of components that it may create.
    fn cost(&self, a: u32, b: u32) -> usize {
        (self.sources[b as usize].len() - 1) * (self.d[a as usize].len() - 1)
    }

    /// Cancels all components from the summands of degree `h`, the cheapest ones first.
    fn run(&mut self, h: u32) {
        let mut heap = BinaryHeap::new();
        let mut waiting: FxHashSet<(u32, u32)> = FxHashSet::default();
        for a in (0..self.d.len() as u32).filter(|&a| self.big.summands[a as usize].h == h) {
            for &b in self.d[a as usize].keys() {
                heap.push(Reverse((self.cost(a, b), a, b)));
                waiting.insert((a, b));
            }
        }
        while let Some(Reverse((cost, a, b))) = heap.pop() {
            if !self.d[a as usize].contains_key(&b) {
                waiting.remove(&(a, b));
                continue;
            }
            let now = self.cost(a, b);
            if now > cost && heap.peek().is_some_and(|Reverse(next)| next.0 < now) {
                heap.push(Reverse((now, a, b)));
                continue;
            }
            waiting.remove(&(a, b));
            if let Some(iso) = self.iso(a, b) {
                for (c, d) in self.cancel(a, b, iso) {
                    if self.d[c as usize].contains_key(&d)
                        && !self.hopeless.contains(&(c, d))
                        && waiting.insert((c, d))
                    {
                        heap.push(Reverse((self.cost(c, d), c, d)));
                    }
                }
                if self.d[a as usize].contains_key(&b) && waiting.insert((a, b)) {
                    heap.push(Reverse((self.cost(a, b), a, b)));
                }
            }
        }
    }

    /// The retract after all cancellations.
    fn finish(self) -> (Retract, Counts) {
        let kept: Vec<u32> =
            (0..self.idems.len() as u32).filter(|&a| !self.idems[a as usize].is_empty()).collect();
        let mut new = vec![u32::MAX; self.idems.len()];
        kept.iter().enumerate().for_each(|(i, &a)| new[a as usize] = i as u32);
        let rename = |l: Line| l.into_iter().map(|(b, x)| (new[b as usize], x)).collect::<Line>();
        let mut g = vec![Line::new(); self.idems.len()];
        for (b, column) in self.g.into_iter().enumerate() {
            for (c, x) in column {
                g[c as usize].insert(new[b], x);
            }
        }
        let keep = |l: Vec<Line>| -> Vec<Line> {
            l.into_iter().zip(&new).filter(|x| *x.1 != u32::MAX).map(|x| x.0).collect()
        };
        let summands = kept.iter().map(|&a| {
            let mut s = self.big.summands[a as usize].clone();
            s.idem = self.idems[a as usize].clone();
            s
        });
        let small = Block {
            point: self.big.point.clone(),
            summands: summands.collect(),
            d: keep(self.d).into_iter().map(rename).collect(),
            u: rename(self.u),
            v: rename(self.v),
        };
        (Retract { small, f: keep(self.f), g, h: self.h }, self.counts)
    }
}

/// The minimal retract of `big`.
pub fn reduce(calc: &mut Calculus, big: &Block) -> (Retract, Counts) {
    let idems: Vec<Elt> = big.summands.iter().map(|s| s.idem.clone()).collect();
    let diagonal: Vec<Line> =
        idems.iter().enumerate().map(|(a, e)| Line::from([(a as u32, e.clone())])).collect();
    let sources = big.sources().into_iter().map(|c| c.into_iter().collect()).collect();
    let mut work = Work {
        calc,
        big,
        idems,
        d: big.d.clone(),
        sources,
        f: diagonal.clone(),
        g: diagonal,
        u: big.u.clone(),
        v: big.v.clone(),
        h: Line::new(),
        hopeless: FxHashSet::default(),
        counts: Counts::default(),
    };
    (1..=big.top()).for_each(|h| work.run(h));
    work.finish()
}
