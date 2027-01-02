//! Minimal retracts of a complex by cancellation.
//!
//! The summands of the complex are split into their indecomposable pieces ([`super::kinds`]).
//! Between two pieces of the same kind with the same shift a component of the differential is a
//! number, and all other components are in the radical.  If the number `x` of the component from
//! `a` to `b` is not 0, then both pieces can be removed, and the new differential is
//! `d - d ; x⁻¹ ; d`, where the two `d` are the components to `b` and those from `a`.
//!
//! At the end no component is an isomorphism between two pieces.  So the result is minimal, for
//! the complex modulo the prime: neither this program nor Lean tests that.

use super::block::{add_to, combination, is_one, one, Block, Calculus, Line, Object, Summand};
use super::kinds::{multiple, Part, Pieces};
use super::modular::{inverse, times};
use super::thick::{center, Cosets};
use crate::algebra::end_state;
use crate::types::{Elt, Strand};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};
use std::sync::Arc;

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

/// The numbers of pieces of a retract.
#[derive(Clone, Copy, Default, Debug)]
pub struct Counts {
    /// The pieces of the given block.
    pub pieces: usize,
    /// The pairs of pieces that were cancelled.
    pub cancelled: usize,
    /// The different kinds of the new block.
    pub kinds: usize,
}

/// The working data: the pieces, the differential by rows with the sources of its columns, and the
/// maps between the new block and the sum of all pieces: `f` by rows, `g` by columns, and `h`.
struct Work<'a> {
    calc: &'a mut Calculus,
    big: &'a Block,
    kinds: &'a [Arc<Object>],
    /// The pieces; the object of a summand is its kind.
    pieces: Vec<Summand>,
    /// The summands of the given block that contain the pieces, with the maps.
    origin: Vec<(u32, &'a Part)>,
    gone: Vec<bool>,
    d: Vec<Line>,
    sources: Vec<BTreeSet<u32>>,
    f: Vec<Line>,
    g: Vec<Line>,
    u: Line,
    v: Line,
    h: Line,
    cancelled: usize,
}

/// The element `c * x`.
fn scaled(x: &Elt, c: i64) -> Elt {
    combination([(x, c)])
}

impl<'a> Work<'a> {
    fn new(
        calc: &'a mut Calculus,
        big: &'a Block,
        Pieces { kinds, parts }: &'a Pieces,
    ) -> Work<'a> {
        let own = |a: usize| &parts[big.summands[a].object as usize];
        let mut first = Vec::with_capacity(big.len());
        let (mut pieces, mut origin) = (Vec::new(), Vec::new());
        let (mut u, mut v) = (Line::new(), Line::new());
        for (a, s) in big.summands.iter().enumerate() {
            first.push(pieces.len() as u32);
            for p in own(a) {
                let (i, state) = (pieces.len() as u32, &kinds[p.kind as usize].state);
                let shift = calc.grad.class(&(calc.degree(state, &p.from.map) + s.shift));
                pieces.push(Summand { object: p.kind, h: s.h, shift });
                origin.push((a as u32, p));
                if let Some(x) = big.u.get(&(a as u32)) {
                    add_to(&mut u, i, calc.mul(state, &p.from.short, x), 1);
                }
                if let Some(x) = big.v.get(&(a as u32)) {
                    add_to(&mut v, i, calc.mul(&big.point, x, &p.to.short), 1);
                }
            }
        }
        // components of the differential between equal objects are often multiples of each other
        let mut numbers: FxHashMap<(u32, u32, Elt), u32> = FxHashMap::default();
        let mut list: Vec<(u32, u32, Elt)> = Vec::new();
        let mut entries: Vec<Vec<(u32, u32, i64)>> = Vec::with_capacity(big.len());
        for (a, row) in big.d.iter().enumerate() {
            let entry = |(&b, x): (&u32, &Elt)| {
                let c = x.terms()[0].1;
                let object = |a: usize| big.summands[a].object;
                let key = (object(a), object(b as usize), scaled(x, inverse(c)));
                let i = *numbers.entry(key).or_insert_with_key(|key| {
                    list.push(key.clone());
                    list.len() as u32 - 1
                });
                (b, i, c)
            };
            entries.push(row.iter().map(entry).collect());
        }
        let products: Vec<Vec<(u32, u32, Elt)>> = list
            .par_iter()
            .map_init(
                || calc.fresh(),
                |calc, (a, b, x)| {
                    let state = &big.objects[*a as usize].state;
                    between(calc, state, kinds, &parts[*a as usize], x, &parts[*b as usize])
                },
            )
            .collect();
        let mut d = vec![Line::new(); pieces.len()];
        for (a, row) in entries.into_iter().enumerate() {
            for (b, i, c) in row {
                for (p, q, x) in &products[i as usize] {
                    let row = &mut d[(first[a] + p) as usize];
                    row.insert(first[b as usize] + q, scaled(x, c));
                }
            }
        }
        let sources = super::block::transposed(&d, d.len());
        let sources = sources.into_iter().map(|c| c.into_iter().collect()).collect();
        let f: Vec<Line> = (0..d.len() as u32).map(|i| Line::from([(i, one())])).collect();
        let (gone, g, h, cancelled) = (vec![false; d.len()], f.clone(), Line::new(), 0);
        Work { calc, big, kinds, pieces, origin, gone, d, sources, f, g, u, v, h, cancelled }
    }

    /// The number of the component from `a` to `b`, if it can be one.
    fn number(&self, a: u32, b: u32) -> Option<i64> {
        if !same(&self.pieces, a, b) {
            return None;
        }
        let e = &self.kinds[self.pieces[a as usize].object as usize].idem;
        Some(multiple(self.d[a as usize].get(&b)?, e).expect("a multiple of the identity"))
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

    /// Removes the pieces `a` and `b` with the number `x` of the component between them, and
    /// returns the other components that changed.
    fn cancel(&mut self, a: u32, b: u32, x: i64) -> Vec<(u32, u32)> {
        self.cancelled += 1;
        let x = times(inverse(x), -1);
        // the changes of the rows of the pieces with a component to `b`
        let take = |row: &mut Line| -> Vec<(u32, Elt)> {
            std::mem::take(row).into_iter().map(|(c, y)| (c, scaled(&y, x))).collect()
        };
        let (d_a, f_a) = (take(&mut self.d[a as usize]), take(&mut self.f[a as usize]));
        for (d, _) in &d_a {
            self.sources[*d as usize].remove(&a);
        }
        let d_a: Vec<(u32, Elt)> = d_a.into_iter().filter(|y| y.0 != b).collect();
        for c in std::mem::take(&mut self.sources[a as usize]) {
            self.d[c as usize].remove(&a);
        }
        self.g[a as usize].clear();
        self.u.remove(&a);
        self.u.remove(&b);
        self.v.remove(&a);
        let point = &self.big.point;
        if let Some(w) = self.v.remove(&b) {
            let w = self.calc.first(point, &w);
            for (d, y) in &d_a {
                add_to(&mut self.v, *d, self.calc.after(&w, y), 1);
            }
            for (d, y) in &f_a {
                add_to(&mut self.h, *d, self.calc.after(&w, y), -1);
            }
        }
        let mut changed = Vec::new();
        for c in std::mem::take(&mut self.sources[b as usize]) {
            let number = self.number(c, b);
            let z = self.d[c as usize].remove(&b).expect("a source has a component");
            let state = &self.kinds[self.pieces[c as usize].object as usize].state;
            let z = self.calc.first(state, &z);
            let product = |calc: &mut Calculus, y: &Elt| match number {
                Some(n) => scaled(y, n),
                None => calc.after(&z, y),
            };
            for (d, y) in &d_a {
                let zy = product(self.calc, y);
                self.add_d(c, *d, zy, 1);
                changed.push((c, *d));
            }
            for (d, y) in &f_a {
                let zy = product(self.calc, y);
                add_to(&mut self.f[c as usize], *d, zy, 1);
            }
        }
        for (c, z) in std::mem::take(&mut self.g[b as usize]) {
            let state = &self.kinds[self.pieces[c as usize].object as usize].state;
            let z = self.calc.first(state, &z);
            for (d, y) in &d_a {
                add_to(&mut self.g[*d as usize], c, self.calc.after(&z, y), 1);
            }
        }
        for c in std::mem::take(&mut self.d[b as usize]).into_keys() {
            self.sources[c as usize].remove(&b);
        }
        self.f[b as usize].clear();
        self.gone[a as usize] = true;
        self.gone[b as usize] = true;
        changed
    }

    /// The cost of a cancellation: the number of components that it may create.
    fn cost(&self, a: u32, b: u32) -> usize {
        (self.sources[b as usize].len() - 1) * (self.d[a as usize].len() - 1)
    }

    /// Cancels all components from the pieces of degree `h`, the cheapest ones first.
    fn run(&mut self, h: u32) {
        let mut heap = BinaryHeap::new();
        let mut waiting: FxHashSet<(u32, u32)> = FxHashSet::default();
        for a in (0..self.d.len() as u32).filter(|&a| self.pieces[a as usize].h == h) {
            for &b in self.d[a as usize].keys().filter(|&&b| same(&self.pieces, a, b)) {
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
            let Some(x) = self.number(a, b) else { continue };
            for (c, d) in self.cancel(a, b, x) {
                if same(&self.pieces, c, d)
                    && self.d[c as usize].contains_key(&d)
                    && waiting.insert((c, d))
                {
                    heap.push(Reverse((self.cost(c, d), c, d)));
                }
            }
        }
    }

    /// The maps `f`, `g` and `h` for the given block, where `new` numbers the pieces `kept`.
    fn maps(&self, kept: &[usize], new: &[u32]) -> (Vec<Line>, Vec<Line>, Line) {
        let Work { calc, big, kinds, pieces, origin, .. } = self;
        let state = |i: usize| &kinds[pieces[i].object as usize].state;
        // the row to the given block for a row from `st` to the pieces
        let row = |calc: &mut Calculus, st: &[Strand], line: &Line| {
            let (mut out, mut short) = (Line::new(), Line::new());
            for (&i, y) in line {
                let (a, Part { from, .. }) = origin[i as usize];
                match is_one(y) {
                    true => add_to(&mut out, a, from.map.clone(), 1),
                    false => add_to(&mut short, a, calc.mul(st, y, &from.short), 1),
                }
            }
            for (a, y) in short {
                add_to(&mut out, a, calc.mul(st, &y, &big.object(a as usize).idem), 1);
            }
            out
        };
        // the column from the given block for a column from the pieces
        let column = |calc: &mut Calculus, line: &Line| {
            let (mut out, mut short) = (Line::new(), Line::new());
            for (&i, y) in line {
                let (a, Part { to, .. }) = origin[i as usize];
                let st = &big.object(a as usize).state;
                match is_one(y) {
                    true => add_to(&mut out, a, to.map.clone(), 1),
                    false => add_to(&mut short, a, calc.mul(st, &to.short, y), 1),
                }
            }
            for (a, y) in short {
                let x = big.object(a as usize);
                add_to(&mut out, a, calc.mul(&x.state, &x.idem, &y), 1);
            }
            out
        };
        let (f, columns): (Vec<Line>, Vec<Line>) = kept
            .par_iter()
            .map_init(
                || calc.fresh(),
                |calc, &i| (row(calc, state(i), &self.f[i]), column(calc, &self.g[i])),
            )
            .unzip();
        let mut g = vec![Line::new(); big.len()];
        for (&i, column) in kept.iter().zip(columns) {
            for (a, x) in column {
                g[a as usize].insert(new[i], x);
            }
        }
        (f, g, row(&mut calc.fresh(), &big.point, &self.h))
    }

    /// The retract after all cancellations.
    fn finish(self) -> (Retract, Counts) {
        let kept: Vec<usize> = (0..self.pieces.len()).filter(|&a| !self.gone[a]).collect();
        let mut new = vec![u32::MAX; self.pieces.len()];
        kept.iter().enumerate().for_each(|(i, &a)| new[a] = i as u32);
        let rename = |l: Line| l.into_iter().map(|(b, x)| (new[b as usize], x)).collect::<Line>();
        let (f, g, h) = self.maps(&kept, &new);
        // only the kinds that occur
        let mut number = vec![u32::MAX; self.kinds.len()];
        let mut objects = Vec::new();
        let summands: Vec<Summand> = kept
            .iter()
            .map(|&a| {
                let k = self.pieces[a].object as usize;
                if number[k] == u32::MAX {
                    number[k] = objects.len() as u32;
                    objects.push(self.kinds[k].clone());
                }
                Summand { object: number[k], ..self.pieces[a] }
            })
            .collect();
        let counts =
            Counts { pieces: self.pieces.len(), cancelled: self.cancelled, kinds: objects.len() };
        let keep = |l: Vec<Line>| -> Vec<Line> {
            l.into_iter().zip(&self.gone).filter(|x| !x.1).map(|x| x.0).collect()
        };
        let small = Block {
            point: self.big.point.clone(),
            objects,
            summands,
            d: keep(self.d).into_iter().map(rename).collect(),
            u: rename(self.u),
            v: rename(self.v),
        };
        (Retract { small, f, g, h }, counts)
    }
}

/// The products of the maps from the kinds to an object, `x`, and the maps to the kinds, that are
/// not 0, with the numbers of the two parts.
fn between(
    calc: &mut Calculus,
    state: &[Strand],
    kinds: &[Arc<Object>],
    first: &[Part],
    x: &Elt,
    second: &[Part],
) -> Vec<(u32, u32, Elt)> {
    let end = end_state(state, &x.terms()[0].0);
    let degree = |calc: &Calculus, st: &[Strand], x: &Elt| calc.degree(st, x)[0] as i32;
    let middle = degree(calc, state, x);
    let mut out = Vec::new();
    // the products of `x` with the second maps
    let mut right: Vec<Option<Elt>> = vec![None; second.len()];
    for (p, from) in first.iter().enumerate() {
        let source = &kinds[from.kind as usize];
        let start = middle + degree(calc, &source.state, &from.from.map) - center(&source.runs);
        let may = |calc: &Calculus, to: &Part| {
            let target = &kinds[to.kind as usize];
            let degree = start + degree(calc, &end, &to.to.map) + center(&target.runs);
            match degree {
                0 => from.kind == to.kind,
                _ => Cosets::new(calc, &source.runs, &target.runs).least() <= degree,
            }
        };
        let list: Vec<usize> = (0..second.len()).filter(|&q| may(calc, &second[q])).collect();
        if list.is_empty() {
            continue;
        }
        let y = &from.from.short;
        let yx = calc.mul(&source.state, y, x);
        let (first_y, first_yx) = (calc.first(&source.state, y), calc.first(&source.state, &yx));
        for q in list {
            let z = &second[q].to.short;
            let xz = right[q].get_or_insert_with(|| calc.mul(state, x, z));
            let yxz = match yx.len() * z.len() <= y.len() * xz.len() {
                true => calc.after(&first_yx, z),
                false => calc.after(&first_y, xz),
            };
            if !yxz.is_empty() {
                out.push((p as u32, q as u32, yxz));
            }
        }
    }
    out
}

/// Whether two pieces have the same kind and the same shift.
fn same(pieces: &[Summand], a: u32, b: u32) -> bool {
    let (a, b) = (&pieces[a as usize], &pieces[b as usize]);
    a.object == b.object && a.shift == b.shift
}

/// The minimal retract of `big`, with the pieces of its objects.
pub fn reduce(calc: &mut Calculus, big: &Block, pieces: &Pieces) -> (Retract, Counts) {
    let mut work = Work::new(calc, big, pieces);
    (1..=big.top()).for_each(|h| work.run(h));
    work.finish()
}
