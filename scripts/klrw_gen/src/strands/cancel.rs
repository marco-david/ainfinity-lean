//! The minimal retract of a complex.
//!
//! The summands of the complex are split into their indecomposable pieces ([`super::kinds`]).  A
//! component of the differential between two pieces has a degree that is at least 0, and if the
//! degree is 0, then the pieces have the same kind and the same shift, and the component is a
//! number.  So the differential is `d + e`, where `d` is a matrix of numbers with `d ; d = 0`, and
//! all components of `e` have a positive degree.
//!
//! For every kind and every shift `d` is a small matrix.  Its contraction ([`contract`]) gives
//! matrices `i`, `p` and `h` of numbers, and the kept pieces.  These are the summands of the new
//! block, and the maps are
//!
//! * `f = i - f ; e ; h` from the new block, and `g = p - h ; e ; g` to it, with `f ; g = 1`;
//! * the new differential `f ; e ; p`.
//!
//! The *level* of a piece is the degree of its maps to the state of the block minus its homological
//! degree.  A map of `h` goes from a level to the next smaller one, and one of `e` from a level to
//! the same or a smaller one.  So `f` and `g` are found level by level.  In all known cases all
//! kept pieces have the level 0: the new block is linear.  Then the new differential is `i ; e₁ ;
//! p`, with the part `e₁` of `e` of degree 1, and `f` and `g` have only few other components.
//!
//! At the end no component is an isomorphism between two pieces.  So the result is minimal, for
//! the complex modulo the prime: neither this program nor Lean tests that.

use super::block::{add_to, combination, one, Block, Calculus, Line, Object, Summand};
use super::contract::{contract, Contraction, Numbers};
use super::kinds::{multiple, Part, Pieces};
use super::modular::{inverse, times};
use super::thick::{center, Cosets};
use crate::algebra::end_state;
use crate::grading::Deg;
use crate::types::{Elt, Strand};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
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

/// What happens to a piece.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    /// It is a summand of the new block.
    Kept,
    /// It is removed together with a piece of the degree below.
    Source,
    /// It is removed together with a piece of the degree above.
    Target,
}

/// A component of the differential of the given block: the summand to which it goes, and its value
/// as a multiple of an element of a list.
#[derive(Clone, Copy)]
struct Component {
    to: u32,
    element: u32,
    factor: i64,
}

/// A component of the differential without its factor, with the numbers of the objects.
type Element = (u32, u32, Elt);

/// Products of the maps from the parts of an object, an element of the list and the maps to the
/// parts of another object, with the numbers of the two parts.
type Products = Vec<(u32, u32, Elt)>;

/// The pieces of a block with its differential.
struct Work<'a> {
    big: &'a Block,
    kinds: &'a [Arc<Object>],
    parts: &'a [Vec<Part>],
    /// The pieces; the object of a summand is its kind.
    pieces: Vec<Summand>,
    /// The levels of the pieces.
    levels: Vec<i32>,
    /// The number of the first piece of every summand.
    first: Vec<u32>,
    /// The summand and the number of the part for every piece.
    origin: Vec<(u32, u32)>,
    /// The differential by rows.  Components between equal objects are often multiples of each
    /// other, so there are fewer elements than components.
    components: Vec<Vec<Component>>,
    elements: Vec<Element>,
    /// For every element and every part of its source the components of `e` that are used.
    e: Vec<Vec<Vec<(u32, Elt)>>>,
    role: Vec<Role>,
    /// The rows of `i`, `p` and `h`.
    i: Vec<Numbers>,
    p: Vec<Numbers>,
    h: Vec<Numbers>,
}

/// The element `c * x`.
fn scaled(x: &Elt, c: i64) -> Elt {
    combination([(x, c)])
}

/// The number `c` if `x` is written as `c` times the empty word.
fn number(x: &Elt) -> Option<i64> {
    match x.terms() {
        [(w, c)] if w.is_empty() => Some(*c),
        _ => None,
    }
}

/// A row of numbers as a row of elements.
fn line(row: &Numbers) -> Line {
    row.iter().map(|&(a, c)| (a, scaled(&one(), c))).collect()
}

/// Adds the products of `x` from `st` with the elements `y` times `c` to `out`, for the triples
/// `(key, y, c)`.
fn multiply<'b>(
    calc: &mut Calculus,
    st: &[Strand],
    x: &Elt,
    row: impl IntoIterator<Item = (u32, &'b Elt, i64)>,
    out: &mut Line,
) {
    let (own, mut first) = (number(x), None);
    for (key, y, c) in row {
        match (own, number(y)) {
            (Some(n), _) => add_to(out, key, y.clone(), times(c, n)),
            (_, Some(n)) => add_to(out, key, x.clone(), times(c, n)),
            _ => {
                let first = first.get_or_insert_with(|| calc.first(st, x));
                add_to(out, key, calc.after(first, y), c);
            }
        }
    }
}

/// The products of the maps from the parts `first`, `x`, and the maps to the parts `second`, for
/// pairs of parts that are sorted.  Only those that are not 0.
fn between(
    calc: &mut Calculus,
    state: &[Strand],
    kinds: &[Arc<Object>],
    (first, x, second): (&[Part], &Elt, &[Part]),
    pairs: &[(u32, u32)],
) -> Products {
    let mut out = Products::new();
    // the products of `x` with the second maps
    let mut right: Vec<Option<Elt>> = vec![None; second.len()];
    for group in pairs.chunk_by(|a, b| a.0 == b.0) {
        let Part { kind, from, .. } = &first[group[0].0 as usize];
        let (start, y) = (&kinds[*kind as usize].state, &from.short);
        let yx = calc.mul(start, y, x);
        let (first_y, first_yx) = (calc.first(start, y), calc.first(start, &yx));
        for &(p, q) in group {
            let z = &second[q as usize].to.short;
            let xz = right[q as usize].get_or_insert_with(|| calc.mul(state, x, z));
            let yxz = match yx.len() * z.len() <= y.len() * xz.len() {
                true => calc.after(&first_yx, z),
                false => calc.after(&first_y, xz),
            };
            if !yxz.is_empty() {
                out.push((p, q, yxz));
            }
        }
    }
    out
}

impl<'a> Work<'a> {
    fn new(calc: &Calculus, big: &'a Block, Pieces { kinds, parts }: &'a Pieces) -> Work<'a> {
        let mut first = Vec::with_capacity(big.len());
        let (mut pieces, mut levels, mut origin) = (Vec::new(), Vec::new(), Vec::new());
        for (a, s) in big.summands.iter().enumerate() {
            first.push(pieces.len() as u32);
            for (n, p) in parts[s.object as usize].iter().enumerate() {
                let kind = &kinds[p.kind as usize];
                let shift = calc.grad.class(&(calc.degree(&kind.state, &p.from.map) + s.shift));
                levels.push(shift[0] as i32 - center(&kind.runs) - s.h as i32);
                pieces.push(Summand { object: p.kind, h: s.h, shift });
                origin.push((a as u32, n as u32));
            }
        }
        let mut numbers: FxHashMap<Element, u32> = FxHashMap::default();
        let mut elements: Vec<Element> = Vec::new();
        let mut components = Vec::with_capacity(big.len());
        for (a, row) in big.d.iter().enumerate() {
            let component = |(&to, x): (&u32, &Elt)| {
                let (factor, object) = (x.terms()[0].1, |a: usize| big.summands[a].object);
                let key = (object(a), object(to as usize), scaled(x, inverse(factor)));
                let element = *numbers.entry(key).or_insert_with_key(|key| {
                    elements.push(key.clone());
                    elements.len() as u32 - 1
                });
                Component { to, element, factor }
            };
            components.push(row.iter().map(component).collect());
        }
        let n = pieces.len();
        let [i, p, h] = [0; 3].map(|_| vec![Numbers::new(); n]);
        let role = vec![Role::Kept; n];
        let e = Vec::new();
        let mut out = Work {
            big,
            kinds,
            parts,
            pieces,
            levels,
            first,
            origin,
            components,
            elements,
            e,
            role,
            i,
            p,
            h,
        };
        out.contract(calc);
        out.multiply(calc);
        out
    }

    fn part(&self, a: u32) -> &'a Part {
        let (s, n) = self.origin[a as usize];
        &self.parts[self.big.summands[s as usize].object as usize][n as usize]
    }

    fn state(&self, a: u32) -> &'a [Strand] {
        &self.kinds[self.pieces[a as usize].object as usize].state
    }

    /// The products for the pairs of parts that are chosen for every element; `choose` gets the
    /// number of the element, the two parts and the degree of the component between them.
    fn products(
        &self,
        calc: &Calculus,
        choose: impl Fn(&Calculus, usize, (usize, &Part), (usize, &Part), i32) -> bool + Sync,
    ) -> Vec<Products> {
        let degree = |calc: &Calculus, st: &[Strand], x: &Elt| calc.degree(st, x)[0] as i32;
        let run = |calc: &mut Calculus, (n, (a, b, x)): (usize, &Element)| {
            let (first, second) = (&self.parts[*a as usize], &self.parts[*b as usize]);
            let state = &self.big.objects[*a as usize].state;
            let (end, middle) = (end_state(state, &x.terms()[0].0), degree(calc, state, x));
            let kind = |p: &Part| &self.kinds[p.kind as usize];
            let to: Vec<i32> = second
                .iter()
                .map(|q| degree(calc, &end, &q.to.map) + center(&kind(q).runs))
                .collect();
            let mut pairs = Vec::new();
            for p in first.iter().enumerate() {
                let from = degree(calc, &kind(p.1).state, &p.1.from.map) - center(&kind(p.1).runs);
                let chosen = second.iter().enumerate().zip(&to);
                let chosen = chosen.filter(|(q, to)| choose(calc, n, p, *q, from + middle + *to));
                pairs.extend(chosen.map(|(q, _)| (p.0 as u32, q.0 as u32)));
            }
            between(calc, state, self.kinds, (first, x, second), &pairs)
        };
        self.elements.par_iter().enumerate().map_init(|| calc.fresh(), run).collect()
    }

    /// Finds the numbers `d`, and with them `i`, `p`, `h` and the roles of the pieces.
    fn contract(&mut self, calc: &Calculus) {
        let same = |_: &Calculus, _, p: (usize, &Part), q: (usize, &Part), degree| {
            degree == 0 && p.1.kind == q.1.kind
        };
        let products = self.products(calc, same);
        let value = |(x, (p, q, y)): (&Element, &(u32, u32, Elt))| {
            let kind = self.parts[x.0 as usize][*p as usize].kind;
            let c = multiple(y, &self.kinds[kind as usize].idem);
            (*p, *q, c.expect("a multiple of the identity"))
        };
        let numbers: Vec<Vec<(u32, u32, i64)>> = self
            .elements
            .iter()
            .zip(&products)
            .map(|(x, list)| list.iter().map(|y| value((x, y))).collect())
            .collect();
        let mut d = vec![Numbers::new(); self.pieces.len()];
        for (&a, row) in self.first.iter().zip(&self.components) {
            for &Component { to, element, factor } in row {
                for &(p, q, c) in &numbers[element as usize] {
                    d[(a + p) as usize].push((self.first[to as usize] + q, times(factor, c)));
                }
            }
        }
        // the pieces by kind and shift, and then by the homological degree
        let mut groups: FxHashMap<(u32, Deg), BTreeMap<u32, Vec<u32>>> = FxHashMap::default();
        for (a, s) in self.pieces.iter().enumerate() {
            groups.entry((s.object, s.shift)).or_default().entry(s.h).or_default().push(a as u32);
        }
        let groups: Vec<Vec<(u32, Vec<u32>)>> =
            groups.into_values().map(|group| group.into_iter().collect()).collect();
        let size = |a: u32| self.part(a).from.map.len() + self.part(a).to.map.len();
        let run = |group: &Vec<_>| contract(group, |a| d[a as usize].clone(), size);
        let all: Vec<Contraction> = groups.par_iter().map(run).collect();
        for Contraction { sources, i, p, h } in all {
            sources.iter().for_each(|&a| self.role[a as usize] = Role::Source);
            h.iter().for_each(|(b, _)| self.role[*b as usize] = Role::Target);
            i.iter().for_each(|(k, _)| self.p[*k as usize] = vec![(*k, 1)]);
            i.into_iter().for_each(|(k, row)| self.i[k as usize] = row);
            p.into_iter().for_each(|(b, row)| self.p[b as usize] = row);
            h.into_iter().for_each(|(b, row)| self.h[b as usize] = row);
        }
    }

    /// Computes the components of `e` that are used: from pieces that are not targets to pieces
    /// that are not sources, if the first has at most the level of a kept piece (for `f` and the
    /// differential), or the second at least this level (for `g`), or the first has the homological
    /// degree 1 (for the row between the lifts).
    fn multiply(&mut self, calc: &Calculus) {
        let kept: BTreeSet<i32> = (0..self.pieces.len())
            .filter(|&a| self.role[a] == Role::Kept)
            .map(|a| self.levels[a])
            .collect();
        let (low, top) = (kept.first().unwrap_or(&0), kept.last().unwrap_or(&0));
        let width = |x: &Element| self.parts[x.1 as usize].len();
        let mut used: Vec<Vec<bool>> = self
            .elements
            .iter()
            .map(|x| vec![false; self.parts[x.0 as usize].len() * width(x)])
            .collect();
        for (&a, row) in self.first.iter().zip(&self.components) {
            for &Component { to, element, .. } in row {
                let (b, n) = (self.first[to as usize], width(&self.elements[element as usize]));
                for (pq, used) in used[element as usize].iter_mut().enumerate() {
                    let (p, q) = (a as usize + pq / n, b as usize + pq % n);
                    let levels = self.levels[p] <= *top || self.levels[q] >= *low;
                    *used |= (levels || self.pieces[p].h == 1)
                        && self.role[p] != Role::Target
                        && self.role[q] != Role::Source;
                }
            }
        }
        let runs = |x: &Part| &self.kinds[x.kind as usize].runs;
        let products = self.products(calc, |calc, n, p, q, degree| {
            used[n][p.0 * width(&self.elements[n]) + q.0]
                && degree > 0
                && Cosets::new(calc, runs(p.1), runs(q.1)).least() <= degree
        });
        self.e = self
            .elements
            .iter()
            .zip(products)
            .map(|(x, list)| {
                let mut rows = vec![Vec::new(); self.parts[x.0 as usize].len()];
                list.into_iter().for_each(|(p, q, y)| rows[p as usize].push((q, y)));
                rows
            })
            .collect();
    }

    /// The row of `e` from a piece that is not a target, to those that are not sources.
    fn row_of_e(&self, a: u32) -> impl Iterator<Item = (u32, &Elt, i64)> {
        let (s, p) = self.origin[a as usize];
        let all = self.components[s as usize].iter().flat_map(move |c| {
            let b = self.first[c.to as usize];
            let row = self.e[c.element as usize][p as usize].iter();
            row.map(move |(q, y)| (b + q, y, c.factor))
        });
        all.filter(|x| self.role[x.0 as usize] != Role::Source)
    }

    /// The row `x` from `st` with `x = start - x ; e ; h`, and the row `x ; e ; p`.
    fn forward(&self, calc: &mut Calculus, st: &[Strand], start: Line) -> (Line, Line) {
        let (mut done, mut image) = (Line::new(), Line::new());
        let mut left: BTreeMap<Reverse<i32>, Line> = BTreeMap::new();
        for (a, x) in start {
            left.entry(Reverse(self.levels[a as usize])).or_default().insert(a, x);
        }
        while let Some((_, line)) = left.pop_first() {
            let mut sum = Line::new();
            for (&a, x) in &line {
                multiply(calc, st, x, self.row_of_e(a), &mut sum);
            }
            for (b, y) in sum {
                for &(a, c) in &self.h[b as usize] {
                    let level = Reverse(self.levels[a as usize]);
                    add_to(left.entry(level).or_default(), a, y.clone(), -c);
                }
                for &(k, c) in &self.p[b as usize] {
                    add_to(&mut image, k, y.clone(), c);
                }
            }
            done.extend(line);
        }
        (done, image)
    }

    /// The rows of `g = p - h ; e ; g`, the lowest levels first.
    fn backward(&self, calc: &Calculus) -> Vec<Line> {
        let mut g: Vec<Line> = self.p.iter().map(line).collect();
        let mut targets: BTreeMap<i32, Vec<usize>> = BTreeMap::new();
        for b in (0..g.len()).filter(|&b| self.role[b] == Role::Target) {
            targets.entry(self.levels[b]).or_default().push(b);
        }
        for list in targets.into_values() {
            let sources: BTreeSet<u32> =
                list.iter().flat_map(|&b| &self.h[b]).map(|x| x.0).collect();
            let run = |calc: &mut Calculus, &a: &u32| {
                let mut out = Line::new();
                for (q, y, c) in self.row_of_e(a) {
                    let row = g[q as usize].iter().map(|(&k, z)| (k, z, c));
                    multiply(calc, self.state(a), y, row, &mut out);
                }
                (a, out)
            };
            let sources: Vec<u32> = sources.into_iter().collect();
            let products: FxHashMap<u32, Line> =
                sources.par_iter().map_init(|| calc.fresh(), run).collect();
            for b in list {
                for (a, c) in &self.h[b] {
                    products[a].iter().for_each(|(&k, y)| add_to(&mut g[b], k, y.clone(), -c));
                }
            }
        }
        g
    }

    /// The row to the given block for a row from `st` to the pieces.
    fn row(&self, calc: &mut Calculus, st: &[Strand], line: &Line) -> Line {
        let (mut out, mut short) = (Line::new(), Line::new());
        for (&i, y) in line {
            let (a, from) = (self.origin[i as usize].0, &self.part(i).from);
            match number(y) {
                Some(c) => add_to(&mut out, a, from.map.clone(), c),
                None => add_to(&mut short, a, calc.mul(st, y, &from.short), 1),
            }
        }
        for (a, y) in short {
            add_to(&mut out, a, calc.mul(st, &y, &self.big.object(a as usize).idem), 1);
        }
        out
    }

    /// The column from the given block for a column from the pieces.
    fn column(&self, calc: &mut Calculus, line: &Line) -> Line {
        let (mut out, mut short) = (Line::new(), Line::new());
        for (&i, y) in line {
            let (a, to) = (self.origin[i as usize].0, &self.part(i).to);
            match number(y) {
                Some(c) => add_to(&mut out, a, to.map.clone(), c),
                None => {
                    let st = &self.big.object(a as usize).state;
                    add_to(&mut short, a, calc.mul(st, &to.short, y), 1);
                }
            }
        }
        for (a, y) in short {
            let x = self.big.object(a as usize);
            add_to(&mut out, a, calc.mul(&x.state, &x.idem, &y), 1);
        }
        out
    }

    /// The lift of the new block, and the row by whose boundary the lifts differ, for the rows
    /// `back` of `g`.
    fn lifts(&self, calc: &mut Calculus, back: &[Line]) -> (Line, Line) {
        let (point, mut v, mut start) = (&self.big.point, Line::new(), Line::new());
        for (&a, x) in &self.big.v {
            let parts = &self.parts[self.big.summands[a as usize].object as usize];
            for (q, part) in (self.first[a as usize]..).zip(parts) {
                let x = calc.mul(point, x, &part.to.short);
                let row = back[q as usize].iter().map(|(&k, y)| (k, y, 1));
                multiply(calc, point, &x, row, &mut v);
                let own = &self.h[q as usize];
                own.iter().for_each(|&(b, c)| add_to(&mut start, b, x.clone(), c));
            }
        }
        let (h, _) = self.forward(calc, point, start);
        (v, self.row(calc, point, &h))
    }

    /// The new block, with the differential and the augmentation and lift given.
    fn block(&self, kept: &[u32], d: Vec<Line>, u: Line, v: Line) -> Block {
        let mut number = vec![u32::MAX; self.kinds.len()];
        let (mut objects, mut summands) = (Vec::new(), Vec::with_capacity(kept.len()));
        for &a in kept {
            let piece = self.pieces[a as usize];
            let k = piece.object as usize;
            // only the kinds that occur
            if number[k] == u32::MAX {
                number[k] = objects.len() as u32;
                objects.push(self.kinds[k].clone());
            }
            summands.push(Summand { object: number[k], ..piece });
        }
        Block { point: self.big.point.clone(), objects, summands, d, u, v }
    }
}

/// The minimal retract of `big`, with the pieces of its objects.
pub fn reduce(calc: &mut Calculus, big: &Block, pieces: &Pieces) -> (Retract, Counts) {
    let work = Work::new(calc, big, pieces);
    let n = work.pieces.len() as u32;
    let kept: Vec<u32> = (0..n).filter(|&a| work.role[a as usize] == Role::Kept).collect();
    let new: FxHashMap<u32, u32> = kept.iter().copied().zip(0..).collect();
    let rename = |l: Line| l.into_iter().map(|(k, x)| (new[&k], x)).collect::<Line>();
    let run = |calc: &mut Calculus, &k: &u32| {
        let (f, d) = work.forward(calc, work.state(k), line(&work.i[k as usize]));
        (work.row(calc, work.state(k), &f), rename(d))
    };
    let (f, d): (Vec<Line>, Vec<Line>) =
        kept.par_iter().map_init(|| calc.fresh(), run).collect::<Vec<_>>().into_iter().unzip();
    let back = work.backward(calc);
    let (v, h) = work.lifts(calc, &back);
    let mut u = Line::new();
    for ((&k, row), i) in kept.iter().zip(&f).zip(0..) {
        for (a, x) in row {
            if let Some(y) = big.u.get(a) {
                add_to(&mut u, i, calc.mul(work.state(k), x, y), 1);
            }
        }
    }
    let mut columns = vec![Line::new(); kept.len()];
    for (q, row) in back.into_iter().enumerate() {
        row.into_iter().for_each(|(k, y)| {
            columns[new[&k] as usize].insert(q as u32, y);
        });
    }
    let run = |calc: &mut Calculus, l: &Line| work.column(calc, l);
    let columns: Vec<Line> = columns.par_iter().map_init(|| calc.fresh(), run).collect();
    let mut g = vec![Line::new(); big.len()];
    for (i, column) in columns.into_iter().enumerate() {
        column.into_iter().for_each(|(a, x)| {
            g[a as usize].insert(i as u32, x);
        });
    }
    let small = work.block(&kept, d, u, rename(v));
    let cancelled = (n as usize - kept.len()) / 2;
    let counts = Counts { pieces: n as usize, cancelled, kinds: small.objects.len() };
    (Retract { small, f, g, h }, counts)
}
