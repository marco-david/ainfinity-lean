//! The cone of cubes: the resolution of the cup module, glued from the cubes of the standard
//! modules one summand at a time; port of the class `Cone` of `scripts/klrw_cone.py` with
//! `product=True`.

use crate::algebra::Algebra;
use crate::basis::{basis_word, strands_of};
use crate::blockcube::{BlockStat, Run, Tables, LEAF_STAGES};
use crate::cube::{product_cube, ProductCube, ShortState};
use crate::dynkin::{sequences, MinusculeWeight};
use crate::grading::{Deg, Multigrading};
use crate::solver::Sparse;
use crate::system::System;
use crate::types::{Elt, Op, Row, RowElt, State, Strand, Word};
use crate::HomSpace;
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::collections::BTreeMap;
use std::time::Instant;

/// The position of the last red strand; `last_red` in Python.
fn last_red(st: &[Strand]) -> usize {
    st.iter().rposition(|s| s.is_red()).expect("a state without red strands")
}

/// Whether the strands are black of different colours that are not joined in the diagram;
/// `is_far` in Python.
fn is_far(wt: &MinusculeWeight, x: Strand, y: Strand) -> bool {
    match (x, y) {
        (Strand::Black(a), Strand::Black(b)) => a != b && !wt.diagram.adjacent(a, b),
        _ => false,
    }
}

/// A word of far crossings from `src` to `tgt`, or `None`: from the right to the left, the last
/// strand of the right kind moves to its place; `far_word` in Python.
pub fn far_word(wt: &MinusculeWeight, src: &[Strand], tgt: &[Strand]) -> Option<Word> {
    let (mut cur, mut word) = (src.to_vec(), Word::new());
    for p in (0..cur.len()).rev() {
        if cur[p] == tgt[p] {
            continue;
        }
        let q = cur[..p].iter().rposition(|&s| s == tgt[p])?;
        if cur[p].is_red() || tgt[p].is_red() {
            return None;
        }
        for k in q..p {
            if !is_far(wt, cur[k], cur[k + 1]) {
                return None;
            }
            cur.swap(k, k + 1);
            word.push(Op::cross(k));
        }
    }
    Some(word)
}

/// The terms of `KLRW.moveElt` from the state `st`: for each colour with a strand of the last
/// block that is far from all strands to its right, the sign, the state after the strand has
/// moved to the left of the red strand, and the word of this move; `move_terms` in Python.
pub fn move_terms(wt: &MinusculeWeight, st: &[Strand]) -> Vec<(i64, State, Word)> {
    let a = last_red(st);
    let mut out = Vec::new();
    for q in a + 1..st.len() {
        if st[q + 1..].iter().all(|&s| is_far(wt, st[q], s)) {
            let smaller = st[a + 1..].iter().filter(|&&s| s < st[q]).count();
            let mut moved = st.to_vec();
            moved[a..=q].rotate_right(1);
            let word = (a..q).rev().map(Op::cross).collect();
            out.push((if smaller % 2 == 1 { -1 } else { 1 }, moved, word));
        }
    }
    out
}

/// `KLRW.moveElt` from `src` to `tgt` in normal form, 0 if no strand of `src` moves into the far
/// class of `tgt`; `move_elt` in Python.
pub fn move_elt(wt: &MinusculeWeight, alg: &mut Algebra, src: &[Strand], tgt: &[Strand]) -> Elt {
    let mut elt: BTreeMap<Word, i64> = BTreeMap::new();
    for (sign, moved, mut word) in move_terms(wt, src) {
        if let Some(far) = far_word(wt, &moved, tgt) {
            word.extend(far);
            elt.insert(word, sign);
        }
    }
    alg.element(src, elt.iter().map(|(w, &c)| (w.as_slice(), c)))
}

/// A cube in the cone with its components to the cubes before.
pub struct Glued {
    /// The number of its first summand in the cone.
    pub first: usize,
    /// The homological degree of its first summand.
    pub level: usize,
    /// The number of its weight in the linear extension.
    pub tag: usize,
    /// The cube.
    pub cube: ProductCube,
    /// The multidegree by which the cube is shifted.
    pub shift: Deg,
    /// The components from its summands to the summands of the cubes before, by the numbers in
    /// the cone.
    pub rows: Vec<Row>,
}

/// The number of rounds of [`Leaf::divide`] before all basis words are tried.
const DIVISIONS: usize = 4;

/// The most dots that [`Leaf::divide`] adds to those of the word that it divides.
const EXTRA_DOTS: usize = 2;

/// One system of the triangular lifting: the components from a state to the summands whose
/// last target is `c`, with the row of `c` only.
struct Leaf<'a> {
    /// The source that each word of a component has: its state has `n` strands.
    n: usize,
    blacks: Vec<u8>,
    /// For each source: the summand, the space of the components to it with their degree (if
    /// the states have the same strands), and its component to `c` with its sign.
    sources: Vec<(u32, Option<(HomSpace, Deg)>, RowElt<'a>, i64)>,
    /// The unknowns: the summand and the word.
    cands: Vec<(u32, Word)>,
    tried: FxHashSet<(u32, Word)>,
    system: System,
    /// The words of the row that occur in the right side or in a column.
    seen: FxHashSet<Word>,
}

impl<'a> Leaf<'a> {
    fn new(cone: &'a Cone, st: &[Strand], shift: Deg, c: usize, sources: &[usize]) -> Leaf<'a> {
        let source = |&b: &usize| {
            let space = HomSpace::new(&cone.grad, st, &cone.state(b));
            let mut edges = cone.outgoing(b).filter(|e| e.0 == c);
            let (_, edge, sign) = edges.next().expect("a component to the target");
            (b as u32, space.map(|s| (s, cone.shift(b) - shift)), edge, sign)
        };
        let blacks = (0..st.len()).filter(|&p| !st[p].is_red()).map(|p| p as u8).collect();
        Leaf {
            n: st.len(),
            blacks,
            sources: sources.iter().map(source).collect(),
            cands: Vec::new(),
            tried: FxHashSet::default(),
            system: System::new(),
            seen: FxHashSet::default(),
        }
    }

    /// Adds the unknown `word` to the source `i`, if it is new; its column is the product with
    /// the component to the target.  Returns the words of the column that were not seen yet.
    fn push(&mut self, alg: &mut Algebra, st: &[Strand], i: usize, word: Word) -> Vec<Word> {
        let (b, _, edge, sign) = &self.sources[i];
        if !self.tried.insert((*b, word.clone())) {
            return Vec::new();
        }
        let first = alg.first_factor(st, [(word.as_slice(), 1)], 0);
        let mut xy = alg.times(&first, edge.iter(), 0);
        xy.scale(*sign);
        let seen = &mut self.seen;
        let new = xy.iter().filter(|t| seen.insert(t.0.clone())).map(|t| t.0.clone()).collect();
        self.system.push([(0, xy)]);
        self.cands.push((*b, word));
        new
    }

    /// The words `x` to the source `i` for which the word `w` of the row can be the leading
    /// term of the product of `x` with a term `t` of the component to the target: the strands
    /// of `x` go where those of `w` go, followed backwards along `t`.  The degree gives the
    /// number of dots of `x`: the dots of `w`, or some of them, or at most [`EXTRA_DOTS`] more.
    fn divide(&self, grad: &Multigrading, st: &[Strand], i: usize, w: &[Op]) -> Vec<Word> {
        let n = self.n;
        let (_, Some((space, deg)), edge, _) = &self.sources[i] else { return Vec::new() };
        let (target, dots) = strands_of(n, w);
        let mut out = Vec::new();
        for (t, _) in edge.iter() {
            let (along, _) = strands_of(n, t);
            let mut back = [0u8; crate::MAX_STRANDS];
            (0..n).for_each(|j| back[along[j] as usize] = j as u8);
            let pos: Vec<u8> = (0..n).map(|p| back[target[p] as usize]).collect();
            let Some(k) = space.dots_of(grad, st, deg, &pos) else { continue };
            if k <= dots.len() {
                for keep in subsets(&dots, k) {
                    out.push(basis_word(&pos, &keep));
                }
            } else if k - dots.len() <= EXTRA_DOTS {
                for more in multisets(&self.blacks, k - dots.len()) {
                    let all: Vec<u8> = dots.iter().copied().chain(more).collect();
                    out.push(basis_word(&pos, &all));
                }
            }
        }
        out
    }

    /// A solution of the leaf with the right side `rhs`: first with the unknowns that
    /// [`Leaf::divide`] gives for the words of the right side, then for the new words of their
    /// columns, [`DIVISIONS`] times; then with all basis words by their numbers of dots, as for
    /// the block cubes.
    ///
    /// The solutions of the first kind are size-reduced: a solution with more terms leaves a
    /// larger right side to the targets after this one.  (At degree 6 of the second cube of
    /// `E6` this is four times fewer terms, and four times less time.)
    fn solve(
        &mut self,
        cone: &Cone,
        alg: &mut Algebra,
        st: &[Strand],
        rhs: Elt,
        stat: &mut Found,
    ) -> Option<Sparse> {
        let mut pending: Vec<Word> = rhs.iter().map(|t| t.0.clone()).collect();
        self.seen.extend(pending.iter().cloned());
        let rhs = [(0, rhs)];
        for round in 0..DIVISIONS {
            let before = self.system.len();
            let mut next = Vec::new();
            for w in &pending {
                for i in 0..self.sources.len() {
                    for x in self.divide(&cone.grad, st, i, w) {
                        next.extend(self.push(alg, st, i, x));
                        stat.products += 1;
                    }
                }
            }
            if self.system.len() == before {
                break;
            }
            if let Some(sol) = self.system.solve(&rhs, true) {
                stat.divisions[round] += 1;
                return Some(sol);
            }
            pending = next;
        }
        for stage in 0..LEAF_STAGES {
            let before = self.system.len();
            for i in 0..self.sources.len() {
                let Some((space, deg)) = &self.sources[i].1 else { continue };
                let words = if stage + 1 < LEAF_STAGES {
                    space.basis_with_dots(&cone.grad, deg, stage)
                } else {
                    let mut all = space.basis(&cone.grad, deg);
                    all.retain(|w| w.iter().filter(|o| o.is_dot()).count() >= stage);
                    all
                };
                for w in words {
                    self.push(alg, st, i, w);
                    stat.products += 1;
                }
            }
            if self.system.len() > before {
                if let Some(sol) = self.system.solve(&rhs, false) {
                    stat.leaf_stages[stage] += 1;
                    return Some(sol);
                }
            }
        }
        None
    }
}

/// The sublists of `k` entries of `list`, without repetitions of equal sublists.
fn subsets(list: &[u8], k: usize) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = vec![Vec::new()];
    for (i, &x) in list.iter().enumerate() {
        let longer = out.iter().filter(|s| s.len() < k).cloned().map(|mut s| {
            s.push(x);
            s
        });
        let longer: Vec<Vec<u8>> = longer.collect();
        out.retain(|s| s.len() + (list.len() - i - 1) >= k);
        out.extend(longer);
    }
    out.retain(|s| s.len() == k);
    out.sort_unstable();
    out.dedup();
    out
}

/// The multisets of `k` entries of the increasing list `list`.
fn multisets(list: &[u8], k: usize) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = vec![Vec::new()];
    for _ in 0..k {
        let step = |s: &Vec<u8>| {
            let from = s.last().copied().unwrap_or(0);
            let longer = move |&x: &u8| s.iter().copied().chain([x]).collect::<Vec<u8>>();
            list.iter().filter(move |&&x| x >= from).map(longer).collect::<Vec<_>>()
        };
        out = out.iter().flat_map(step).collect();
    }
    out
}

/// The components from one summand to the cubes before, and what was needed to find them.
#[derive(Default)]
struct Found {
    row: Row,
    products: usize,
    /// The number of unknowns, over all systems.
    columns: usize,
    /// The largest number of unknowns of one system.
    largest: usize,
    /// The number of steps, 0 if there was no linear system.
    steps: usize,
    coefficients: Vec<u64>,
    /// With the triangular lifting: the number of leaves, and how many of them were solved at
    /// each step of the candidates.
    leaves: usize,
    leaf_stages: [usize; LEAF_STAGES],
    /// The numbers of leaves that were solved in each round of [`Leaf::divide`].
    divisions: [usize; DIVISIONS],
}

/// The glued complex; `Cone` in Python.
pub struct Cone<'a> {
    wt: &'a MinusculeWeight,
    grad: Multigrading,
    /// The cubes in their order.
    pub cubes: Vec<Glued>,
    /// For each summand the sources of the components from later cubes.
    sources: Vec<Vec<u32>>,
    /// The statistics of Python: `first step`, `second step`, `largest system`,
    /// `coefficient N`.
    pub stat: BTreeMap<String, u64>,
    /// The statistics of the block cubes.
    pub blocks: BlockStat,
    /// The time limit, and whether to report on stderr after each degree of a cube.
    run: Run,
}

impl<'a> Cone<'a> {
    /// The cone for the cup state with the colours `seq`, without the cubes of a level above
    /// `max_level`.  `log` gets one line for each cube.  Uses the threads of the current rayon
    /// pool; the result does not depend on their number.
    pub fn new(
        wt: &'a MinusculeWeight,
        seq: &[u8],
        max_level: usize,
        run: &Run,
        mut log: impl FnMut(&str),
    ) -> Result<Cone<'a>, String> {
        let grad = Multigrading::new(wt, &[wt.k, wt.dual]);
        let seqs = sequences(wt, seq);
        let (mut tables, mut blocks) = (Tables::new(), BlockStat::default());
        // the cubes in the order of Python, since the tables can depend on it
        let mut cubes = Vec::new();
        for (tag, mu) in wt.linear_extension().iter().enumerate() {
            let s = seqs.iter().find(|s| s.weight == *mu).expect("a weight");
            if s.left.len() > max_level {
                continue;
            }
            let colours = (s.left.as_slice(), s.right.as_slice());
            let cube = product_cube(wt, &grad, colours, &mut tables, run, &mut blocks)?;
            cubes.push((s.left.len(), tag, cube));
        }
        drop(tables);
        let grad = Multigrading::new(wt, &[wt.dual, wt.k]);
        let (sources, stat) = (Vec::new(), BTreeMap::new());
        let mut cone = Cone { wt, grad, cubes: Vec::new(), sources, stat, blocks, run: *run };
        cubes.sort_by_key(|c| c.0);
        let mut cubes = cubes.into_iter().peekable();
        while let Some(level) = cubes.peek().map(|c| c.0) {
            // the cubes of one level do not see each other
            let mut new: Vec<Glued> = Vec::new();
            while let Some((_, tag, cube)) = cubes.next_if(|c| c.0 == level) {
                let start = Instant::now();
                let first = new.last().map_or(cone.sources.len(), |g| g.first + g.cube.len());
                let (glued, products, columns) = cone.attach(cube, level, tag, first)?;
                log(&format!(
                    "  cube {tag} of degree {level} at {first}: {} summands, {} components to the \
                     cubes before ({:.2} s, {products} products, {columns} candidate columns)",
                    glued.cube.len(),
                    glued.rows.iter().map(|r| r.count()).sum::<usize>(),
                    start.elapsed().as_secs_f64()
                ));
                new.push(glued);
            }
            for glued in new {
                cone.sources.resize_with(glued.first + glued.cube.len(), Vec::new);
                for (a, row) in glued.rows.iter().enumerate() {
                    for (b, _) in row.iter() {
                        cone.sources[b as usize].push((glued.first + a) as u32);
                    }
                }
                cone.cubes.push(glued);
            }
        }
        Ok(cone)
    }

    /// The number of summands.
    pub fn len(&self) -> usize {
        self.sources.len()
    }

    /// Whether there are no summands.
    pub fn is_empty(&self) -> bool {
        self.sources.is_empty()
    }

    /// The number of the cube of a summand.
    pub fn block(&self, a: usize) -> usize {
        self.cubes.partition_point(|g| g.first <= a) - 1
    }

    /// The cube of a summand and its number in the cube.
    pub fn locate(&self, a: usize) -> (&Glued, usize) {
        let i = self.block(a);
        (&self.cubes[i], a - self.cubes[i].first)
    }

    /// The state of a summand, with the red labels `[wt.dual, wt.k]`.
    pub fn state(&self, a: usize) -> ShortState {
        let (glued, a) = self.locate(a);
        glued.cube.state(a)
    }

    /// The homological degree of a summand.
    pub fn h(&self, a: usize) -> usize {
        let (glued, a) = self.locate(a);
        glued.level + glued.cube.h(a) as usize
    }

    /// The multidegree of a summand.
    pub fn shift(&self, a: usize) -> Deg {
        let (glued, a) = self.locate(a);
        glued.shift + glued.cube.shift(a)
    }

    /// The components from a summand, by increasing target: the target, the element and a sign.
    pub fn outgoing(&self, a: usize) -> impl Iterator<Item = (usize, RowElt<'_>, i64)> + '_ {
        let (glued, a) = self.locate(a);
        let before = glued.rows[a].iter().map(|(b, x)| (b as usize, x, 1));
        before.chain(glued.cube.outgoing(a).map(|(b, x, sign)| (glued.first + b, x, sign)))
    }

    fn incoming(&self, c: usize) -> impl Iterator<Item = usize> + '_ {
        let (glued, c0) = self.locate(c);
        let own = glued.cube.incoming(c0).map(|a| glued.first + a);
        own.chain(self.sources[c].iter().map(|&a| a as usize))
    }

    fn algebra(&self) -> Algebra {
        Algebra::new(&self.wt.diagram, self.grad.red_labels())
    }

    /// The components from the summands of `cube` to the complex so far, and the shift of the
    /// cube; `attach` in Python.  Also returns the numbers of products and of unknowns.
    fn attach(
        &mut self,
        cube: ProductCube,
        level: usize,
        tag: usize,
        first: usize,
    ) -> Result<(Glued, usize, usize), String> {
        let rows = vec![Row::default(); cube.len()];
        let mut glued = Glued { first, level, tag, cube, shift: Deg::ZERO, rows };
        if self.cubes.is_empty() {
            return Ok((glued, 0, 0));
        }
        let start = glued.cube.state(0);
        let mut alg = self.algebra();
        let (mut base, mut lead) = (None, Vec::new());
        for lower in self.cubes.iter().filter(|g| g.level + 1 == level) {
            let x = move_elt(self.wt, &mut alg, &start, &lower.cube.state(0));
            if let Some((word, _)) = x.iter().next() {
                let shift = self.shift(lower.first) - self.grad.ops(&start, word);
                if *base.get_or_insert(shift) != shift {
                    return Err("the leading components are not homogeneous".into());
                }
                lead.push((lower.first as u32, x));
            }
        }
        let Some(base) = base else {
            let text = "has no component to the degree below";
            return Err(format!("the cube of {start:?} {text}"));
        };
        glued.shift = base - glued.cube.shift(0);
        glued.rows[0] = Row::new(lead);
        let mut order: Vec<usize> = (0..glued.cube.len()).collect();
        order.sort_by_key(|&a| glued.cube.h(a));
        let (mut products, mut columns) = (0, 0);
        for part in order.chunk_by(|&a, &b| glued.cube.h(a) == glued.cube.h(b)) {
            let clock = Instant::now();
            let found: Vec<Result<Found, String>> = part
                .par_iter()
                .map_init(|| self.algebra(), |alg, &a| self.components(alg, &glued, a))
                .collect();
            if self.run.progress > 0 {
                let done: Vec<&Found> = found.iter().flatten().collect();
                let stages = |i: usize| done.iter().map(|f| f.leaf_stages[i]).sum::<usize>();
                eprintln!(
                    "  cube {tag}, degree {} of the cube: {} summands, {} with a system, {:.2} s, \
                     {} products, {} columns, largest system {}, {} components, {} terms; \
                     {} leaves (division {:?}; all words with dots 0: {}, 1: {}, 2: {}, all: {})",
                    glued.cube.h(part[0]),
                    part.len(),
                    done.iter().filter(|f| f.steps > 0).count(),
                    clock.elapsed().as_secs_f64(),
                    done.iter().map(|f| f.products).sum::<usize>(),
                    done.iter().map(|f| f.columns).sum::<usize>(),
                    done.iter().map(|f| f.largest).max().unwrap_or(0),
                    done.iter().map(|f| f.row.count()).sum::<usize>(),
                    done.iter().map(|f| f.coefficients.len()).sum::<usize>(),
                    done.iter().map(|f| f.leaves).sum::<usize>(),
                    (0..DIVISIONS)
                        .map(|i| done.iter().map(|f| f.divisions[i]).sum())
                        .collect::<Vec<usize>>(),
                    stages(0),
                    stages(1),
                    stages(2),
                    stages(3)
                );
            }
            for (&a, found) in part.iter().zip(found) {
                let found = found?;
                products += found.products;
                columns += found.columns;
                if found.steps > 0 {
                    let step = if found.steps > 1 { "second step" } else { "first step" };
                    *self.stat.entry(step.into()).or_default() += 1;
                    let largest = self.stat.entry("largest system".into()).or_default();
                    *largest = (*largest).max(found.largest as u64);
                }
                for c in found.coefficients {
                    *self.stat.entry(format!("coefficient {c}")).or_default() += 1;
                }
                glued.rows[a] = found.row;
            }
        }
        Ok((glued, products, columns))
    }

    /// The components from the summand `a` of `glued` to the complex so far, when those of the
    /// summands of smaller degree are known: the body of the loop of `attach` in Python.
    fn components(&self, alg: &mut Algebra, glued: &Glued, a: usize) -> Result<Found, String> {
        if self.run.deadline.is_some_and(|d| Instant::now() > d) {
            return Err("the time limit is reached".into());
        }
        let st = glued.cube.state(a);
        let known = &glued.rows[a];
        let mut out = Found::default();
        let mut rhs: BTreeMap<u32, Elt> = BTreeMap::new();
        for (a2, x, sign) in glued.cube.outgoing(a) {
            let first = alg.first_factor(&st, x.iter(), 0);
            for (b, y) in glued.rows[a2].iter() {
                rhs.entry(b).or_default().absorb(alg.times(&first, y.iter(), 0), -sign);
                out.products += 1;
            }
        }
        for (b, x) in known.iter() {
            let first = alg.first_factor(&st, x.iter(), 0);
            for (c, y, sign) in self.outgoing(b as usize) {
                rhs.entry(c as u32).or_default().absorb(alg.times(&first, y.iter(), 0), -sign);
                out.products += 1;
            }
        }
        let flat: Vec<(u32, Elt)> = rhs.into_iter().filter(|e| !e.1.is_empty()).collect();
        if flat.is_empty() {
            out.row = known.clone();
            return Ok(out);
        }
        if self.run.lift_cone {
            return self.lift(alg, glued, a, flat, out);
        }
        let h = glued.level + glued.cube.h(a) as usize;
        let shift = glued.shift + glued.cube.shift(a);
        let mut cands: Vec<(u32, Word)> = Vec::new();
        let mut system = System::new();
        let mut seen: FxHashSet<usize> = FxHashSet::default();
        let mut frontier: FxHashSet<u32> = flat.iter().map(|e| e.0).collect();
        let mut sol = None;
        for step in 1..=6 {
            let sources = frontier.iter().flat_map(|&c| self.incoming(c as usize));
            let mut new: Vec<usize> = sources.filter(|b| !seen.contains(b)).collect();
            new.sort_unstable();
            new.dedup();
            for &b in &new {
                if self.h(b) + 1 != h || known.get(b as u32).is_some() {
                    continue;
                }
                let deg = self.shift(b) - shift;
                let Some(space) = HomSpace::new(&self.grad, &st, &self.state(b)) else { continue };
                for word in space.basis(&self.grad, &deg) {
                    // the words of a basis are normal
                    let first = alg.first_factor(&st, [(word.as_slice(), 1)], 0);
                    system.push(self.outgoing(b).map(|(c, y, sign)| {
                        let mut xy = alg.times(&first, y.iter(), 0);
                        xy.scale(sign);
                        out.products += 1;
                        (c as u32, xy)
                    }));
                    cands.push((b as u32, word));
                }
            }
            if new.is_empty() {
                break;
            }
            seen.extend(new);
            sol = system.solve(&flat, true);
            if sol.is_some() {
                out.steps = step;
                break;
            }
            frontier = system.targets();
        }
        let Some(sol) = sol else {
            return Err(format!(
                "no components found for the summand {a} of the cube of {:?}",
                glued.cube.state(0)
            ));
        };
        out.columns = system.len();
        out.largest = system.len();
        let mut row: BTreeMap<u32, Elt> = known.iter().map(|(b, x)| (b, x.to_elt())).collect();
        for (k, v) in sol {
            out.coefficients.push(v.unsigned_abs());
            let (b, word) = &cands[k as usize];
            row.entry(*b).or_default().add_term(word, v);
        }
        out.row = Row::new(row.into_iter().collect());
        Ok(out)
    }

    /// The triangular lifting of `BlockCube::lift`, for the cone: the components from the summand
    /// `a` of `glued` with `x ; d = rhs`, one target at a time.
    ///
    /// Every component of the cone lowers the position.  So the targets can be taken from the
    /// last position to the first, and the unknowns at a target `c` are the components to the
    /// summands whose last target is `c`: inside a cube these are the vertices `c + e_i` for the
    /// strands `i` after the last bound strand of `c`.  The other components of these summands
    /// go to earlier targets, where they are subtracted from the right side.  The summands with
    /// a known component (the bottoms of the cubes one level down, for the bottom of the new
    /// cube) are not unknowns.
    fn lift(
        &self,
        alg: &mut Algebra,
        glued: &Glued,
        a: usize,
        flat: Vec<(u32, Elt)>,
        mut out: Found,
    ) -> Result<Found, String> {
        let st = glued.cube.state(a);
        let known = &glued.rows[a];
        let shift = glued.shift + glued.cube.shift(a);
        let mut residual: BTreeMap<u32, Elt> = flat.into_iter().collect();
        let mut row: BTreeMap<u32, Elt> = known.iter().map(|(b, x)| (b, x.to_elt())).collect();
        out.steps = 1;
        while let Some((c, rhs)) = residual.pop_last() {
            if rhs.is_empty() {
                continue;
            }
            out.leaves += 1;
            let last = |b: usize| self.outgoing(b).map(|e| e.0).max() == Some(c as usize);
            let mut sources: Vec<usize> = self
                .incoming(c as usize)
                .filter(|&b| known.get(b as u32).is_none() && last(b))
                .collect();
            sources.sort_unstable();
            let mut leaf = Leaf::new(self, &st, shift, c as usize, &sources);
            let Some(sol) = leaf.solve(self, alg, &st, rhs, &mut out) else {
                return Err(format!(
                    "no components found for the summand {a} of the cube of {:?}: the lifting \
                     has no solution at the target {c} ({} sources, {} unknowns)",
                    glued.cube.state(0),
                    sources.len(),
                    leaf.system.len()
                ));
            };
            out.columns += leaf.system.len();
            out.largest = out.largest.max(leaf.system.len());
            let mut lifts: BTreeMap<u32, Elt> = BTreeMap::new();
            for (k, v) in sol {
                out.coefficients.push(v.unsigned_abs());
                let (b, w) = &leaf.cands[k as usize];
                lifts.entry(*b).or_default().add_term(w, v);
            }
            for (b, x) in lifts {
                let first = alg.first_factor(&st, x.words(), 0);
                for (c2, y, sign) in self.outgoing(b as usize) {
                    if c2 != c as usize {
                        let xy = alg.times(&first, y.iter(), 0);
                        residual.entry(c2 as u32).or_default().absorb(xy, -sign);
                        out.products += 1;
                    }
                }
                row.entry(b).or_default().absorb(x, 1);
            }
        }
        out.row = Row::new(row.into_iter().filter(|e| !e.1.is_empty()).collect());
        Ok(out)
    }

    /// The numbers of components: all, and those between different cubes.
    pub fn count(&self) -> (usize, usize) {
        let mut out = (0, 0);
        for g in &self.cubes {
            let between: usize = g.rows.iter().map(|r| r.count()).sum();
            let inside: usize = (0..g.cube.len()).map(|a| g.cube.outgoing(a).count()).sum();
            out.0 += inside + between;
            out.1 += between;
        }
        out
    }

    /// Checks that every component lowers the position and lowers the degree by one, and that
    /// the differential squares to zero; `check` in Python.
    pub fn check(&self) -> Result<(), String> {
        let row = |alg: &mut Algebra, a: usize| -> Result<(), String> {
            let st = self.state(a);
            let mut acc: BTreeMap<usize, Elt> = BTreeMap::new();
            for (b, x, sign) in self.outgoing(a) {
                if b >= a {
                    return Err("the differential does not lower the position".into());
                }
                if self.h(a) != self.h(b) + 1 {
                    return Err("a component does not lower the degree by one".into());
                }
                let first = alg.first_factor(&st, x.iter(), 0);
                for (c, y, sign2) in self.outgoing(b) {
                    let xy = alg.times(&first, y.iter(), 0);
                    acc.entry(c).or_default().absorb(xy, sign * sign2);
                }
            }
            if acc.values().any(|x| !x.is_empty()) {
                return Err("the glued differential does not square to zero".into());
            }
            Ok(())
        };
        (0..self.len()).into_par_iter().map_init(|| self.algebra(), row).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Strand::{Black as B, Red as R};

    #[test]
    fn moves_of_a_strand() {
        let wt = MinusculeWeight::new('A', 3, 2).unwrap();
        let st = [R(0), B(2), R(1), B(2), B(1), B(3)];
        let terms = move_terms(&wt, &st);
        let codes = |w: &Word| w.iter().map(|o| o.code()).collect::<Vec<_>>();
        assert_eq!(terms.len(), 2);
        assert_eq!((terms[0].0, codes(&terms[0].2)), (1, vec![3, 2]));
        assert_eq!(terms[0].1, [R(0), B(2), B(1), R(1), B(2), B(3)]);
        assert_eq!((terms[1].0, codes(&terms[1].2)), (1, vec![4, 3, 2]));
        let (s, t) = ([B(1), B(3), R(0)], [B(3), B(1), R(0)]);
        assert_eq!(codes(&far_word(&wt, &s, &t).unwrap()), [0]);
        assert!(far_word(&wt, &[B(1), B(2)], &[B(2), B(1)]).is_none());
    }
}
