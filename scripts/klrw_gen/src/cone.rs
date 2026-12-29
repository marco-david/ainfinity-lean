//! The cone of cubes: the resolution of the cup module, glued from the cubes of the standard
//! modules one summand at a time.  A port of the class `Cone` of `scripts/klrw_cone.py` with
//! `product=True`; with [`Run::lift_cone`] the components between the cubes are found by a
//! triangular lifting instead (`Cone::lift`), and differ from those of Python; with
//! [`Run::by_need`] by the variant of the module `need`.  [`slices`] computes
//! the same cone in many runs of the program, with files in between.

mod lift;
mod need;
pub mod slices;

use crate::algebra::Algebra;
use crate::basis::{HomSpace, LEAF_STAGES};
use crate::blockcube::{check_length, BlockStat, Run, Tables};
use crate::cube::{product_cube, ProductCube, ShortState};
use crate::dynkin::{sequences, MinusculeWeight};
use crate::grading::{Deg, Multigrading};
use crate::system::System;
use crate::trace;
use crate::types::{Elt, Op, Row, RowElt, State, Strand, Word};
use lift::DIVISIONS;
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
fn far_word(wt: &MinusculeWeight, src: &[Strand], tgt: &[Strand]) -> Option<Word> {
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
fn move_terms(wt: &MinusculeWeight, st: &[Strand]) -> Vec<(i64, State, Word)> {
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
fn move_elt(wt: &MinusculeWeight, alg: &mut Algebra, src: &[Strand], tgt: &[Strand]) -> Elt {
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

/// The cubes of the weights of a level at most `max_level`, each with its level and the number of
/// its weight in the linear extension, by increasing level.  Adds the statistics of the block
/// cubes to `blocks`.  An error, before anything is computed, if a block is too long.
fn product_cubes(
    wt: &MinusculeWeight,
    seq: &[u8],
    max_level: usize,
    run: &Run,
    blocks: &mut BlockStat,
) -> Result<Vec<(usize, usize, ProductCube)>, String> {
    let grad = Multigrading::new(wt, &[wt.k, wt.dual]);
    let seqs = sequences(wt, seq);
    for s in seqs.iter().filter(|s| s.left.len() <= max_level) {
        check_length(&s.left).and(check_length(&s.right)).map_err(|e| e.to_string())?;
    }
    let mut tables = Tables::new();
    // the cubes in the order of Python, since the tables can depend on it
    let mut cubes = Vec::new();
    for (tag, mu) in wt.linear_extension().iter().enumerate() {
        let s = seqs.iter().find(|s| s.weight == *mu).expect("a weight");
        if s.left.len() > max_level {
            continue;
        }
        let colours = (s.left.as_slice(), s.right.as_slice());
        let cube = product_cube(wt, &grad, colours, &mut tables, run, blocks)?;
        cubes.push((s.left.len(), tag, cube));
    }
    cubes.sort_by_key(|c| c.0);
    Ok(cubes)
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
    /// The numbers of leaves that were solved in each round of the division; the last number is
    /// that of all later rounds with [`Run::by_need`].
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
    /// pool; the result does not depend on their number.  An error, before anything is computed, if
    /// a block of these cubes is longer than [`MAX_BLOCK`](crate::blockcube::MAX_BLOCK).
    pub fn new(
        wt: &'a MinusculeWeight,
        seq: &[u8],
        max_level: usize,
        run: &Run,
        mut log: impl FnMut(&str),
    ) -> Result<Cone<'a>, String> {
        let mut cone = Cone::empty(wt, run);
        let cubes = product_cubes(wt, seq, max_level, run, &mut cone.blocks)?;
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

    /// The cone without cubes.
    fn empty(wt: &'a MinusculeWeight, run: &Run) -> Cone<'a> {
        let grad = Multigrading::new(wt, &[wt.dual, wt.k]);
        let (sources, stat, blocks) = (Vec::new(), BTreeMap::new(), BlockStat::default());
        Cone { wt, grad, cubes: Vec::new(), sources, stat, blocks, run: *run }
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
        (glued.shift, glued.rows[0]) = self.leading(&glued.cube, level)?;
        let mut order: Vec<usize> = (0..glued.cube.len()).collect();
        order.sort_by_key(|&a| glued.cube.h(a));
        let (mut products, mut columns) = (0, 0);
        for part in order.chunk_by(|&a, &b| glued.cube.h(a) == glued.cube.h(b)) {
            let (clock, traced) = (Instant::now(), trace::start());
            let found = self.components_of(&glued, part);
            trace::slice(tag, glued.cube.h(part[0]) as usize, traced);
            if self.run.progress > 0 {
                report(tag, glued.cube.h(part[0]), clock.elapsed().as_secs_f64(), &found);
            }
            for (&a, found) in part.iter().zip(found) {
                let found = found?;
                products += found.products;
                columns += found.columns;
                self.record(&found);
                glued.rows[a] = found.row;
            }
        }
        Ok((glued, products, columns))
    }

    /// The leading components of a cube of the degree `level`, from its first summand to the first
    /// summands of the cubes one degree below, and the shift of the cube that makes them
    /// homogeneous.
    fn leading(&self, cube: &ProductCube, level: usize) -> Result<(Deg, Row), String> {
        let start = cube.state(0);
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
        Ok((base - cube.shift(0), Row::new(lead)))
    }

    /// Adds the components from one summand to the statistics of Python.
    fn record(&mut self, found: &Found) {
        if found.steps > 0 {
            let step = if found.steps > 1 { "second step" } else { "first step" };
            *self.stat.entry(step.into()).or_default() += 1;
            let largest = self.stat.entry("largest system".into()).or_default();
            *largest = (*largest).max(found.largest as u64);
        }
        for c in &found.coefficients {
            *self.stat.entry(format!("coefficient {c}")).or_default() += 1;
        }
    }

    /// [`Cone::components`] for each of the summands `part` of `glued`, in parallel.
    fn components_of(&self, glued: &Glued, part: &[usize]) -> Vec<Result<Found, String>> {
        let init = || self.algebra();
        part.par_iter().map_init(init, |alg, &a| self.components(alg, glued, a)).collect()
    }

    /// The components from the summand `a` of `glued` to the complex so far, when those of the
    /// summands of smaller degree are known: the body of the loop of `attach` in Python.
    fn components(&self, alg: &mut Algebra, glued: &Glued, a: usize) -> Result<Found, String> {
        if self.run.deadline.is_some_and(|d| Instant::now() > d) {
            return Err("the time limit is reached".into());
        }
        let mut out = Found::default();
        let flat = self.right_side(alg, glued, a, &mut out);
        if flat.is_empty() {
            out.row = glued.rows[a].clone();
            return Ok(out);
        }
        if self.run.lift_cone {
            self.lift(alg, glued, a, flat, out)
        } else {
            self.frontier(alg, glued, a, flat, out)
        }
    }

    /// Minus the composition of the known components from the summand `a` of `glued`, those inside
    /// the cube and the leading ones, with the components after them: the nonzero entries by
    /// increasing target.  Counts the products in `out`.
    fn right_side(
        &self,
        alg: &mut Algebra,
        glued: &Glued,
        a: usize,
        out: &mut Found,
    ) -> Vec<(u32, Elt)> {
        let st = glued.cube.state(a);
        let mut rhs: BTreeMap<u32, Elt> = BTreeMap::new();
        for (a2, x, sign) in glued.cube.outgoing(a) {
            let first = alg.first_factor(&st, x.iter(), 0);
            for (b, y) in glued.rows[a2].iter() {
                rhs.entry(b).or_default().absorb(alg.times(&first, y.iter(), 0), -sign);
                out.products += 1;
            }
        }
        for (b, x) in glued.rows[a].iter() {
            let first = alg.first_factor(&st, x.iter(), 0);
            for (c, y, sign) in self.outgoing(b as usize) {
                rhs.entry(c as u32).or_default().absorb(alg.times(&first, y.iter(), 0), -sign);
                out.products += 1;
            }
        }
        rhs.into_iter().filter(|e| !e.1.is_empty()).collect()
    }

    /// The components from the summand `a` of `glued` with `x ; d = flat` by the method of Python:
    /// one linear system over a growing set of targets.  `out` is the statistics so far.
    fn frontier(
        &self,
        alg: &mut Algebra,
        glued: &Glued,
        a: usize,
        flat: Vec<(u32, Elt)>,
        mut out: Found,
    ) -> Result<Found, String> {
        let st = glued.cube.state(a);
        let known = &glued.rows[a];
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
        let row = |alg: &mut Algebra, a: usize| self.check_row(alg, a);
        (0..self.len()).into_par_iter().map_init(|| self.algebra(), row).collect()
    }

    /// The checks of [`Cone::check`] for the components from the summand `a` and the products
    /// that start with them.
    fn check_row(&self, alg: &mut Algebra, a: usize) -> Result<(), String> {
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
    }
}

/// Reports on stderr how the components from the summands of the degree `h` of the cube `tag` were
/// found.
fn report(tag: usize, h: u32, seconds: f64, found: &[Result<Found, String>]) {
    let done: Vec<&Found> = found.iter().flatten().collect();
    let sum = |f: &dyn Fn(&Found) -> usize| done.iter().map(|x| f(x)).sum::<usize>();
    let divisions: Vec<usize> = (0..DIVISIONS).map(|i| sum(&|f| f.divisions[i])).collect();
    let stages: [usize; LEAF_STAGES] = std::array::from_fn(|i| sum(&|f| f.leaf_stages[i]));
    eprintln!(
        "  cube {tag}, degree {h} of the cube: {} summands, {} with a system, {seconds:.2} s, \
         {} products, {} columns, largest system {}, {} components, {} terms; \
         {} leaves (division {divisions:?}; all words with dots 0: {}, 1: {}, 2: {}, all: {})",
        found.len(),
        sum(&|f| (f.steps > 0) as usize),
        sum(&|f| f.products),
        sum(&|f| f.columns),
        done.iter().map(|f| f.largest).max().unwrap_or(0),
        sum(&|f| f.row.count()),
        sum(&|f| f.coefficients.len()),
        sum(&|f| f.leaves),
        stages[0],
        stages[1],
        stages[2],
        stages[3]
    );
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
