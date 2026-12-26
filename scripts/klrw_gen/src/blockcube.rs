//! The cube of one block, generated one vertex at a time; port of `scripts/klrw_block_cube.py`.
//!
//! A vertex is a set of bound strands.  It is stored as its *rank* in the iterated cone
//! (`cone_rank` in Python): the strands in the order of the cone are the digits of a binary
//! number, the most significant first.  So the level `j` concerns the vertices in which the
//! strand `j` of the cone is bound, their *suffix* (the strands after it) is the number modulo
//! `2^(m-j-1)`, and the earlier strands are idle.
//!
//! Python orders the vertices by the tuples `ind`.  For a right block that is the order of the
//! ranks, for a left block the order of the ranks read backwards: [`BlockCube::key`].
//!
//! Python finds the components of a vertex by linear systems over a growing set of targets (the
//! *frontier method*).  From 14 strands on these systems become too large.  By default the
//! vertices that the first stage of Python (swaps, at the first set of targets) does not solve
//! are treated by the *triangular lifting* instead (`BlockCube::lift`), which uses that the cube
//! is an iterated cone; see [`Run`] and [`Method`].  For all blocks of `E6` up to 13 strands, and
//! all blocks of the small cases, the first stage solves every vertex, so the tables are those
//! of Python.

use crate::algebra::Algebra;
use crate::basis::{permutations, reduced_word, HomSpace};
use crate::dynkin::MinusculeWeight;
use crate::grading::{Deg, Multigrading};
use crate::system::System;
use crate::types::{Elt, Op, Row, RowElt, State, Strand, Word};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::io::Write;
use std::sync::Arc;
use std::time::Instant;

/// The number of stages of the frontier method, in which Python searches the components of a
/// vertex: swaps, all matchings, the basis elements without dots, those with one dot, all.
pub const STAGES: usize = 5;

/// The index of the triangular lifting in [`BlockStat::stages`].
pub const LIFTED: usize = STAGES;

/// The index of the vertices without a linear system in [`BlockStat::stages`].
pub const TRIVIAL: usize = STAGES + 1;

/// The number of steps in which the candidates of a leaf of the lifting are taken: the basis
/// elements without dots, with at most one dot, with at most two dots, all.
pub const LEAF_STAGES: usize = 4;

/// The marks of the red strands among the numbers of the black strands.
const LEFT: u8 = 254;
const RIGHT: u8 = 255;

/// The side of a block: before (`Left`) or after (`Right`) in the sequence of the strands.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Side {
    /// The block of the first red strand of the stable envelope, `'L'` in Python.
    Left,
    /// The block of the second red strand, `'R'` in Python.
    Right,
}

/// The table of one level: for each suffix the components from the vertex with this suffix, as
/// elements without idle strands, and for each target suffix the sources.
#[derive(Debug, Default)]
pub struct Level {
    /// The components, by the suffix of the source; the targets are suffixes.
    pub rows: Vec<Row>,
    /// The sources of the components into a suffix.
    pub sources: Vec<Vec<u32>>,
}

/// The tables of all levels computed so far, by the side and the word of the strands that are
/// not idle; `BlockCube.tables` in Python.  A table is computed with the idle strands of the
/// first block that needs it, so the tables can depend on the order of the blocks.
#[derive(Default)]
pub struct Tables(FxHashMap<(Side, Vec<u8>), Arc<Level>>);

/// How the components of the vertices with a linear system are found.
///
/// Up to 13 strands of `E6` all methods but `LiftingOnly` give the same tables, those of Python:
/// every vertex is solved by swaps at the first set of targets.  From 14 strands on only the
/// triangular lifting gets through, and its components are not those of the frontier method.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Method {
    /// The first stages of the frontier method (the swaps; with `Run::swaps_only` off also the
    /// matchings), then the triangular lifting.
    #[default]
    Lifting,
    /// All stages of the frontier method, as in Python.
    Frontier,
    /// Only the triangular lifting, to test it.
    LiftingOnly,
}

/// How to run the computation of the tables.  The default is the method that reaches the
/// blocks of 16 strands of `E6`: swaps at the first set of targets, then the lifting with
/// normalized leading components.
#[derive(Clone, Copy, Debug)]
pub struct Run {
    /// How the components are found.
    pub method: Method,
    /// The largest number of steps of the frontier method; 0 for the number of the method: 4
    /// for `Method::Frontier`, as in Python, and 1 before a lifting.
    pub steps: usize,
    /// Leave out the matchings: the vertices that the swaps do not solve are lifted.  (With
    /// the matchings the block of 14 strands of `E6` takes minutes in place of seconds.)
    pub swaps_only: bool,
    /// Let the lifting use the word of the uncorrected component, and then change the lifted
    /// components by a boundary so that the leading component is a single diagram.  Without
    /// this a leaf of the lifting can have no solution.
    pub normalize: bool,
    /// In the cone, find the components between the cubes by the triangular lifting, not by the
    /// method of Python (systems over growing sets of targets).
    pub lift_cone: bool,
    /// Report on stderr after this many vertices of a block (0: never).
    pub progress: usize,
    /// Give up when a vertex would start after this time.
    pub deadline: Option<Instant>,
}

impl Default for Run {
    fn default() -> Run {
        let method = Method::default();
        Run {
            method,
            steps: 0,
            swaps_only: true,
            normalize: true,
            lift_cone: false,
            progress: 0,
            deadline: None,
        }
    }
}

impl Run {
    /// The largest number of steps of the frontier method in this run.
    pub fn frontier_steps(&self) -> usize {
        match (self.steps, self.method) {
            (0, Method::Frontier) => 4,
            (0, _) => 1,
            (steps, _) => steps,
        }
    }
}

/// The seconds of the parts of a computation.
#[derive(Clone, Copy, Debug, Default)]
pub struct Times {
    /// Enumerating the candidates for the components.
    pub candidates: f64,
    /// The products for the right sides and the columns.
    pub products: f64,
    /// Setting up and solving the linear systems.
    pub solver: f64,
}

impl Times {
    /// Adds the times of another computation.
    pub fn add(&mut self, other: &Times) {
        self.candidates += other.candidates;
        self.products += other.products;
        self.solver += other.solver;
    }

    /// The sum of the parts.
    pub fn total(&self) -> f64 {
        self.candidates + self.products + self.solver
    }
}

impl std::fmt::Display for Times {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{:.2} s candidates, {:.2} s products, {:.2} s solver",
            self.candidates, self.products, self.solver
        )
    }
}

/// What is counted for the vertices that were solved in one way.
#[derive(Clone, Copy, Debug, Default)]
pub struct StageStat {
    /// The number of vertices.
    pub vertices: usize,
    /// The time for these vertices, including the stages that failed before.
    pub times: Times,
    /// The number of unknowns, summed over the vertices.
    pub columns: usize,
    /// The largest number of unknowns.
    pub largest: usize,
}

impl StageStat {
    fn add(&mut self, other: &StageStat) {
        self.vertices += other.vertices;
        self.times.add(&other.times);
        self.columns += other.columns;
        self.largest = self.largest.max(other.largest);
    }
}

/// What is counted for the vertices solved by the triangular lifting.
#[derive(Clone, Copy, Debug, Default)]
pub struct LiftStat {
    /// The number of vertices.
    pub vertices: usize,
    /// The number of leaves with a residual that is not zero.
    pub leaves: usize,
    /// The number of leaves by the step of the candidates that solved them.
    pub leaf_stages: [usize; LEAF_STAGES],
    /// The unknowns and the rows of the leaf system with most unknowns.
    pub largest: (usize, usize),
    /// The time for the lifting alone.
    pub times: Times,
    /// The longest time for one vertex, in seconds.
    pub slowest: f64,
    /// The number of targets of the components, with the uncorrected one.
    pub targets: usize,
    /// The number of terms of the components.
    pub terms: usize,
    /// The largest number of terms of the components from one vertex.
    pub most_terms: usize,
    /// The largest absolute value of a coefficient.
    pub coefficient: u64,
    /// The largest number of dots of a term.
    pub dots: usize,
    /// The number of vertices whose leading component was normalized.
    pub normalized: usize,
}

impl LiftStat {
    /// Counts the components of one vertex.
    fn count(&mut self, components: &BTreeMap<u32, Elt>) {
        self.targets = components.values().filter(|x| !x.is_empty()).count();
        for (w, v) in components.values().flatten() {
            self.terms += 1;
            self.coefficient = self.coefficient.max(v.unsigned_abs());
            self.dots = self.dots.max(w.iter().filter(|o| o.is_dot()).count());
        }
        self.most_terms = self.terms;
    }

    /// Adds the statistics of other vertices.
    pub fn add(&mut self, other: &LiftStat) {
        self.vertices += other.vertices;
        self.leaves += other.leaves;
        self.leaf_stages.iter_mut().zip(other.leaf_stages).for_each(|(a, b)| *a += b);
        self.largest = self.largest.max(other.largest);
        self.times.add(&other.times);
        self.slowest = self.slowest.max(other.slowest);
        self.targets += other.targets;
        self.terms += other.terms;
        self.most_terms = self.most_terms.max(other.most_terms);
        self.coefficient = self.coefficient.max(other.coefficient);
        self.dots = self.dots.max(other.dots);
        self.normalized += other.normalized;
    }
}

/// The statistics of a block: by the way in which a vertex was solved.
#[derive(Clone, Debug, Default)]
pub struct BlockStat {
    /// The entry `i < STAGES` is for the stage `i` of the frontier method, then follow the
    /// entries [`LIFTED`] and [`TRIVIAL`] (the vertices that only have the uncorrected
    /// component).
    pub stages: [StageStat; STAGES + 2],
    /// The vertices solved by the triangular lifting, by the number of their bound strands
    /// after the strand of the level.
    pub lifted: BTreeMap<u32, LiftStat>,
    /// The number of vertices solved by the frontier method after its first step.
    pub late_steps: usize,
}

impl BlockStat {
    /// The number of vertices solved.
    pub fn vertices(&self) -> usize {
        self.stages.iter().map(|s| s.vertices).sum()
    }

    /// Adds the statistics of other vertices.
    pub fn add(&mut self, other: &BlockStat) {
        self.stages.iter_mut().zip(&other.stages).for_each(|(a, b)| a.add(b));
        for (k, stat) in &other.lifted {
            self.lifted.entry(*k).or_default().add(stat);
        }
        self.late_steps += other.late_steps;
    }
}

/// Why a block cube was not computed.
#[derive(Clone, Debug)]
pub enum BlockError {
    /// A vertex has no component of the expected form (`NoSolution` in Python), or a step of the
    /// triangular lifting fails, which contradicts the theory.
    NoSolution(String),
    /// The deadline of the [`Run`] has passed.
    Deadline(Box<BlockStat>),
}

impl std::fmt::Display for BlockError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BlockError::NoSolution(text) => f.write_str(text),
            BlockError::Deadline(stat) => {
                write!(f, "stopped by the time limit after {} vertices", stat.vertices())
            }
        }
    }
}

/// The components of one vertex, how they were found, and their description if it is wanted.
struct Solved {
    row: Row,
    stat: BlockStat,
    text: Option<String>,
}

/// The cube of the stable envelope of a word of colours in one block; `BlockCube` in Python.
pub struct BlockCube<'a> {
    grad: &'a Multigrading,
    wt: &'a MinusculeWeight,
    side: Side,
    word: Vec<u8>,
    shifts: Vec<Deg>,
    levels: Vec<Arc<Level>>,
}

/// The digit of the rank for the strand `x` of a block of `m` strands.
fn digit(side: Side, m: usize, x: usize) -> u32 {
    match side {
        Side::Left => 1 << x,
        Side::Right => 1 << (m - 1 - x),
    }
}

/// The word as text, without separators.
pub(crate) fn digits(word: &[u8]) -> String {
    word.iter().map(|c| c.to_string()).collect()
}

/// A number as `m` binary digits.
fn binary(v: u32, m: usize) -> String {
    (0..m).rev().map(|i| if v >> i & 1 == 1 { '1' } else { '0' }).collect()
}

/// A word as text, `c3 d0 ...`.
fn word_text(word: &[Op]) -> String {
    word.iter().map(|o| format!("{o:?}")).collect::<Vec<_>>().join(" ")
}

impl<'a> BlockCube<'a> {
    /// The cube of the word of a block; the tables that are missing are computed (with the
    /// threads of the current rayon pool) and added to `tables`.  `grad` is the multigrading
    /// for the red labels `[wt.k, wt.dual]`.
    pub fn new(
        wt: &'a MinusculeWeight,
        grad: &'a Multigrading,
        side: Side,
        word: &[u8],
        tables: &mut Tables,
        run: &Run,
    ) -> Result<(BlockCube<'a>, BlockStat), BlockError> {
        // in Python an empty block is a right block
        let side = if word.is_empty() { Side::Right } else { side };
        let m = word.len();
        assert!(m < 26, "a block with more than 25 strands");
        let mut cube =
            BlockCube { grad, wt, side, word: word.to_vec(), shifts: Vec::new(), levels: vec![] };
        cube.shifts = Vec::with_capacity(1 << m);
        cube.shifts.push(Deg::ZERO);
        for r in 1u32..1 << m {
            // Python takes the first bound strand of the word; the shift does not depend on this
            // choice only if the cube is homogeneous, so the same choice is made here
            let x = (0..m).find(|&x| r & digit(side, m, x) != 0).expect("a bound strand");
            let (new, ops) = cube.edge(r, digit(side, m, x));
            let shift = cube.shifts[new as usize] - grad.ops(&cube.state(r), &ops);
            cube.shifts.push(shift);
        }
        cube.levels = vec![Arc::default(); m];
        let mut stat = BlockStat::default();
        for j in (0..m).rev() {
            let rest = match side {
                Side::Left => &word[..m - j],
                Side::Right => &word[j..],
            };
            let key = (side, rest.to_vec());
            if !tables.0.contains_key(&key) {
                let level = Arc::new(cube.fill(j, run, &mut stat)?);
                tables.0.insert(key.clone(), level);
            }
            cube.levels[j] = tables.0[&key].clone();
        }
        Ok((cube, stat))
    }

    /// The number of strands.
    pub fn strands(&self) -> usize {
        self.word.len()
    }

    /// The number of vertices.
    pub fn vertices(&self) -> u32 {
        1 << self.word.len()
    }

    // -- vertices ------------------------------------------------------------------------------

    fn bound(&self, r: u32, x: usize) -> bool {
        r & digit(self.side, self.word.len(), x) != 0
    }

    /// The rank of a vertex among the tuples `ind` of Python in their order.
    pub fn key(&self, r: u32) -> u32 {
        match self.side {
            Side::Right => r,
            Side::Left if r == 0 => 0,
            Side::Left => r.reverse_bits() >> (32 - self.word.len()),
        }
    }

    /// The state with its strands marked by their numbers; `marked` in Python.
    fn marked(&self, r: u32) -> Vec<u8> {
        let m = self.word.len();
        let mut out = Vec::with_capacity(m + 2);
        let strands = |bound: bool| (0..m).filter(move |&x| self.bound(r, x) == bound);
        match self.side {
            Side::Left => {
                out.extend(strands(false).rev().map(|x| x as u8));
                out.push(LEFT);
                out.extend(strands(true).map(|x| x as u8));
                out.push(RIGHT);
            }
            Side::Right => {
                out.push(LEFT);
                out.extend(strands(false).map(|x| x as u8));
                out.push(RIGHT);
                out.extend(strands(true).rev().map(|x| x as u8));
            }
        }
        out
    }

    /// The state of a vertex, with the red strands `0`, `1`; `state` in Python.
    pub fn state(&self, r: u32) -> State {
        let strand = |mk| match mk {
            LEFT => Strand::Red(0),
            RIGHT => Strand::Red(1),
            x => Strand::Black(self.word[x as usize]),
        };
        self.marked(r).into_iter().map(strand).collect()
    }

    /// The multidegree of a vertex, as in `stable_envelope`; `shift` in Python.
    pub fn shift(&self, r: u32) -> Deg {
        self.shifts[r as usize]
    }

    /// The uncorrected component that unbinds the strand with the given digit, without its sign:
    /// the target and the word; `edge` in Python.
    fn edge(&self, r: u32, digit: u32) -> (u32, Word) {
        let new = r & !digit;
        (new, reduced_word(&self.marked(r), &self.marked(new)))
    }

    /// The components from `r` that unbind a strand of the level `first` or later: the target,
    /// the element, and the number of idle strands by which its positions have to be moved;
    /// `outgoing` in Python.
    fn outgoing_from(
        &self,
        r: u32,
        first: usize,
    ) -> impl Iterator<Item = (u32, RowElt<'_>, usize)> + '_ {
        let m = self.word.len();
        (first..m).filter(move |&j| r >> (m - 1 - j) & 1 == 1).flat_map(move |j| {
            // the digit of the strand and those after it
            let below = (1u32 << (m - j)) - 1;
            let idle = j - (r >> (m - j)).count_ones() as usize;
            let row = &self.levels[j].rows[(r & (below >> 1)) as usize];
            row.iter().map(move |(t, x)| (r & !below | t, x, idle))
        })
    }

    /// All components from `r`, see `outgoing_from`.
    pub fn outgoing(&self, r: u32) -> impl Iterator<Item = (u32, RowElt<'_>, usize)> + '_ {
        self.outgoing_from(r, 0)
    }

    /// The sources of the components into `r` of the level `first` or later; `incoming` in
    /// Python.
    fn incoming(&self, r: u32, first: usize) -> impl Iterator<Item = u32> + '_ {
        let m = self.word.len();
        (first..m).filter(move |&j| r >> (m - 1 - j) & 1 == 0).flat_map(move |j| {
            let own = 1u32 << (m - 1 - j);
            let sources = &self.levels[j].sources[(r & (own - 1)) as usize];
            sources.iter().map(move |s| r & !(own - 1) | own | s)
        })
    }

    // -- the candidates ------------------------------------------------------------------------

    /// The strands that are bound in `a` but not in `b`, and conversely; `None` if the first are
    /// not one more than the second.
    fn change(&self, a: u32, b: u32) -> Option<(Vec<usize>, Vec<usize>)> {
        let only = |a, b| {
            (0..self.word.len())
                .filter(|&x| self.bound(a, x) && !self.bound(b, x))
                .collect::<Vec<_>>()
        };
        let (removed, added) = (only(a, b), only(b, a));
        (removed.len() == added.len() + 1).then_some((removed, added))
    }

    /// The reduced words from `a` to `b` for the sets of swaps that explain the change from `a`
    /// to `b`: pairs of strands of one colour, one of them bound at the source and the other at
    /// the target, change places; `pairings` and `swap_word` in Python.
    fn swap_words(&self, a: u32, b: u32, out: &mut Vec<Word>) {
        let Some((removed, added)) = self.change(a, b) else { return };
        if added.is_empty() {
            return;
        }
        // the choices of `itertools.product`, the last strand fastest
        let mut choices: Vec<Vec<usize>> = vec![Vec::new()];
        for &y in &added {
            let same = |x: &&usize| self.word[**x] == self.word[y];
            choices = choices
                .iter()
                .flat_map(|c| {
                    let free = removed.iter().filter(same).filter(move |x| !c.contains(x));
                    free.map(move |&x| c.iter().copied().chain([x]).collect())
                })
                .collect();
        }
        for choice in choices {
            let mut change: Vec<u8> = (0..self.word.len() as u8).collect();
            for (&x, &y) in choice.iter().zip(&added) {
                change[x] = y as u8;
                change[y] = x as u8;
            }
            out.extend(self.matching_word(a, b, &change));
        }
    }

    /// The reduced words from `a` to `b` for all matchings of the strands of the colours that
    /// change; `matchings` and `matching_word` in Python.
    fn matching_words(&self, a: u32, b: u32, out: &mut Vec<Word>) {
        let Some((removed, added)) = self.change(a, b) else { return };
        let m = self.word.len();
        let mut colours: Vec<u8> = removed.iter().chain(&added).map(|&x| self.word[x]).collect();
        colours.sort_unstable();
        colours.dedup();
        let groups: Vec<Vec<usize>> =
            colours.iter().map(|&c| (0..m).filter(|&x| self.word[x] == c).collect()).collect();
        let mut changes: Vec<Vec<u8>> = vec![(0..m as u8).collect()];
        for g in &groups {
            changes = changes
                .iter()
                .flat_map(|change| {
                    permutations(g.len()).iter().map(move |p| {
                        let mut change = change.clone();
                        for (i, &x) in g.iter().enumerate() {
                            change[x] = g[p[i] as usize] as u8;
                        }
                        change
                    })
                })
                .collect();
        }
        for change in changes {
            if change.iter().enumerate().any(|(x, &y)| x != y as usize) {
                out.extend(self.matching_word(a, b, &change));
            }
        }
    }

    /// The reduced word from `a` to `b` in which the strand `change[x]` takes the place of the
    /// strand `x`; `None` if its degree is not that of a component.
    fn matching_word(&self, a: u32, b: u32, change: &[u8]) -> Option<Word> {
        let replace = |mk: u8| change.get(mk as usize).copied().unwrap_or(mk);
        let marks: Vec<u8> = self.marked(b).into_iter().map(replace).collect();
        let ops = reduced_word(&self.marked(a), &marks);
        let deg = self.shift(b) - self.shift(a) - self.grad.ops(&self.state(a), &ops);
        self.grad.monomial_exists(&deg).then_some(ops)
    }

    /// The words of the unknowns from `a` to `b`; `candidates` in Python.
    fn candidates(&self, a: u32, b: u32, stage: usize) -> Vec<Word> {
        let mut out = Vec::new();
        match stage {
            0 => self.swap_words(a, b, &mut out),
            1 => self.matching_words(a, b, &mut out),
            _ => {
                let deg = self.shift(b) - self.shift(a);
                if let Some(space) = HomSpace::new(self.grad, &self.state(a), &self.state(b)) {
                    out = match stage {
                        4 => space.basis(self.grad, &deg),
                        _ => space.basis_with_dots(self.grad, &deg, stage - 2),
                    };
                }
            }
        }
        out
    }

    // -- the map of one level ------------------------------------------------------------------

    /// The table of the level `j`, by increasing degree, with the earlier strands idle; `fill`
    /// in Python.  The vertices of one degree do not depend on each other.
    fn fill(&self, j: usize, run: &Run, stat: &mut BlockStat) -> Result<Level, BlockError> {
        let rest = self.word.len() - j - 1;
        let mut rows = vec![Row::default(); 1 << rest];
        for size in 0..=rest as u32 {
            // `itertools.combinations` lists the larger numbers first
            let todo: Vec<u32> =
                (0..1u32 << rest).rev().filter(|s| s.count_ones() == size).collect();
            let batch = if run.progress > 0 { run.progress } else { todo.len() };
            for part in todo.chunks(batch) {
                let solved: Vec<Option<Result<Solved, BlockError>>> = part
                    .par_iter()
                    .map_init(
                        || Algebra::new(&self.wt.diagram, self.grad.red_labels()),
                        |alg, &s| {
                            let late = run.deadline.is_some_and(|d| Instant::now() > d);
                            (!late).then(|| self.solve(alg, &rows, j, s, run))
                        },
                    )
                    .collect();
                let mut late = false;
                for (&s, x) in part.iter().zip(solved) {
                    let Some(x) = x else {
                        late = true;
                        continue;
                    };
                    let x = x?;
                    let before = stat.vertices();
                    stat.add(&x.stat);
                    if let Some(text) = x.text {
                        eprintln!("{text}");
                    }
                    if run.progress > 0 && before / run.progress != stat.vertices() / run.progress {
                        eprintln!("  {}: {}", digits(&self.word), stage_text(stat));
                    }
                    rows[s as usize] = x.row;
                }
                if late {
                    return Err(BlockError::Deadline(Box::new(stat.clone())));
                }
            }
        }
        let mut sources = vec![Vec::new(); 1 << rest];
        for (s, row) in rows.iter().enumerate() {
            for (t, _) in row.iter() {
                sources[t as usize].push(s as u32);
            }
        }
        Ok(Level { rows, sources })
    }

    /// Minus `lead ; d + d ; F` from the vertex `a`, by the keys of the targets; `defect` in
    /// Python.  `rows` is the table of the level `j` so far.
    fn defect(&self, alg: &mut Algebra, rows: &[Row], j: usize, a: u32, lead: &Elt) -> Vec<Entry> {
        let own = 1u32 << (self.word.len() - 1 - j);
        let src = self.state(a);
        let mut rhs: BTreeMap<u32, Elt> = BTreeMap::new();
        let mut subtract = |c: u32, x: Elt| rhs.entry(self.key(c)).or_default().absorb(x, -1);
        let first = alg.first_factor(&src, lead.words(), 0);
        for (c, y, by) in self.outgoing_from(a & !own, j + 1) {
            subtract(c, alg.times(&first, y.iter(), by));
        }
        for (a2, x, by) in self.outgoing_from(a, j + 1) {
            let first = alg.first_factor(&src, x.iter(), by);
            for (t, y) in rows[(a2 & (own - 1)) as usize].iter() {
                subtract(t, alg.times(&first, y.iter(), j));
            }
        }
        rhs.into_iter().filter(|e| !e.1.is_empty()).collect()
    }

    /// The components of the level `j` from the vertex with the suffix `s`; `solve` and `extend`
    /// in Python.
    fn solve(
        &self,
        alg: &mut Algebra,
        rows: &[Row],
        j: usize,
        s: u32,
        run: &Run,
    ) -> Result<Solved, BlockError> {
        let describe = run.progress > 0;
        let own = 1u32 << (self.word.len() - 1 - j);
        let a = own | s;
        let src = self.state(a);
        let (low, ops) = self.edge(a, own);
        let sign = if s.count_ones() % 2 == 1 { -1 } else { 1 };
        let lead = alg.element(&src, [(ops.as_slice(), sign)]);
        let mut clock = Clock::new();
        let flat = self.defect(alg, rows, j, a, &lead);
        clock.lap(|t| &mut t.products);
        let mut result: BTreeMap<u32, Elt> = BTreeMap::from([(low, lead)]);
        let mut stat = BlockStat::default();
        let (mut text, mut way, mut unknowns) = (None, TRIVIAL, 0);
        // At each set of targets: swaps, all matchings, the basis elements without dots, those
        // with one dot; the full basis only if all four fail.  Or only the first two of them.
        let search: &[&[usize]] = match run.method {
            _ if flat.is_empty() => &[],
            Method::Lifting if run.swaps_only => &[&[0]],
            Method::Lifting => &[&[0, 1]],
            Method::Frontier => &[&[0, 1, 2, 3], &[4]],
            Method::LiftingOnly => &[],
        };
        'search: for stages in search {
            let mut cands: Vec<(u32, Elt)> = Vec::new();
            let mut system = System::new();
            let mut seen: FxHashSet<u32> = FxHashSet::default();
            let mut words: FxHashSet<(u32, Word)> = FxHashSet::default();
            // the vertices are recovered from their keys, which are involutive
            let mut frontier: FxHashSet<u32> = flat.iter().map(|e| self.key(e.0)).collect();
            for step in 1..=run.frontier_steps() {
                let new = frontier.difference(&seen);
                let mut targets: Vec<u32> = new.flat_map(|&c| self.incoming(c, j + 1)).collect();
                targets.sort_unstable_by_key(|&b| self.key(b));
                targets.dedup();
                seen.extend(&frontier);
                for &stage in *stages {
                    let before = system.len();
                    for &b in &targets {
                        let list = self.candidates(a, b, stage);
                        clock.lap(|t| &mut t.candidates);
                        for w in list {
                            if (b == low && w == ops) || !words.insert((b, w.clone())) {
                                continue;
                            }
                            let x = alg.element(&src, [(w.as_slice(), 1)]);
                            let first = alg.first_factor(&src, x.words(), 0);
                            system.push(
                                self.outgoing_from(b, j + 1).map(|(c, y, by)| {
                                    (self.key(c), alg.times(&first, y.iter(), by))
                                }),
                            );
                            cands.push((b, x));
                        }
                        clock.lap(|t| &mut t.products);
                    }
                    // without new unknowns there still is no solution
                    let sol = (system.len() > before).then(|| system.solve(&flat, false)).flatten();
                    clock.lap(|t| &mut t.solver);
                    if describe && stage >= 2 && system.len() > before {
                        eprintln!(
                            "  vertex {}, stage {stage}, step {step}: {} targets, {} unknowns, \
                             {} rows, {}; so far {}",
                            binary(s, self.word.len() - j - 1),
                            targets.len(),
                            system.len(),
                            system.rows(),
                            if sol.is_some() { "solved" } else { "no solution" },
                            clock.times
                        );
                    }
                    if let Some(sol) = sol {
                        for &(k, v) in &sol {
                            let (b, x) = &cands[k as usize];
                            result.entry(*b).or_default().add_scaled(x, v);
                        }
                        if describe && stage >= 2 {
                            text = Some(self.describe(j, s, stage, &cands, &sol));
                        }
                        (way, unknowns) = (stage, system.len());
                        stat.late_steps += (step > 1) as usize;
                        break 'search;
                    }
                }
                frontier = system.targets().into_iter().map(|c| self.key(c)).collect();
            }
        }
        if way == TRIVIAL && !flat.is_empty() && run.method != Method::Frontier {
            let residual = flat.into_iter().map(|(c, x)| (self.key(c), x)).collect();
            let mut lifted =
                self.lift(alg, (a, j), (low, &ops), residual, &mut result, run.normalize)?;
            if run.normalize {
                self.normalize(alg, (a, j), (low, &ops, sign), &mut result, &mut lifted)?;
            }
            lifted.count(&result);
            let before = clock.times;
            clock.times.add(&lifted.times);
            if describe {
                eprintln!(
                    "  level {j}, vertex {}: {}; swaps and matchings {:.2} s",
                    binary(s, self.word.len() - j - 1),
                    lift_text(&lifted),
                    before.total()
                );
            }
            (way, unknowns) = (LIFTED, lifted.largest.0);
            stat.lifted.insert(s.count_ones(), lifted);
        } else if way == TRIVIAL && !flat.is_empty() {
            return Err(BlockError::NoSolution(format!(
                "level {j} of {}, vertex {}: no component found",
                digits(&self.word),
                binary(s, self.word.len() - j - 1)
            )));
        }
        stat.stages[way] =
            StageStat { vertices: 1, times: clock.times, columns: unknowns, largest: unknowns };
        // a table with such a word would be wrong for the states without the idle strands
        let first = self.first_active(j);
        if result.values().any(|x| x.iter().any(|(w, _)| w.iter().any(|o| o.position() < first))) {
            return Err(BlockError::NoSolution(format!(
                "level {j} of {}, vertex {}: a component moves an idle strand",
                digits(&self.word),
                binary(s, self.word.len() - j - 1)
            )));
        }
        let back = |(t, x): (u32, Elt)| {
            let moved = |(w, c): &(Word, i64)| (w.iter().map(|o| o.moved_back(j)).collect(), *c);
            (t, Elt::from_terms(x.iter().map(moved).collect()))
        };
        Ok(Solved { row: Row::new(result.into_iter().map(back).collect()), stat, text })
    }

    /// The first position of a state of the level `j` that does not hold an idle strand or the
    /// red strand before the idle strands.  The `j` idle strands are at the far left of a left
    /// block, and after the first red strand of a right block.
    fn first_active(&self, j: usize) -> usize {
        match self.side {
            Side::Left => j,
            Side::Right => j + 1,
        }
    }

    /// The basis words of the step `stage` of a leaf (`LEAF_STAGES`) at the level `j`.  Words that
    /// move or dot one of the `j` idle strands are left out: the table of the level is used for
    /// states without these strands, and the other words are the basis for the state without
    /// them, whose cubes are resolutions too.
    fn leaf_words(&self, space: &HomSpace, deg: &Deg, stage: usize, j: usize) -> Vec<Word> {
        let last = stage + 1 == LEAF_STAGES;
        let mut words = if last {
            space.basis(self.grad, deg)
        } else {
            space.basis_with_dots(self.grad, deg, stage)
        };
        let first = self.first_active(j);
        words.retain(|w| {
            w.iter().all(|o| o.position() >= first)
                && (!last || w.iter().filter(|o| o.is_dot()).count() >= stage)
        });
        words
    }

    /// The triangular lifting: adds to `result` the components from the vertex `a` of the level
    /// `j` with `x ; d = residual`, one leaf after the other.
    ///
    /// A component of a level `i` changes the digit `i` of a vertex from 1 to 0, and the digits
    /// after it.  So the lower cube is an iterated cone over its prefixes, and a right side can
    /// be lifted through this tower of cones.  The leaves are the targets `c` with a residual,
    /// from the largest rank to the smallest.  The unknowns of a leaf are the components to the
    /// vertices `c + e_i` for the digits `i` after the last 1 of `c`.  Their only component to
    /// `c` is an uncorrected one, a diagram, and their other components go to later leaves.
    /// Every `c + e_i` belongs to one leaf only.  With `use_lead` every leaf has a solution,
    /// since the partial cubes are resolutions.
    ///
    /// With `use_lead` the word `lead` is an unknown too, so the component to `low` can change
    /// and `BlockCube::normalize` has to follow; without it the coefficient of `lead` is fixed,
    /// and a leaf can have no solution.
    fn lift(
        &self,
        alg: &mut Algebra,
        (a, j): (u32, usize),
        (low, lead): (u32, &Word),
        mut residual: BTreeMap<u32, Elt>,
        result: &mut BTreeMap<u32, Elt>,
        use_lead: bool,
    ) -> Result<LiftStat, BlockError> {
        let m = self.word.len();
        let src = self.state(a);
        let mut clock = Clock::new();
        let mut stat = LiftStat { vertices: 1, ..LiftStat::default() };
        let failure = |c: u32, text: &str| {
            BlockError::NoSolution(format!(
                "level {j} of {}, vertex {}, lifting at the target {}: {text}",
                digits(&self.word),
                binary(a, m),
                binary(c, m)
            ))
        };
        while let Some((c, rhs)) = residual.pop_last() {
            if rhs.is_empty() {
                continue;
            }
            stat.leaves += 1;
            // the free digits after the last 1 of `c`, all digits after `j` if there is none
            let count = if c == 0 { m - 1 - j } else { c.trailing_zeros() as usize };
            let targets: Vec<u32> = (0..count).rev().map(|i| c | 1 << i).collect();
            let spaces: Vec<Option<(HomSpace, Deg)>> = targets
                .iter()
                .map(|&b| {
                    let space = HomSpace::new(self.grad, &src, &self.state(b))?;
                    Some((space, self.shift(b) - self.shift(a)))
                })
                .collect();
            let mut cands: Vec<(u32, Word)> = Vec::new();
            let mut system = System::new();
            let rhs = [(0, rhs)];
            let mut found = None;
            for stage in 0..LEAF_STAGES {
                let before = system.len();
                for (&b, space) in targets.iter().zip(&spaces) {
                    let Some((space, deg)) = space else { continue };
                    let mut words = self.leaf_words(space, deg, stage, j);
                    words.retain(|w| use_lead || b != low || w != lead);
                    clock.lap(|t| &mut t.candidates);
                    if !words.is_empty() {
                        let mut edges = self.outgoing_from(b, j + 1).filter(|e| e.0 == c);
                        let (_, edge, by) = edges.next().expect("an uncorrected component");
                        for w in words {
                            let first = alg.first_factor(&src, [(w.as_slice(), 1)], 0);
                            system.push([(0, alg.times(&first, edge.iter(), by))]);
                            cands.push((b, w));
                        }
                    }
                    clock.lap(|t| &mut t.products);
                }
                let sol = (system.len() > before).then(|| system.solve(&rhs, false)).flatten();
                clock.lap(|t| &mut t.solver);
                if let Some(sol) = sol {
                    stat.leaf_stages[stage] += 1;
                    found = Some(sol);
                    break;
                }
            }
            stat.largest = stat.largest.max((system.len(), system.rows()));
            let Some(sol) = found else {
                if targets.contains(&low) {
                    let mut edges = self.outgoing_from(low, j + 1).filter(|e| e.0 == c);
                    let (_, edge, by) = edges.next().expect("an uncorrected component");
                    let first = alg.first_factor(&src, [(lead.as_slice(), 1)], 0);
                    system.push([(0, alg.times(&first, edge.iter(), by))]);
                    if system.solve(&rhs, false).is_some() {
                        return Err(failure(c, "only solvable with the leading word"));
                    }
                }
                return Err(failure(c, "no solution"));
            };
            let mut lifts: BTreeMap<u32, Elt> = BTreeMap::new();
            for (k, v) in sol {
                let (b, w) = &cands[k as usize];
                lifts.entry(*b).or_default().add_term(w, v);
            }
            for (b, x) in lifts {
                let first = alg.first_factor(&src, x.words(), 0);
                for (c2, y, by) in self.outgoing_from(b, j + 1).filter(|e| e.0 != c) {
                    if c2 > c {
                        return Err(failure(c, "a component to an earlier leaf"));
                    }
                    let xy = alg.times(&first, y.iter(), by);
                    residual.entry(c2).or_default().absorb(xy, -1);
                }
                result.entry(b).or_default().absorb(x, 1);
            }
            clock.lap(|t| &mut t.products);
        }
        stat.times = clock.times;
        stat.slowest = clock.times.total();
        Ok(stat)
    }

    /// Changes the components `result` from the vertex `a` of the level `j` by a boundary `z ; d`
    /// so that the component to `low` is `sign * lead`.  This is possible: some differential of
    /// the cube has this leading component, and the difference of two lifts of positive degree
    /// is a cycle, hence a boundary.
    fn normalize(
        &self,
        alg: &mut Algebra,
        (a, j): (u32, usize),
        (low, lead, sign): (u32, &Word, i64),
        result: &mut BTreeMap<u32, Elt>,
        stat: &mut LiftStat,
    ) -> Result<(), BlockError> {
        let mut clock = Clock::new();
        let mut rhs = Elt::from_terms(vec![(lead.clone(), sign)]);
        rhs.add_scaled(&result[&low], -1);
        if rhs.is_empty() {
            return Ok(());
        }
        stat.normalized += 1;
        let (src, rhs) = (self.state(a), [(0, rhs)]);
        let mut targets: Vec<u32> = self.incoming(low, j + 1).collect();
        targets.sort_unstable();
        let mut cands: Vec<(u32, Word)> = Vec::new();
        let mut system = System::new();
        for stage in 0..LEAF_STAGES {
            for &b in &targets {
                let Some(space) = HomSpace::new(self.grad, &src, &self.state(b)) else { continue };
                let deg = self.shift(b) - self.shift(a);
                let words = self.leaf_words(&space, &deg, stage, j);
                clock.lap(|t| &mut t.candidates);
                let mut edges = self.outgoing_from(b, j + 1).filter(|e| e.0 == low);
                let (_, edge, by) = edges.next().expect("a component to the leading target");
                for w in words {
                    let first = alg.first_factor(&src, [(w.as_slice(), 1)], 0);
                    system.push([(0, alg.times(&first, edge.iter(), by))]);
                    cands.push((b, w));
                }
                clock.lap(|t| &mut t.products);
            }
            let sol = system.solve(&rhs, false);
            clock.lap(|t| &mut t.solver);
            let Some(sol) = sol else { continue };
            for (k, v) in sol {
                let (b, w) = &cands[k as usize];
                let first = alg.first_factor(&src, [(w.as_slice(), v)], 0);
                for (c, y, by) in self.outgoing_from(*b, j + 1) {
                    result.entry(c).or_default().absorb(alg.times(&first, y.iter(), by), 1);
                }
            }
            clock.lap(|t| &mut t.products);
            stat.times.add(&clock.times);
            stat.slowest = stat.times.total();
            return Ok(());
        }
        Err(BlockError::NoSolution(format!(
            "level {j} of {}, vertex {}: the leading component cannot be normalized",
            digits(&self.word),
            binary(a, self.word.len())
        )))
    }

    /// The components that a late stage found for a vertex, as text; `describe` in Python.
    fn describe(
        &self,
        j: usize,
        s: u32,
        stage: usize,
        cands: &[(u32, Elt)],
        sol: &[(u32, i64)],
    ) -> String {
        let rest = self.word.len() - j - 1;
        let name = if stage == 4 { "last stage".into() } else { format!("stage {stage}") };
        let mut lines = vec![format!(
            "{name}: word {}, level {j}, vertex {}:",
            digits(&self.word),
            binary(s, rest)
        )];
        let mut found: Vec<(u32, i64, &Elt)> =
            sol.iter().map(|&(k, v)| (cands[k as usize].0, v, &cands[k as usize].1)).collect();
        found.sort_by_key(|f| f.0);
        for (t, v, x) in found {
            let terms: Vec<String> =
                x.iter().map(|(w, c)| format!("{c} {}", word_text(w))).collect();
            lines.push(format!("   to {}: {v} * ({})", binary(t, rest), terms.join(" + ")));
        }
        lines.join("\n")
    }

    // -- checks ----------------------------------------------------------------------------------

    /// The numbers of components: all, and those that are not edges; `count` in Python.
    pub fn count(&self) -> (usize, usize) {
        let mut out = (0, 0);
        for (j, level) in self.levels.iter().enumerate() {
            for row in &level.rows {
                out.0 += row.count() << j;
                out.1 += (row.count() - 1) << j;
            }
        }
        out
    }

    /// The number of terms of all components.
    pub fn terms(&self) -> usize {
        let terms = |row: &Row| row.iter().map(|(_, x)| x.iter().count()).sum::<usize>();
        let level = |(j, l): (usize, &Arc<Level>)| l.rows.iter().map(terms).sum::<usize>() << j;
        self.levels.iter().enumerate().map(level).sum()
    }

    /// The number of vertices of the tables whose component to the vertex with the first strand
    /// unbound is not a single diagram with the coefficient `1` or `-1`.  Then
    /// [`crate::cube::ReflectedBlock`] refuses the cube.
    pub fn leading_defects(&self) -> usize {
        let level = |l: &Arc<Level>| {
            let diagram = |(s, row): (usize, &Row)| {
                let mut terms = row.get(s as u32).expect("a leading component").iter();
                matches!((terms.next(), terms.next()), (Some((_, 1 | -1)), None))
            };
            l.rows.iter().enumerate().filter(|r| !diagram(*r)).count()
        };
        self.levels.iter().map(level).sum()
    }

    /// The number of nonzero entries of `d ; d` over all vertices; `square_row` in Python.
    pub fn square_defects(&self) -> usize {
        let row = |alg: &mut Algebra, r: u32| {
            let src = self.state(r);
            let mut acc: BTreeMap<u32, Elt> = BTreeMap::new();
            for (b, x, by) in self.outgoing(r) {
                let first = alg.first_factor(&src, x.iter(), by);
                for (c, y, by) in self.outgoing(b) {
                    acc.entry(c).or_default().absorb(alg.times(&first, y.iter(), by), 1);
                }
            }
            acc.values().filter(|x| !x.is_empty()).count()
        };
        let new = || Algebra::new(&self.wt.diagram, self.grad.red_labels());
        (0..self.vertices()).into_par_iter().map_init(new, row).sum()
    }
}

/// An entry of a right side: the key of the target and an element.
type Entry = (u32, Elt);

/// Measures the time between the steps of a computation.
struct Clock {
    times: Times,
    last: Instant,
}

impl Clock {
    fn new() -> Clock {
        Clock { times: Times::default(), last: Instant::now() }
    }

    /// Adds the time since the last call to a part.
    fn lap(&mut self, part: impl FnOnce(&mut Times) -> &mut f64) {
        let now = Instant::now();
        *part(&mut self.times) += (now - self.last).as_secs_f64();
        self.last = now;
    }
}

/// The statistics of one vertex solved by the triangular lifting, as text.
fn lift_text(stat: &LiftStat) -> String {
    let [a, b, c, d] = stat.leaf_stages;
    format!(
        "{} leaves (dots 0: {a}, 1: {b}, 2: {c}, all: {d}), largest {} x {}, {}; {} targets, \
         {} terms, coefficients up to {}, {} dots",
        stat.leaves,
        stat.largest.0,
        stat.largest.1,
        stat.times,
        stat.targets,
        stat.terms,
        stat.coefficient,
        stat.dots
    )
}

/// The numbers of vertices solved by each stage, as text.
pub fn stage_text(stat: &BlockStat) -> String {
    let n = |i: usize| stat.stages[i].vertices;
    let mut out = format!(
        "{} vertices solved: {} without a system, {} by swaps, {} by all matchings",
        stat.vertices(),
        n(TRIVIAL),
        n(0),
        n(1)
    );
    if n(LIFTED) > 0 {
        out += &format!(", {} by triangular lifting", n(LIFTED));
    }
    if n(2) + n(3) + n(4) > 0 {
        out +=
            &format!(", {} without dots, {} with one dot, {} by the last stage", n(2), n(3), n(4));
    }
    out
}

impl Tables {
    /// No tables.
    pub fn new() -> Tables {
        Tables::default()
    }

    /// The number of tables.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there are no tables.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Writes the tables as JSON, equal as a value to `dump_tables` in Python: for the side and
    /// the word, for each suffix, the list of the targets with their elements.
    pub fn dump(&self, out: &mut impl Write) -> std::io::Result<()> {
        let name = |(side, word): &(Side, Vec<u8>)| {
            format!("{} {}", if *side == Side::Left { 'L' } else { 'R' }, digits(word))
        };
        let sorted: BTreeMap<String, (usize, &Level)> =
            self.0.iter().map(|(k, level)| (name(k), (k.1.len() - 1, level.as_ref()))).collect();
        let separator = |i: usize| if i == 0 { "" } else { "," };
        write!(out, "{{")?;
        for (i, (name, (m, level))) in sorted.iter().enumerate() {
            write!(out, "{}\n\"{name}\":{{", separator(i))?;
            for (s, row) in level.rows.iter().enumerate() {
                write!(out, "{}\n\"{}\":[", separator(s), binary(s as u32, *m))?;
                for (k, (t, x)) in row.iter().enumerate() {
                    write!(out, "{}[\"{}\",[", separator(k), binary(t, *m))?;
                    for (l, (w, c)) in x.iter().enumerate() {
                        write!(out, "{}[\"{}\",{c}]", separator(l), word_text(w))?;
                    }
                    write!(out, "]]")?;
                }
                write!(out, "]")?;
            }
            write!(out, "}}")?;
        }
        writeln!(out, "\n}}")
    }
}
