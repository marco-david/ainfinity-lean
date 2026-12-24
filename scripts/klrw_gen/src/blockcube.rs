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

/// The number of stages in which the components of a vertex are searched.
pub const STAGES: usize = 5;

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

/// How to run the computation of the tables.
#[derive(Clone, Copy, Debug, Default)]
pub struct Run {
    /// Report on stderr after this many vertices of a block (0: never).
    pub progress: usize,
    /// Give up when a vertex would start after this time.
    pub deadline: Option<Instant>,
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

/// The statistics of a block: by the stage that solved a vertex, and last the vertices that only
/// have the uncorrected component.
#[derive(Clone, Copy, Debug, Default)]
pub struct BlockStat {
    /// The entry `i < STAGES` is for the stage `i`, the last one for the vertices without a
    /// linear system.
    pub stages: [StageStat; STAGES + 1],
}

impl BlockStat {
    /// The number of vertices solved.
    pub fn vertices(&self) -> usize {
        self.stages.iter().map(|s| s.vertices).sum()
    }

    /// Adds the statistics of other vertices.
    pub fn add(&mut self, other: &BlockStat) {
        self.stages.iter_mut().zip(&other.stages).for_each(|(a, b)| a.add(b));
    }
}

/// Why a block cube was not computed.
#[derive(Clone, Debug)]
pub enum BlockError {
    /// A vertex has no component of the expected form; `NoSolution` in Python.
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
                            (!late).then(|| self.solve(alg, &rows, j, s, run.progress > 0))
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
                    return Err(BlockError::Deadline(Box::new(*stat)));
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
        describe: bool,
    ) -> Result<Solved, BlockError> {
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
        let (mut text, mut way, mut unknowns) = (None, STAGES, 0);
        // At each set of targets: swaps, all matchings, the basis elements without dots, those
        // with one dot; the full basis only if all four fail.
        let search: &[&[usize]] = if flat.is_empty() { &[] } else { &[&[0, 1, 2, 3], &[4]] };
        'search: for stages in search {
            let mut cands: Vec<(u32, Elt)> = Vec::new();
            let mut system = System::new();
            let mut seen: FxHashSet<u32> = FxHashSet::default();
            let mut words: FxHashSet<(u32, Word)> = FxHashSet::default();
            // the vertices are recovered from their keys, which are involutive
            let mut frontier: FxHashSet<u32> = flat.iter().map(|e| self.key(e.0)).collect();
            for step in 1..=4 {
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
                        break 'search;
                    }
                }
                frontier = system.targets().into_iter().map(|c| self.key(c)).collect();
            }
        }
        if way == STAGES && !flat.is_empty() {
            return Err(BlockError::NoSolution(format!(
                "level {j} of {}, vertex {}: no component found",
                digits(&self.word),
                binary(s, self.word.len() - j - 1)
            )));
        }
        stat.stages[way] =
            StageStat { vertices: 1, times: clock.times, columns: unknowns, largest: unknowns };
        let back = |(t, x): (u32, Elt)| {
            let moved = |(w, c): &(Word, i64)| (w.iter().map(|o| o.moved_back(j)).collect(), *c);
            (t, Elt::from_terms(x.iter().map(moved).collect()))
        };
        Ok(Solved { row: Row::new(result.into_iter().map(back).collect()), stat, text })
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

/// The numbers of vertices solved by each stage, as text.
pub fn stage_text(stat: &BlockStat) -> String {
    let n = |i: usize| stat.stages[i].vertices;
    format!(
        "{} vertices solved: {} without a system, {} by swaps, {} by all matchings, {} without \
         dots, {} with one dot, {} by the last stage",
        stat.vertices(),
        n(STAGES),
        n(0),
        n(1),
        n(2),
        n(3),
        n(4)
    )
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
