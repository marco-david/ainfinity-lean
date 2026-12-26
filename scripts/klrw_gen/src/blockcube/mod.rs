//! The cube of one block, generated one vertex at a time; port of `scripts/klrw_block_cube.py`.
//!
//! A vertex is a set of bound strands.  It is stored as its *rank* in the iterated cone
//! (`cone_rank` in Python): the strands in the order of the cone are the digits of a binary
//! number, the most significant first.  So the level `j` concerns the vertices in which the
//! strand `j` of the cone is bound, their *suffix* (the strands after it) is the number modulo
//! `2^(m-j-1)`, and the earlier strands are idle.
//!
//! Python orders the vertices by the tuples `ind`.  For a right block that is the order of the
//! ranks, for a left block the order of the ranks read backwards: `BlockCube::key`.
//!
//! Python finds the components of a vertex by linear systems over a growing set of targets (the
//! *frontier method*).  From 14 strands on these systems become too large.  By default the
//! vertices that the first stage of Python (swaps, at the first set of targets) does not solve
//! are treated by the *triangular lifting* instead (`BlockCube::lift`), which uses that the cube
//! is an iterated cone; see [`Run`] and [`Method`].  For all blocks of `E6` up to 13 strands, and
//! all blocks of the small cases, the first stage solves every vertex, so the tables are those
//! of Python.

mod frontier;
mod lifting;
mod options;
mod stats;

pub use crate::basis::LEAF_STAGES;
pub use options::{Method, Run};
pub use stats::{stage_text, BlockStat, LiftStat, StageStat, Times, LIFTED, TRIVIAL};

use crate::algebra::Algebra;
use crate::basis::reduced_word;
use crate::dynkin::MinusculeWeight;
use crate::grading::{Deg, Multigrading};
use crate::types::{Elt, Op, Row, RowElt, State, Strand, Word};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::collections::BTreeMap;
use std::io::Write;
use std::sync::Arc;
use std::time::Instant;

use stats::Clock;

/// The largest number of strands of a block.
pub const MAX_BLOCK: usize = 25;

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
struct Level {
    /// The components, by the suffix of the source; the targets are suffixes.
    rows: Vec<Row>,
    /// The sources of the components into a suffix.
    sources: Vec<Vec<u32>>,
}

/// The tables of all levels computed so far, by the side and the word of the strands that are
/// not idle; `BlockCube.tables` in Python.  A table is computed with the idle strands of the
/// first block that needs it, so the tables can depend on the order of the blocks.  Use one value
/// for one case and one [`Run`]: neither is part of the key.
#[derive(Default)]
pub struct Tables(FxHashMap<(Side, Vec<u8>), Arc<Level>>);

/// Why a block cube was not computed.
#[derive(Clone, Debug)]
pub enum BlockError {
    /// A vertex has no component of the expected form (`NoSolution` in Python), or a step of the
    /// triangular lifting fails, which contradicts the theory.
    NoSolution(String),
    /// A block has this number of strands, more than [`MAX_BLOCK`].
    TooLong(usize),
    /// The deadline of the [`Run`] has passed.
    Deadline(Box<BlockStat>),
}

impl std::fmt::Display for BlockError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BlockError::NoSolution(text) => f.write_str(text),
            BlockError::TooLong(m) => {
                write!(f, "a block of {m} strands; at most {MAX_BLOCK} are supported")
            }
            BlockError::Deadline(stat) => {
                write!(f, "stopped by the time limit after {} vertices", stat.vertices())
            }
        }
    }
}

/// Checks that the cube of a word can be computed: an error if it is longer than [`MAX_BLOCK`].
pub fn check_length(word: &[u8]) -> Result<(), BlockError> {
    match word.len() {
        0..=MAX_BLOCK => Ok(()),
        m => Err(BlockError::TooLong(m)),
    }
}

/// An entry of a right side: the key of the target and an element.
type Entry = (u32, Elt);

/// The vertex that is solved, and its uncorrected component.
struct Vertex {
    /// The level: the strand `j` of the cone is bound, the earlier ones are idle.
    j: usize,
    /// The suffix of the vertex.
    s: u32,
    /// The rank of the vertex.
    a: u32,
    /// The state of the vertex.
    src: State,
    /// The target of the uncorrected component, its word and its sign.
    low: u32,
    ops: Word,
    sign: i64,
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
fn digits(word: &[u8]) -> String {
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
    /// for the red labels `[wt.k, wt.dual]`.  An error if the word has more than [`MAX_BLOCK`]
    /// strands.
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
        check_length(word)?;
        let m = word.len();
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

    /// The number of vertices.
    pub fn vertices(&self) -> u32 {
        1 << self.word.len()
    }

    // -- vertices ------------------------------------------------------------------------------

    fn bound(&self, r: u32, x: usize) -> bool {
        r & digit(self.side, self.word.len(), x) != 0
    }

    /// The rank of a vertex among the tuples `ind` of Python in their order.
    fn key(&self, r: u32) -> u32 {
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

    /// Minus `lead ; d + d ; F` from the vertex `v`, by the keys of the targets; `defect` in
    /// Python.  `lead` is the uncorrected component, and `rows` the table of the level so far.
    fn defect(&self, alg: &mut Algebra, rows: &[Row], v: &Vertex, lead: &Elt) -> Vec<Entry> {
        let (j, a, src) = (v.j, v.a, &v.src);
        let own = 1u32 << (self.word.len() - 1 - j);
        let mut rhs: BTreeMap<u32, Elt> = BTreeMap::new();
        let mut subtract = |c: u32, x: Elt| rhs.entry(self.key(c)).or_default().absorb(x, -1);
        let first = alg.first_factor(src, lead.words(), 0);
        for (c, y, by) in self.outgoing_from(a & !own, j + 1) {
            subtract(c, alg.times(&first, y.iter(), by));
        }
        for (a2, x, by) in self.outgoing_from(a, j + 1) {
            let first = alg.first_factor(src, x.iter(), by);
            for (t, y) in rows[(a2 & (own - 1)) as usize].iter() {
                subtract(t, alg.times(&first, y.iter(), j));
            }
        }
        rhs.into_iter().filter(|e| !e.1.is_empty()).collect()
    }

    /// The vertex of the level `j` with the suffix `s`.
    fn vertex(&self, j: usize, s: u32) -> Vertex {
        let own = 1u32 << (self.word.len() - 1 - j);
        let a = own | s;
        let (low, ops) = self.edge(a, own);
        let sign = if s.count_ones() % 2 == 1 { -1 } else { 1 };
        Vertex { j, s, a, src: self.state(a), low, ops, sign }
    }

    /// The components of the level `j` from the vertex with the suffix `s`; `solve` in Python.
    fn solve(
        &self,
        alg: &mut Algebra,
        rows: &[Row],
        j: usize,
        s: u32,
        run: &Run,
    ) -> Result<Solved, BlockError> {
        let v = self.vertex(j, s);
        let lead = alg.element(&v.src, [(v.ops.as_slice(), v.sign)]);
        let mut clock = Clock::new();
        let flat = self.defect(alg, rows, &v, &lead);
        clock.lap(|t| &mut t.products);
        let mut result: BTreeMap<u32, Elt> = BTreeMap::from([(v.low, lead)]);
        let (mut stat, mut text) = (BlockStat::default(), None);
        let (way, unknowns) = if flat.is_empty() {
            (TRIVIAL, 0)
        } else if let Some(found) = self.search(alg, &v, &flat, run, &mut clock) {
            for (b, x) in found.components {
                result.entry(b).or_default().absorb(x, 1);
            }
            stat.late_steps += (found.step > 1) as usize;
            text = found.text;
            (found.stage, found.unknowns)
        } else if run.method != Method::Frontier {
            let lifted = self.lift_vertex(alg, &v, flat, &mut result, run, &mut clock)?;
            let unknowns = lifted.largest.0;
            stat.lifted.insert(s.count_ones(), lifted);
            (LIFTED, unknowns)
        } else {
            let place = binary(s, self.word.len() - j - 1);
            return Err(self.failure(j, &place, "no component found"));
        };
        stat.stages[way] =
            StageStat { vertices: 1, times: clock.times, columns: unknowns, largest: unknowns };
        Ok(Solved { row: self.row(&v, result)?, stat, text })
    }

    /// The table row of the vertex `v`: the components without the idle strands; an error if one
    /// moves an idle strand, since the table would be wrong for the states without them.
    fn row(&self, v: &Vertex, result: BTreeMap<u32, Elt>) -> Result<Row, BlockError> {
        let first = self.first_active(v.j);
        if result.values().flatten().any(|(w, _)| w.iter().any(|o| o.position() < first)) {
            let place = binary(v.s, self.word.len() - v.j - 1);
            return Err(self.failure(v.j, &place, "a component moves an idle strand"));
        }
        let back = |(t, x): (u32, Elt)| {
            let moved = |(w, c): &(Word, i64)| (w.iter().map(|o| o.moved_back(v.j)).collect(), *c);
            (t, Elt::from_terms(x.iter().map(moved).collect()))
        };
        Ok(Row::new(result.into_iter().map(back).collect()))
    }

    /// The error `text` at a vertex of the level `j`.
    fn failure(&self, j: usize, vertex: &str, text: &str) -> BlockError {
        let word = digits(&self.word);
        BlockError::NoSolution(format!("level {j} of {word}, vertex {vertex}: {text}"))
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
