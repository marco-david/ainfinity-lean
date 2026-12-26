//! What is counted and measured while the tables are computed.

use crate::basis::LEAF_STAGES;
use crate::types::Elt;
use std::collections::BTreeMap;
use std::time::Instant;

/// The number of stages of the frontier method, in which Python searches the components of a
/// vertex: swaps, all matchings, the basis elements without dots, those with one dot, all.
pub(super) const STAGES: usize = 5;

/// The index of the triangular lifting in [`BlockStat::stages`].
pub const LIFTED: usize = STAGES;

/// The index of the vertices without a linear system in [`BlockStat::stages`].
pub const TRIVIAL: usize = STAGES + 1;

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
    pub(super) fn count(&mut self, components: &BTreeMap<u32, Elt>) {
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
    /// The entry `i < 5` is for the stage `i` of the frontier method, then follow the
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

/// Measures the time between the steps of a computation.
pub(super) struct Clock {
    /// The times measured so far.
    pub(super) times: Times,
    last: Instant,
}

impl Clock {
    /// Starts the clock.
    pub(super) fn new() -> Clock {
        Clock { times: Times::default(), last: Instant::now() }
    }

    /// Adds the time since the last call to a part.
    pub(super) fn lap(&mut self, part: impl FnOnce(&mut Times) -> &mut f64) {
        let now = Instant::now();
        *part(&mut self.times) += (now - self.last).as_secs_f64();
        self.last = now;
    }
}

/// The statistics of one vertex solved by the triangular lifting, as text.
pub(super) fn lift_text(stat: &LiftStat) -> String {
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
