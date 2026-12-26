//! The triangular lifting: the components of a vertex one target at a time, with one small linear
//! system for each target.

use super::stats::{lift_text, Clock, LiftStat};
use super::{binary, BlockCube, BlockError, Entry, Run, Side, Vertex};
use crate::algebra::Algebra;
use crate::basis::{HomSpace, LEAF_STAGES};
use crate::grading::Deg;
use crate::solver::Sparse;
use crate::system::System;
use crate::types::{Elt, Word};
use std::collections::BTreeMap;

/// The system of one leaf: a combination of words to the `targets` whose components to the vertex
/// `c` sum to a right side.
struct Leaf<'a> {
    c: u32,
    /// The targets of the unknowns, in the order in which their words are taken: the solution can
    /// depend on it.
    targets: &'a [u32],
    /// A word that is not an unknown, with its target.
    skip: Option<(u32, &'a Word)>,
    rhs: [Entry; 1],
    /// The unknowns: the target and the word.
    cands: Vec<(u32, Word)>,
    system: System,
}

impl<'a> Leaf<'a> {
    fn new(c: u32, targets: &'a [u32], skip: Option<(u32, &'a Word)>, rhs: Elt) -> Leaf<'a> {
        Leaf { c, targets, skip, rhs: [(0, rhs)], cands: Vec::new(), system: System::new() }
    }

    /// The target, the word and the coefficient of each term of a solution.
    fn terms(&self, sol: Sparse) -> impl Iterator<Item = (u32, &Word, i64)> {
        sol.into_iter().map(|(k, v)| {
            let (b, w) = &self.cands[k as usize];
            (*b, w, v)
        })
    }
}

impl BlockCube<'_> {
    /// Lifts the vertex `v` with the defect `flat`: adds the components to `result`, with the
    /// leading component normalized if the run asks for it, and the time to `clock`.
    pub(super) fn lift_vertex(
        &self,
        alg: &mut Algebra,
        v: &Vertex,
        flat: Vec<Entry>,
        result: &mut BTreeMap<u32, Elt>,
        run: &Run,
        clock: &mut Clock,
    ) -> Result<LiftStat, BlockError> {
        let residual = flat.into_iter().map(|(c, x)| (self.key(c), x)).collect();
        let mut stat = self.lift(alg, v, residual, result, run.normalize)?;
        if run.normalize {
            self.normalize(alg, v, result, &mut stat)?;
        }
        stat.count(result);
        if run.progress > 0 {
            eprintln!(
                "  level {}, vertex {}: {}; swaps and matchings {:.2} s",
                v.j,
                binary(v.s, self.word.len() - v.j - 1),
                lift_text(&stat),
                clock.times.total()
            );
        }
        clock.times.add(&stat.times);
        Ok(stat)
    }

    /// The first position of a state of the level `j` that does not hold an idle strand or the
    /// red strand before the idle strands.  The `j` idle strands are at the far left of a left
    /// block, and after the first red strand of a right block.
    pub(super) fn first_active(&self, j: usize) -> usize {
        match self.side {
            Side::Left => j,
            Side::Right => j + 1,
        }
    }

    /// The basis words of the step `step` of a leaf ([`HomSpace::basis_step`]) at the level `j`.
    /// Words that move or dot one of the `j` idle strands are left out: the table of the level is
    /// used for states without these strands, and the other words are the basis for the state
    /// without them, whose cubes are resolutions too.
    fn leaf_words(&self, space: &HomSpace, deg: &Deg, step: usize, j: usize) -> Vec<Word> {
        let first = self.first_active(j);
        let mut words = space.basis_step(self.grad, deg, step);
        words.retain(|w| w.iter().all(|o| o.position() >= first));
        words
    }

    /// Adds the unknowns `words` from the vertex `v` to `b` to a leaf: the column of a word is its
    /// product with the component from `b` to `leaf.c`.
    fn push_words(&self, alg: &mut Algebra, v: &Vertex, leaf: &mut Leaf, b: u32, words: Vec<Word>) {
        if words.is_empty() {
            return;
        }
        let mut edges = self.outgoing_from(b, v.j + 1).filter(|e| e.0 == leaf.c);
        let (_, edge, by) = edges.next().expect("a component to the target of the leaf");
        for word in words {
            let first = alg.first_factor(&v.src, [(word.as_slice(), 1)], 0);
            leaf.system.push([(0, alg.times(&first, edge.iter(), by))]);
            leaf.cands.push((b, word));
        }
    }

    /// Solves a leaf with the basis words from the vertex `v`, taken in [`LEAF_STAGES`] steps;
    /// returns the step and the solution.
    fn solve_leaf(
        &self,
        alg: &mut Algebra,
        v: &Vertex,
        leaf: &mut Leaf,
        clock: &mut Clock,
    ) -> Option<(usize, Sparse)> {
        let space = |&b: &u32| {
            let space = HomSpace::new(self.grad, &v.src, &self.state(b))?;
            Some((b, space, self.shift(b) - self.shift(v.a)))
        };
        let spaces: Vec<(u32, HomSpace, Deg)> = leaf.targets.iter().filter_map(space).collect();
        for step in 0..LEAF_STAGES {
            let before = leaf.system.len();
            for (b, space, deg) in &spaces {
                let mut words = self.leaf_words(space, deg, step, v.j);
                words.retain(|w| leaf.skip != Some((*b, w)));
                clock.lap(|t| &mut t.candidates);
                self.push_words(alg, v, leaf, *b, words);
                clock.lap(|t| &mut t.products);
            }
            if leaf.system.len() == before {
                // without new unknowns there still is no solution
                continue;
            }
            let sol = leaf.system.solve(&leaf.rhs, false);
            clock.lap(|t| &mut t.solver);
            if let Some(sol) = sol {
                return Some((step, sol));
            }
        }
        None
    }

    /// The triangular lifting: adds to `result` the components from the vertex `v` with
    /// `x ; d = residual`, one leaf after the other.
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
    /// With `use_lead` the word of the uncorrected component is an unknown too, so the component
    /// to `v.low` can change and `BlockCube::normalize` has to follow; without it the coefficient
    /// of this word is fixed, and a leaf can have no solution.
    fn lift(
        &self,
        alg: &mut Algebra,
        v: &Vertex,
        mut residual: BTreeMap<u32, Elt>,
        result: &mut BTreeMap<u32, Elt>,
        use_lead: bool,
    ) -> Result<LiftStat, BlockError> {
        let m = self.word.len();
        let mut clock = Clock::new();
        let mut stat = LiftStat { vertices: 1, ..LiftStat::default() };
        let failure = |c: u32, text: &str| {
            let place = format!("{}, lifting at the target {}", binary(v.a, m), binary(c, m));
            self.failure(v.j, &place, text)
        };
        while let Some((c, rhs)) = residual.pop_last() {
            if rhs.is_empty() {
                continue;
            }
            stat.leaves += 1;
            // the free digits after the last 1 of `c`, all digits after `j` if there is none
            let count = if c == 0 { m - 1 - v.j } else { c.trailing_zeros() as usize };
            let targets: Vec<u32> = (0..count).rev().map(|i| c | 1 << i).collect();
            let mut leaf = Leaf::new(c, &targets, (!use_lead).then_some((v.low, &v.ops)), rhs);
            let found = self.solve_leaf(alg, v, &mut leaf, &mut clock);
            stat.largest = stat.largest.max((leaf.system.len(), leaf.system.rows()));
            let Some((step, sol)) = found else {
                if !use_lead && targets.contains(&v.low) {
                    self.push_words(alg, v, &mut leaf, v.low, vec![v.ops.clone()]);
                    if leaf.system.solve(&leaf.rhs, false).is_some() {
                        return Err(failure(c, "only solvable with the leading word"));
                    }
                }
                return Err(failure(c, "no solution"));
            };
            stat.leaf_stages[step] += 1;
            let mut lifts: BTreeMap<u32, Elt> = BTreeMap::new();
            for (b, w, coeff) in leaf.terms(sol) {
                lifts.entry(b).or_default().add_term(w, coeff);
            }
            for (b, x) in lifts {
                let first = alg.first_factor(&v.src, x.words(), 0);
                for (c2, y, by) in self.outgoing_from(b, v.j + 1).filter(|e| e.0 != c) {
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

    /// Changes the components `result` from the vertex `v` by a boundary `z ; d` so that the
    /// component to `v.low` is the uncorrected one.  This is possible: some differential of the
    /// cube has this leading component, and the difference of two lifts of positive degree is a
    /// cycle, hence a boundary.
    fn normalize(
        &self,
        alg: &mut Algebra,
        v: &Vertex,
        result: &mut BTreeMap<u32, Elt>,
        stat: &mut LiftStat,
    ) -> Result<(), BlockError> {
        let mut clock = Clock::new();
        let mut rhs = Elt::from_terms(vec![(v.ops.clone(), v.sign)]);
        rhs.add_scaled(&result[&v.low], -1);
        if rhs.is_empty() {
            return Ok(());
        }
        stat.normalized += 1;
        let mut targets: Vec<u32> = self.incoming(v.low, v.j + 1).collect();
        targets.sort_unstable();
        let mut leaf = Leaf::new(v.low, &targets, None, rhs);
        let Some((_, sol)) = self.solve_leaf(alg, v, &mut leaf, &mut clock) else {
            let place = binary(v.a, self.word.len());
            return Err(self.failure(v.j, &place, "the leading component cannot be normalized"));
        };
        for (b, w, coeff) in leaf.terms(sol) {
            let first = alg.first_factor(&v.src, [(w.as_slice(), coeff)], 0);
            for (c, y, by) in self.outgoing_from(b, v.j + 1) {
                result.entry(c).or_default().absorb(alg.times(&first, y.iter(), by), 1);
            }
        }
        clock.lap(|t| &mut t.products);
        stat.times.add(&clock.times);
        stat.slowest = stat.times.total();
        Ok(())
    }
}
