//! The triangular lifting for the cone: the components from a summand, one target at a time, with
//! the unknowns found by division.

use super::need::Need;
use super::{Cone, Found, Glued};
use crate::algebra::Algebra;
use crate::basis::{basis_word, strands_of, HomSpace, LEAF_STAGES};
use crate::grading::{Deg, Multigrading};
use crate::solver::Sparse;
use crate::system::System;
use crate::trace::{self, Attempt, Part};
use crate::types::{Elt, Op, Row, RowElt, Strand, Word, MAX_STRANDS};
use rustc_hash::FxHashSet;
use std::collections::BTreeMap;

/// The number of rounds of [`Leaf::divide`] before all basis words are tried.
pub(super) const DIVISIONS: usize = 4;

/// The most dots that [`Leaf::divide`] adds to those of the word that it divides.
const EXTRA_DOTS: usize = 2;

/// A summand with a component to the target of a leaf.
struct Source<'a> {
    /// Its number in the cone.
    summand: u32,
    /// The space of the components to it, and their degree.
    space: HomSpace,
    deg: Deg,
    /// Its component to the target, with the sign.
    edge: RowElt<'a>,
    sign: i64,
}

/// One system of the triangular lifting: the components from the state `st` to the summands whose
/// last target is `c`, with the row of `c` only.
pub(super) struct Leaf<'a> {
    grad: &'a Multigrading,
    st: &'a [Strand],
    /// The positions of the black strands of `st`.
    blacks: Vec<u8>,
    /// The summands to which there can be a component.
    sources: Vec<Source<'a>>,
    /// The unknowns: the summand and the word.
    cands: Vec<(u32, Word)>,
    tried: FxHashSet<(u32, Word)>,
    system: System,
    /// The words of the row that occur in the right side or in a column.
    seen: FxHashSet<Word>,
}

impl<'a> Leaf<'a> {
    /// The leaf without unknowns, for the state `st` of multidegree `shift`.
    fn new(cone: &'a Cone, st: &'a [Strand], shift: Deg, c: usize, sources: &[usize]) -> Leaf<'a> {
        let source = |&b: &usize| {
            // without the same strands there is no component
            let space = HomSpace::new(&cone.grad, st, &cone.state(b))?;
            let mut edges = cone.outgoing(b).filter(|e| e.0 == c);
            let (_, edge, sign) = edges.next().expect("a component to the target");
            Some(Source { summand: b as u32, space, deg: cone.shift(b) - shift, edge, sign })
        };
        Leaf {
            grad: &cone.grad,
            st,
            blacks: (0..st.len()).filter(|&p| !st[p].is_red()).map(|p| p as u8).collect(),
            sources: sources.iter().filter_map(source).collect(),
            cands: Vec::new(),
            tried: FxHashSet::default(),
            system: System::new(),
            seen: FxHashSet::default(),
        }
    }

    /// The number of sources.
    pub(super) fn sources(&self) -> usize {
        self.sources.len()
    }

    /// The basis words to the source `i` in the step `step < LEAF_STAGES`.
    pub(super) fn basis_step(&self, i: usize, step: usize) -> Vec<Word> {
        let Source { space, deg, .. } = &self.sources[i];
        space.basis_step(self.grad, deg, step)
    }

    /// Adds the unknown `word` to the source `i` and returns its column, the product with the
    /// component to the target; `None` if it is not new.
    pub(super) fn column(&mut self, alg: &mut Algebra, i: usize, word: Word) -> Option<Elt> {
        let Source { summand, edge, sign, .. } = self.sources[i];
        if !self.tried.insert((summand, word.clone())) {
            return None;
        }
        let clock = trace::start();
        let first = alg.first_factor(self.st, [(word.as_slice(), 1)], 0);
        let mut xy = alg.times(&first, edge.iter(), 0);
        xy.scale(sign);
        trace::stop(Part::Columns, clock);
        self.cands.push((summand, word));
        Some(xy)
    }

    /// Adds the unknown `word` to the source `i` with its column, if it is new.  Returns the words
    /// of the column that were not seen yet.
    fn push(&mut self, alg: &mut Algebra, i: usize, word: Word) -> Vec<Word> {
        let Some(xy) = self.column(alg, i, word) else { return Vec::new() };
        let seen = &mut self.seen;
        let new = xy.iter().filter(|t| seen.insert(t.0.clone())).map(|t| t.0.clone()).collect();
        self.system.push([(0, xy)]);
        new
    }

    /// The words `x` to the source `i` for which the word `w` of the row can be the leading
    /// term of the product of `x` with a term `t` of the component to the target: the strands
    /// of `x` go where those of `w` go, followed backwards along `t`.  The degree gives the
    /// number of dots of `x`: the dots of `w`, or some of them, or at most [`EXTRA_DOTS`] more.
    pub(super) fn divide(&self, i: usize, w: &[Op]) -> Vec<Word> {
        let Source { space, deg, edge, .. } = &self.sources[i];
        let n = self.st.len();
        let (target, dots) = strands_of(n, w);
        let mut out = Vec::new();
        for (t, _) in edge.iter() {
            let (along, _) = strands_of(n, t);
            let mut back = [0u8; MAX_STRANDS];
            (0..n).for_each(|j| back[along[j] as usize] = j as u8);
            let pos: Vec<u8> = target.iter().map(|&q| back[q as usize]).collect();
            let Some(k) = space.dots_of(self.grad, self.st, deg, &pos) else { continue };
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

    /// `System::solve`, with the measurements of `trace`.
    fn attempt(
        &self,
        rhs: &[(u32, Elt)],
        reduced: bool,
        round: impl FnOnce() -> String,
    ) -> Option<Sparse> {
        let clock = trace::start();
        let sol = self.system.solve(rhs, reduced);
        trace::stop(Part::Solve, clock);
        trace::attempt(clock, || Attempt {
            round: round(),
            size: (self.system.len(), self.system.rows(), self.system.entries()),
            terms: sol.as_ref().map(|s| s.len()),
        });
        sol
    }

    /// A solution with the right side `rhs`; `stat` counts how it was found.  The unknowns come
    /// from [`Leaf::divide`], first for the words of `rhs`, then for the new words of their
    /// columns, at most [`DIVISIONS`] rounds; after that all basis words are tried by their number
    /// of dots.  The solutions of the division are size-reduced, since a larger solution leaves a
    /// larger right side to the later targets.
    fn solve(&mut self, alg: &mut Algebra, rhs: Elt, stat: &mut Found) -> Option<Sparse> {
        let mut pending: Vec<Word> = rhs.iter().map(|t| t.0.clone()).collect();
        self.seen.extend(pending.iter().cloned());
        let rhs = [(0, rhs)];
        for round in 0..DIVISIONS {
            let before = self.system.len();
            let mut next = Vec::new();
            for w in &pending {
                for i in 0..self.sources.len() {
                    let clock = trace::start();
                    let words = self.divide(i, w);
                    trace::stop(Part::Divide, clock);
                    for x in words {
                        next.extend(self.push(alg, i, x));
                    }
                }
            }
            if self.system.len() == before {
                break;
            }
            if let Some(sol) = self.attempt(&rhs, true, || round.to_string()) {
                stat.divisions[round] += 1;
                return Some(sol);
            }
            pending = next;
        }
        for step in 0..LEAF_STAGES {
            let before = self.system.len();
            for i in 0..self.sources.len() {
                for w in self.basis_step(i, step) {
                    self.push(alg, i, w);
                }
            }
            if self.system.len() > before {
                if let Some(sol) = self.attempt(&rhs, false, || format!("words{step}")) {
                    stat.leaf_stages[step] += 1;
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

impl Cone<'_> {
    /// The components from the summand `a` of `glued` with `x ; d = flat`, one target at a time
    /// from the last to the first, as in `BlockCube::lift`; `out` is the statistics so far.  With
    /// [`Run::by_need`](crate::blockcube::Run::by_need) the systems are those of `need`.
    ///
    /// The unknowns at a target `c` are the components to the summands whose last target is `c`;
    /// their other components go to earlier targets, since every component lowers the position,
    /// and are subtracted there.  Summands with a known component are not unknowns.  That every
    /// target has a solution is not proved: an error if one has none.
    pub(super) fn lift(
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
            let sol = if self.run.by_need {
                Need::new(&mut leaf, &rhs).solve(alg, &mut out)
            } else {
                leaf.solve(alg, rhs, &mut out)
            };
            let Some(sol) = sol else {
                return Err(format!(
                    "no components found for the summand {a} of the cube of {:?}: the lifting \
                     has no solution at the target {c} ({} sources, {} unknowns)",
                    glued.cube.state(0),
                    sources.len(),
                    leaf.cands.len()
                ));
            };
            // each unknown is one product
            out.products += leaf.cands.len();
            out.columns += leaf.cands.len();
            out.largest = out.largest.max(leaf.cands.len());
            let mut lifts: BTreeMap<u32, Elt> = BTreeMap::new();
            for (k, v) in sol {
                out.coefficients.push(v.unsigned_abs());
                let (b, w) = &leaf.cands[k as usize];
                lifts.entry(*b).or_default().add_term(w, v);
            }
            let clock = trace::start();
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
            trace::stop(Part::Later, clock);
        }
        out.row = Row::new(row.into_iter().filter(|e| !e.1.is_empty()).collect());
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lists_of_dots() {
        assert_eq!(subsets(&[1, 1, 2], 2), [[1, 1], [1, 2]]);
        assert_eq!(subsets(&[1, 2], 0), [[0u8; 0]]);
        assert!(subsets(&[1], 2).is_empty());
        assert_eq!(multisets(&[1, 3], 2), [[1, 1], [1, 3], [3, 3]]);
        assert_eq!(multisets(&[1, 3], 0), [[0u8; 0]]);
    }
}
