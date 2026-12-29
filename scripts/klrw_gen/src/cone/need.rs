//! The triangular lifting for the cone with unknowns by need: the systems of the module `lift`
//! with fewer unknowns, one elimination for each target, and a size reduction in small
//! subsystems.
//!
//! The rows are eliminated by the number of crossings of their words, the most crossings first.
//! The product of an unknown with the component to the target has the word with the most crossings
//! as its leading term, up to the terms that [`Leaf::divide`] does not find, so a word of the right
//! side is replaced by words with fewer crossings.  Hence division is asked only for the words that
//! are left of the right side after its reduction by the columns so far, a part of them at a time.
//!
//! Which solution is found depends on all constants of this module: with a change of them, or of
//! the order of the steps, the number [`METHOD`] is to be changed.

use super::lift::Leaf;
use super::{Found, DIVISIONS};
use crate::algebra::Algebra;
use crate::basis::LEAF_STAGES;
use crate::growing::Growing;
use crate::solver::{shorten_solution, Sparse};
use crate::trace::{self, Attempt, Part};
use crate::types::{Elt, Word};
use rustc_hash::{FxHashMap, FxHashSet};

/// The version of the method, a part of the hash of a case.
pub(super) const METHOD: u32 = 1;

/// A round of the division asks for one of this many parts of the words that are left, those with
/// the most crossings, ...
const PARTS: usize = 32;

/// ... but for this many words at least, if there are as many.
const LEAST: usize = 8;

/// The number of unknowns after which the system is tried again when all basis words are taken.
const BATCH: usize = 2000;

/// The largest number of unknowns of a solution that are changed together, see [`Need::shorten`].
const CHUNK: usize = 200;

/// The largest number of other unknowns in the subsystem of such a part of a solution.
const NEAR: usize = 2000;

/// The largest number of passes of [`Need::shorten`].
const PASSES: usize = 3;

/// For each row the columns with an entry in it.
struct RowIndex {
    /// Where the columns of a row start in `columns`; one more entry for the end.
    start: Vec<u32>,
    columns: Vec<u32>,
}

impl RowIndex {
    fn new(rows: usize, columns: &[Sparse]) -> RowIndex {
        let mut start = vec![0; rows + 1];
        for &(r, _) in columns.iter().flatten() {
            start[r as usize + 1] += 1;
        }
        (0..rows).for_each(|r| start[r + 1] += start[r]);
        let (mut next, mut list) = (start.clone(), vec![0; start[rows] as usize]);
        for (j, column) in columns.iter().enumerate() {
            for &(r, _) in column {
                list[next[r as usize] as usize] = j as u32;
                next[r as usize] += 1;
            }
        }
        RowIndex { start, columns: list }
    }

    fn of(&self, r: u32) -> &[u32] {
        &self.columns[self.start[r as usize] as usize..self.start[r as usize + 1] as usize]
    }

    /// Adds to `list`, which has pairwise different columns, the columns that share a row with one
    /// of its first `len` columns and satisfy `wanted`, until there are `most` columns.  The
    /// length `None` stands for the whole list, with the columns added on the way.
    fn grow(
        &self,
        columns: &[Sparse],
        list: &mut Vec<u32>,
        len: Option<usize>,
        most: usize,
        wanted: impl Fn(u32) -> bool,
    ) {
        let mut inside: FxHashSet<u32> = list.iter().copied().collect();
        let mut i = 0;
        while i < len.unwrap_or(list.len()) {
            for &(r, _) in &columns[list[i] as usize] {
                for &j in self.of(r) {
                    if list.len() >= most {
                        return;
                    }
                    if wanted(j) && inside.insert(j) {
                        list.push(j);
                    }
                }
            }
            i += 1;
        }
    }
}

/// The search around the words that are left for other words to ask for, see
/// [`Need::neighbours`].
struct Search {
    index: RowIndex,
    /// The rows and the columns that were reached.
    rows: Vec<bool>,
    columns: Vec<bool>,
}

/// The system of a leaf with unknowns by need.
pub(super) struct Need<'l, 'a> {
    leaf: &'l mut Leaf<'a>,
    /// The words of the rows, and their numbers.
    words: Vec<Word>,
    ids: FxHashMap<Word, u32>,
    system: Growing,
    /// Whether the division was asked for a word.
    divided: Vec<bool>,
}

impl<'l, 'a> Need<'l, 'a> {
    /// The system of the leaf, which has no unknowns, with the right side `rhs`.
    pub(super) fn new(leaf: &'l mut Leaf<'a>, rhs: &Elt) -> Need<'l, 'a> {
        let (words, ids, system) = (Vec::new(), FxHashMap::default(), Growing::default());
        let mut need = Need { leaf, words, ids, system, divided: Vec::new() };
        let right = need.vector(rhs);
        need.system.set_right_side(right);
        need
    }

    /// An element as a vector, with new rows for new words.
    fn vector(&mut self, x: &Elt) -> Sparse {
        let mut out = Sparse::with_capacity(x.len());
        for (word, v) in x {
            let row = self.ids.get(word).copied().unwrap_or_else(|| {
                let crossings = word.iter().filter(|o| !o.is_dot()).count();
                let row = self.system.add_row(u32::MAX - crossings as u32);
                self.ids.insert(word.clone(), row);
                self.words.push(word.clone());
                self.divided.push(false);
                row
            });
            out.push((row, *v));
        }
        out.sort_unstable();
        out
    }

    /// Adds the unknown `word` to the source `i`, if it is new.
    fn push(&mut self, alg: &mut Algebra, i: usize, word: Word) {
        if let Some(xy) = self.leaf.column(alg, i, word) {
            let column = self.vector(&xy);
            self.system.push(column);
        }
    }

    /// Adds the unknowns that division gives for the word of the row `r`, if it was not asked
    /// before.
    fn divide(&mut self, alg: &mut Algebra, r: u32) {
        if std::mem::replace(&mut self.divided[r as usize], true) {
            return;
        }
        for i in 0..self.leaf.sources() {
            let clock = trace::start();
            let words = self.leaf.divide(i, &self.words[r as usize]);
            trace::stop(Part::Divide, clock);
            words.into_iter().for_each(|x| self.push(alg, i, x));
        }
    }

    /// `Growing::solve`, with the measurements of `trace`.
    fn attempt(&mut self, round: impl FnOnce() -> String) -> Option<Sparse> {
        let clock = trace::start();
        let sol = self.system.solve();
        trace::stop(Part::Solve, clock);
        trace::attempt(clock, || Attempt {
            round: round(),
            size: (self.system.len(), self.system.rows(), self.system.entries()),
            terms: sol.as_ref().map(|s| s.len()),
        });
        sol
    }

    /// A solution; `stat` counts how it was found.  The unknowns come from division as long as it
    /// gives new ones, then a part of all basis words is added, by their number of dots, and so
    /// on.
    pub(super) fn solve(mut self, alg: &mut Algebra, stat: &mut Found) -> Option<Sparse> {
        let mut round = 0;
        let (mut step, mut words) = (0, Vec::new().into_iter());
        loop {
            while self.ask(alg) {
                if let Some(sol) = self.attempt(|| round.to_string()) {
                    stat.divisions[round.min(DIVISIONS - 1)] += 1;
                    return Some(self.shorten(alg, sol));
                }
                round += 1;
            }
            // division gives nothing new
            loop {
                let before = self.system.len();
                while self.system.len() < before + BATCH {
                    if let Some((i, x)) = words.next() {
                        self.push(alg, i, x);
                    } else if step == LEAF_STAGES || self.system.len() > before {
                        break;
                    } else {
                        let leaf = &self.leaf;
                        let list = |i| leaf.basis_step(i, step).into_iter().map(move |x| (i, x));
                        words = (0..leaf.sources()).flat_map(list).collect::<Vec<_>>().into_iter();
                        step += 1;
                    }
                }
                if self.system.len() == before {
                    return None;
                }
                let left = self.system.rest();
                if let Some(sol) = self.attempt(|| format!("words{}", step - 1)) {
                    stat.leaf_stages[step - 1] += 1;
                    return Some(self.shorten(alg, sol));
                }
                if words.len() == 0 || self.system.rest() != left {
                    break;
                }
            }
        }
    }

    /// Adds unknowns by division; returns whether there are new ones.  First a part of the words
    /// that are left of the right side is asked for.  If none of them gives anything new, the words
    /// near them are asked for: those of the columns in which they occur, then those of the
    /// columns in which these occur, and so on.
    fn ask(&mut self, alg: &mut Algebra) -> bool {
        let before = self.system.len();
        let left = self.system.rest();
        // the words that are left are sorted by their place in the elimination
        let new = left.iter().copied().filter(|&r| !self.divided[r as usize]);
        let new: Vec<u32> = new.collect();
        let mut new = new.as_slice();
        while !new.is_empty() {
            let (part, later) = new.split_at(new.len().min(new.len().div_ceil(PARTS).max(LEAST)));
            part.iter().for_each(|&r| self.divide(alg, r));
            if self.system.len() > before {
                return true;
            }
            new = later;
        }
        let clock = trace::start();
        let index = RowIndex::new(self.words.len(), self.system.columns());
        let (rows, columns) = (vec![false; self.words.len()], vec![false; self.system.len()]);
        let mut search = Search { index, rows, columns };
        let mut rows = left;
        rows.iter().for_each(|&r| search.rows[r as usize] = true);
        trace::stop(Part::Search, clock);
        while self.system.len() == before {
            let clock = trace::start();
            rows = self.neighbours(&rows, &mut search);
            trace::stop(Part::Search, clock);
            if rows.is_empty() {
                return false;
            }
            rows.iter().for_each(|&r| self.divide(alg, r));
        }
        true
    }

    /// The rows that were not reached yet and share a column with one of `rows`.
    fn neighbours(&self, rows: &[u32], search: &mut Search) -> Vec<u32> {
        let mut out = Vec::new();
        for &r in rows {
            for &j in search.index.of(r) {
                if !std::mem::replace(&mut search.columns[j as usize], true) {
                    for &(r, _) in &self.system.columns()[j as usize] {
                        if !std::mem::replace(&mut search.rows[r as usize], true) {
                            out.push(r);
                        }
                    }
                }
            }
        }
        out
    }

    /// Makes a solution smaller.  First the unknowns that division gives for all words of its
    /// columns are added.  Then the solution is changed in parts: at most [`CHUNK`] of its unknowns
    /// that are connected by common rows, with at most [`NEAR`] unknowns that share a row with
    /// them, all other unknowns fixed.  This is a system of whole columns, so a solution of it
    /// gives a solution of the whole system.  The passes end when nothing gets smaller.  The
    /// result is tested against the system.
    fn shorten(mut self, alg: &mut Algebra, sol: Sparse) -> Sparse {
        let x = if sol.is_empty() { sol } else { self.shorter(alg, &sol) };
        // the test costs little, and nothing else tests a solution unless `--check` is given
        assert!(self.system.solves(&x), "klrw_gen: a solution does not solve its system");
        x
    }

    /// The steps of [`Need::shorten`] for a solution that is not empty.
    fn shorter(&mut self, alg: &mut Algebra, sol: &Sparse) -> Sparse {
        let support = sol.iter().flat_map(|e| &self.system.columns()[e.0 as usize]);
        let mut rows: Vec<u32> = support.map(|e| e.0).collect();
        rows.sort_unstable();
        rows.dedup();
        rows.into_iter().for_each(|r| self.divide(alg, r));
        let clock = trace::start();
        let columns = self.system.columns();
        let x = shorten_near(self.words.len(), columns, sol);
        trace::stop(Part::Shorten, clock);
        x
    }
}

/// The solution `sol` of a system made smaller in parts, see [`Need::shorten`].
fn shorten_near(rows: usize, columns: &[Sparse], sol: &[(u32, i64)]) -> Sparse {
    let index = RowIndex::new(rows, columns);
    let mut x = vec![0; columns.len()];
    sol.iter().for_each(|&(j, v)| x[j as usize] = v);
    let size = |x: &[i64]| x.iter().map(|v| v.unsigned_abs() as u128).sum::<u128>();
    for _ in 0..PASSES {
        let before = size(&x);
        let mut done = vec![false; x.len()];
        for s in 0..x.len() {
            if x[s] == 0 || done[s] {
                continue;
            }
            let mut part = vec![s as u32];
            index.grow(columns, &mut part, None, CHUNK, |j| x[j as usize] != 0);
            part.iter().for_each(|&j| done[j as usize] = true);
            let len = part.len();
            index.grow(columns, &mut part, Some(len), len + NEAR, |_| true);
            shorten_part(columns, part, &mut x);
        }
        if size(&x) == before {
            break;
        }
    }
    x.iter().zip(0..).filter(|e| *e.0 != 0).map(|(&v, j)| (j, v)).collect()
}

/// Makes the solution `x` smaller by a change of the unknowns `part` only.
fn shorten_part(columns: &[Sparse], mut part: Vec<u32>, x: &mut [i64]) {
    part.sort_unstable();
    let mut rows: Vec<u32> =
        part.iter().flat_map(|&j| columns[j as usize].iter().map(|e| e.0)).collect();
    rows.sort_unstable();
    rows.dedup();
    let place: FxHashMap<u32, u32> = rows.into_iter().zip(0..).collect();
    // the new numbers of the rows have the order of the old ones, so the columns stay sorted
    let column = |&j: &u32| columns[j as usize].iter().map(|&(r, v)| (place[&r], v)).collect();
    let system: Vec<Sparse> = part.iter().map(column).collect();
    let own = part.iter().zip(0..).map(|(&j, i)| (i, x[j as usize]));
    let own: Sparse = own.filter(|e| e.1 != 0).collect();
    let new = shorten_solution(&system, &own);
    part.iter().for_each(|&j| x[j as usize] = 0);
    new.into_iter().for_each(|(i, v)| x[part[i as usize] as usize] = v);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shorter_solutions() {
        // pseudo-random systems, larger than one part: a chain of small systems
        let mut seed = 7u64;
        let mut random = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let (rows, count) = (900, 1500);
        let mut columns: Vec<Sparse> = Vec::new();
        for j in 0..count as u64 {
            let first = j * rows / count as u64;
            let entries = (first..rows.min(first + 5)).filter_map(|r| {
                let v = if random(2) == 0 { random(5) as i64 - 2 } else { 0 };
                (v != 0).then_some((r as u32, v))
            });
            columns.push(entries.collect());
        }
        let image = |x: &Sparse| {
            let mut out = vec![0; rows as usize];
            for &(j, v) in x {
                columns[j as usize].iter().for_each(|e| out[e.0 as usize] += v * e.1);
            }
            out
        };
        let size = |x: &Sparse| x.iter().map(|e| e.1.abs()).sum::<i64>();
        let sol: Sparse = (0..count).map(|j| (j, random(7) as i64 - 3)).collect();
        let sol: Sparse = sol.into_iter().filter(|e| e.1 != 0).collect();
        assert!(sol.len() > 2 * CHUNK);
        let new = shorten_near(rows as usize, &columns, &sol);
        assert_eq!(image(&new), image(&sol));
        assert!(new.windows(2).all(|w| w[0].0 < w[1].0) && new.iter().all(|e| e.1 != 0));
        assert!(size(&new) < size(&sol), "{} {}", size(&new), size(&sol));
    }

    #[test]
    fn index_of_rows() {
        let columns = [vec![(0, 1), (2, 1)], vec![(2, -1)], vec![(3, 1)], vec![(0, 2), (3, 5)]];
        let index = RowIndex::new(4, &columns);
        let all: Vec<&[u32]> = (0..4).map(|r| index.of(r)).collect();
        assert_eq!(all, [&[0, 3][..], &[], &[0, 1], &[2, 3]]);
        let grow = |len, most| {
            let mut list = vec![1];
            index.grow(&columns, &mut list, len, most, |_| true);
            list
        };
        assert_eq!(grow(Some(1), 9), [1, 0]);
        assert_eq!((grow(None, 9), grow(None, 3)), (vec![1, 0, 3, 2], vec![1, 0, 3]));
    }
}
