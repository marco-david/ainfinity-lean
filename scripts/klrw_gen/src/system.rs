//! The linear systems of the block cubes and of the cone: columns indexed by the unknowns, rows
//! indexed by pairs of a target and a word.

use crate::solver::{solvable, solve, solve_reduced, Sparse};
use crate::types::{Elt, Word};
use rustc_hash::{FxHashMap, FxHashSet};

/// A system of linear equations over the integers whose rows are pairs `(target, word)`.  The
/// solver treats the rows in the order of `sorted` in Python, so the targets must be numbered in
/// the order of the Python keys (tuples of a vertex, or numbers of summands).
#[derive(Default)]
pub struct System {
    ids: FxHashMap<(u32, Word), u32>,
    columns: Vec<Sparse>,
}

impl System {
    /// The system without unknowns.
    pub fn new() -> System {
        System::default()
    }

    /// The number of unknowns.
    pub fn len(&self) -> usize {
        self.columns.len()
    }

    /// Whether there are no unknowns.
    pub fn is_empty(&self) -> bool {
        self.columns.is_empty()
    }

    /// The number of rows that are not zero.
    pub fn rows(&self) -> usize {
        self.ids.len()
    }

    /// The number of entries of the columns.
    pub fn entries(&self) -> usize {
        self.columns.iter().map(|c| c.len()).sum()
    }

    /// Adds an unknown with the given column: the entries to pairwise different targets.
    pub fn push(&mut self, column: impl IntoIterator<Item = (u32, Elt)>) {
        let mut out = Sparse::new();
        for (tgt, x) in column {
            for (word, v) in x.into_terms() {
                let next = self.ids.len() as u32;
                out.push((*self.ids.entry((tgt, word)).or_insert(next), v));
            }
        }
        self.columns.push(out);
    }

    /// The targets that occur in the rows.
    pub fn targets(&self) -> FxHashSet<u32> {
        self.ids.keys().map(|k| k.0).collect()
    }

    /// The solution that Python finds for the right side `rhs`, or `None`: `IntSolver.solve`, or
    /// with `reduced` the function `solve` of `scripts/klrw_lift.py`.  Whether there is a solution
    /// is tested first without the matrix of the column operations, which only the size reduction
    /// needs: it has many more entries than the system.
    pub fn solve(&self, rhs: &[(u32, Elt)], reduced: bool) -> Option<Sparse> {
        // a row of the right side in which all columns are zero: no solution
        let mut right = Sparse::new();
        for (tgt, x) in rhs {
            for (word, v) in x {
                right.push((*self.ids.get(&(*tgt, word.clone()))?, *v));
            }
        }
        if self.is_empty() {
            return None;
        }
        let mut keys: Vec<(&(u32, Word), u32)> = self.ids.iter().map(|(k, &i)| (k, i)).collect();
        keys.sort_unstable();
        let mut rank = vec![0; keys.len()];
        for (r, (_, i)) in keys.iter().enumerate() {
            rank[*i as usize] = r as u32;
        }
        let ranked = |c: &Sparse| {
            let mut c: Sparse = c.iter().map(|&(i, v)| (rank[i as usize], v)).collect();
            c.sort_unstable();
            c
        };
        let columns: Vec<Sparse> = self.columns.iter().map(ranked).collect();
        let right = ranked(&right);
        if !reduced {
            return solve(&columns, &right);
        }
        // the test first: most systems of the cone have no solution, and the reduced solution
        // needs far more memory and time
        solvable(&columns, &right).then(|| solve_reduced(&columns, &right)).flatten()
    }
}
