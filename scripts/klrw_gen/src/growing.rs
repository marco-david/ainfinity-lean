//! A linear system over the integers with one right side that gets new columns round after round:
//! one elimination that is never started again.
//!
//! The pivot columns and a record of the column operations are kept, not the matrix of the
//! operations (as in the function `solve` of [`crate::solver`]).

use crate::solver::{checked, solve_reduced, Int, Overflow, Sparse};
use crate::trace;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

/// The number of the right side among the columns, in the operations.
const RIGHT: u32 = u32::MAX;

/// No pivot in a row.
const NONE: u32 = u32::MAX;

/// A vector in work: a dense array, and a heap of the rows that can be nonzero.
#[derive(Default)]
struct Work<T> {
    value: Vec<T>,
    /// Whether a row is in the heap.
    marked: Vec<bool>,
    /// The rows with their places in the elimination, the first one on top.
    heap: BinaryHeap<Reverse<(u32, u32)>>,
}

impl<T: Int> Work<T> {
    /// `self -= k * column`.
    fn subtract(&mut self, order: &[u32], column: &[(u32, T)], k: T) -> Result<(), Overflow> {
        for &(r, v) in column {
            let entry = &mut self.value[r as usize];
            *entry = entry.sub(k.mul(v)?)?;
            if !std::mem::replace(&mut self.marked[r as usize], true) {
                self.heap.push(Reverse((order[r as usize], r)));
            }
        }
        Ok(())
    }

    /// Writes a sparse vector into the empty array.
    fn load(&mut self, order: &[u32], column: impl IntoIterator<Item = (u32, T)>) {
        for (r, v) in column {
            self.value[r as usize] = v;
            self.marked[r as usize] = true;
            self.heap.push(Reverse((order[r as usize], r)));
        }
    }

    /// Takes the first nonzero entry out of the vector.
    fn pop(&mut self) -> Option<(u32, T)> {
        while let Some(Reverse((_, r))) = self.heap.pop() {
            self.marked[r as usize] = false;
            let v = std::mem::take(&mut self.value[r as usize]);
            if !v.is_zero() {
                return Some((r, v));
            }
        }
        None
    }

    /// The vector with the entry `first` that was taken out before; empties the array.
    fn unload(&mut self, first: (u32, T)) -> Vec<(u32, T)> {
        let mut out = vec![first];
        for Reverse((_, r)) in self.heap.drain() {
            self.marked[r as usize] = false;
            let v = std::mem::take(&mut self.value[r as usize]);
            if !v.is_zero() {
                out.push((r, v));
            }
        }
        out.shrink_to_fit();
        out
    }
}

/// A sparse vector with entries of another integer type.
fn narrow<T: Int>(x: &[(u32, i64)]) -> Result<Vec<(u32, T)>, Overflow> {
    x.iter().filter(|e| e.1 != 0).map(|&(r, v)| Ok((r, T::from_i64(v)?))).collect()
}

/// The elimination with one integer type.
#[derive(Default)]
struct Core<T> {
    /// The pivot columns with their numbers; the first entry is that of the pivot row.
    pivots: Vec<(u32, Vec<(u32, T)>)>,
    /// For each row the number of its pivot in `pivots`, or [`NONE`].
    at: Vec<u32>,
    /// The operations `(q, p, k)`: `column q -= k * column p`.
    operations: Vec<(u32, u32, T)>,
    /// What is left of the right side, in the order of the elimination.
    rest: Vec<(u32, T)>,
    work: Work<T>,
}

impl<T: Int> Core<T> {
    /// The elimination without columns, for the right side `rhs`.
    fn new(order: &[u32], rhs: &[(u32, i64)]) -> Result<Core<T>, Overflow> {
        let mut rest = narrow(rhs)?;
        rest.sort_unstable_by_key(|&(r, _)| (order[r as usize], r));
        Ok(Core { rest, ..Core::default() })
    }

    /// Makes room for `rows` rows.
    fn resize(&mut self, rows: usize) {
        self.at.resize(rows, NONE);
        self.work.value.resize(rows, T::default());
        self.work.marked.resize(rows, false);
    }

    /// Reduces the column `q` with the pivot columns; what is left becomes a pivot column.  At a
    /// row where the division leaves a remainder the two columns change their roles.
    fn push(&mut self, order: &[u32], mut q: u32, column: &[(u32, i64)]) -> Result<(), Overflow> {
        self.resize(order.len());
        let (start, mut swapped) = (self.operations.len(), false);
        self.work.load(order, narrow(column)?);
        while let Some((r, v)) = self.work.pop() {
            let i = self.at[r as usize];
            if i == NONE {
                self.at[r as usize] = self.pivots.len() as u32;
                self.pivots.push((q, self.work.unload((r, v))));
                return Ok(());
            }
            let (p, pivot) = &mut self.pivots[i as usize];
            let (k, exact) = v.div_floor(pivot[0].1)?;
            if !k.is_zero() {
                self.operations.push((q, *p, k));
                self.work.subtract(order, &pivot[1..], k)?;
            }
            if !exact {
                let rest = v.sub(k.mul(pivot[0].1)?)?;
                // the entries after `rest` are made small, else they can grow with every change
                let mut new = vec![(r, rest)];
                self.reduce_work(order, q, &mut new)?;
                let (p, pivot) = &mut self.pivots[i as usize];
                let old = std::mem::replace(pivot, new);
                std::mem::swap(&mut q, p);
                self.work.load(order, old);
                swapped = true;
            }
        }
        if !swapped {
            // the column is not used, so the operations on it do not matter
            self.operations.truncate(start);
        }
        Ok(())
    }

    /// Reduces the column `q`, which is in work, at all rows with a pivot; adds the remainders and
    /// the entries in the other rows to `out`.
    fn reduce_work(
        &mut self,
        order: &[u32],
        q: u32,
        out: &mut Vec<(u32, T)>,
    ) -> Result<(), Overflow> {
        while let Some((r, mut v)) = self.work.pop() {
            let i = self.at[r as usize];
            if i != NONE {
                let (p, pivot) = &self.pivots[i as usize];
                let k = v.div_floor(pivot[0].1)?.0;
                if !k.is_zero() {
                    self.operations.push((q, *p, k));
                    self.work.subtract(order, &pivot[1..], k)?;
                    v = v.sub(k.mul(pivot[0].1)?)?;
                }
            }
            if !v.is_zero() {
                out.push((r, v));
            }
        }
        Ok(())
    }

    /// Reduces the right side; returns whether nothing is left.
    fn reduce(&mut self, order: &[u32]) -> Result<bool, Overflow> {
        self.resize(order.len());
        let mut rest = std::mem::take(&mut self.rest);
        self.work.load(order, rest.drain(..));
        self.reduce_work(order, RIGHT, &mut rest)?;
        self.rest = rest;
        Ok(self.rest.is_empty())
    }

    /// The solution when nothing is left of the right side, for `n` columns: the operations are
    /// applied to the unit vector of the right side in the reversed order.
    fn solution<W: Int>(&self, n: usize) -> Result<Sparse, Overflow> {
        let mut x = vec![W::default(); n];
        let one = W::from_i64(1)?;
        for &(q, p, k) in self.operations.iter().rev() {
            // the coefficients of the right side minus the columns
            let y = if q == RIGHT { W::default().sub(one)? } else { x[q as usize] };
            if !y.is_zero() {
                let k = W::from_i64(k.to_i64().ok_or(Overflow)?)?;
                x[p as usize] = x[p as usize].sub(k.mul(y)?)?;
            }
        }
        let entry = |(j, v): (usize, &W)| Ok((j as u32, v.to_i64().ok_or(Overflow)?));
        x.iter().enumerate().filter(|e| !e.1.is_zero()).map(entry).collect()
    }
}

/// Whether no row occurs twice in a column.
fn once(column: &[(u32, i64)]) -> bool {
    let mut rows: Vec<u32> = column.iter().map(|e| e.0).collect();
    rows.sort_unstable();
    rows.windows(2).all(|w| w[0] != w[1])
}

/// Eliminates the columns from the number `new` on, and reduces the right side.
fn grow<T: Int>(
    core: &mut Core<T>,
    order: &[u32],
    columns: &[Sparse],
    new: usize,
) -> Result<bool, Overflow> {
    for (j, column) in columns.iter().enumerate().skip(new) {
        core.push(order, j as u32, column)?;
    }
    core.reduce(order)
}

/// The elimination: with 32 bits as long as they suffice, else with 128 bits from the start.
enum Width {
    Narrow(Core<i32>),
    Wide(Core<i128>),
}

/// A system `A x = rhs` that gets new rows and columns, with its elimination.  Panics if a number
/// of the elimination exceeds 128 bits.
pub struct Growing {
    /// For each row its place in the elimination, see [`Growing::add_row`].
    order: Vec<u32>,
    rhs: Sparse,
    columns: Vec<Sparse>,
    /// The number of entries of the columns.
    entries: usize,
    /// The number of columns that the elimination has.
    done: usize,
    elimination: Width,
}

impl Default for Growing {
    fn default() -> Growing {
        let elimination = Width::Narrow(Core::default());
        let (order, rhs, columns) = (Vec::new(), Sparse::new(), Vec::new());
        Growing { order, rhs, columns, entries: 0, done: 0, elimination }
    }
}

impl Growing {
    /// Adds a row and returns its number.  The rows are eliminated by increasing `order`, those
    /// with the same `order` by their numbers.
    pub fn add_row(&mut self, order: u32) -> u32 {
        self.order.push(order);
        self.order.len() as u32 - 1
    }

    /// Sets the right side.  There must be no columns yet.
    pub fn set_right_side(&mut self, rhs: Sparse) {
        assert!(self.columns.is_empty(), "the right side comes before the columns");
        self.rhs = rhs;
        self.elimination = match Core::new(&self.order, &self.rhs) {
            Ok(core) => Width::Narrow(core),
            Err(Overflow) => Width::Wide(self.restart()),
        };
    }

    /// Adds a column; its rows must be there, each at most once.
    pub fn push(&mut self, column: Sparse) {
        debug_assert!(once(&column), "a row occurs twice in a column");
        self.entries += column.len();
        self.columns.push(column);
    }

    /// The columns.
    pub fn columns(&self) -> &[Sparse] {
        &self.columns
    }

    /// The number of columns.
    pub fn len(&self) -> usize {
        self.columns.len()
    }

    /// Whether there are no columns.
    pub fn is_empty(&self) -> bool {
        self.columns.is_empty()
    }

    /// The number of rows.
    pub fn rows(&self) -> usize {
        self.order.len()
    }

    /// The number of entries of the columns.
    pub fn entries(&self) -> usize {
        self.entries
    }

    /// The elimination without columns, with the wide integers.
    fn restart(&self) -> Core<i128> {
        checked(Core::new(&self.order, &self.rhs))
    }

    /// Eliminates the columns that were added since the last call and reduces the right side
    /// further.  Returns a solution, or `None` if there is none.
    pub fn solve(&mut self) -> Option<Sparse> {
        let new = std::mem::replace(&mut self.done, self.columns.len());
        let narrow = match &mut self.elimination {
            Width::Narrow(core) => grow(core, &self.order, &self.columns, new).ok(),
            Width::Wide(_) => None,
        };
        let solved = narrow.unwrap_or_else(|| self.grow_wide(new));
        let n = self.columns.len();
        let solution = match &self.elimination {
            _ if !solved => return None,
            Width::Narrow(core) => core.solution::<i64>(n).or_else(|_| core.solution::<i128>(n)),
            Width::Wide(core) => core.solution::<i128>(n),
        };
        Some(solution.unwrap_or_else(|_| self.solve_again()))
    }

    /// The elimination with the wide integers, from the column `new` on, or from the start if it
    /// was done with the narrow ones.  Returns whether nothing is left of the right side.
    fn grow_wide(&mut self, new: usize) -> bool {
        if let Width::Wide(core) = &mut self.elimination {
            return checked(grow(core, &self.order, &self.columns, new));
        }
        let mut core = self.restart();
        let solved = checked(grow(&mut core, &self.order, &self.columns, 0));
        self.elimination = Width::Wide(core);
        solved
    }

    /// A solution by [`solve_reduced`], for a system that has one.  The solution of the elimination
    /// can have entries that exceed 64 bits when a small one exists: the operations are not
    /// chosen to keep it small.
    fn solve_again(&self) -> Sparse {
        let sorted = |c: &Sparse| {
            let mut c = c.clone();
            c.sort_unstable();
            c
        };
        let columns: Vec<Sparse> = self.columns.iter().map(sorted).collect();
        trace::note(|| format!("solved again with all {} columns", columns.len()));
        // the right side has entries only in rows of the columns, since there is a solution
        solve_reduced(&columns, &self.rhs).expect("klrw_gen: the elimination found a solution")
    }

    /// Whether `x` is a solution; `false` also if a sum of the test exceeds 128 bits.
    pub fn solves(&self, x: &[(u32, i64)]) -> bool {
        let mut left = vec![0i128; self.order.len()];
        self.rhs.iter().for_each(|&(r, v)| left[r as usize] += v as i128);
        let mut exact = true;
        for &(j, v) in x {
            for &(r, w) in &self.columns[j as usize] {
                let (rest, over) = left[r as usize].overflowing_sub(v as i128 * w as i128);
                left[r as usize] = rest;
                exact &= !over;
            }
        }
        exact && left.iter().all(|&v| v == 0)
    }

    /// The rows in which something was left of the right side at the last [`Growing::solve`], in
    /// the order of the elimination; before the first one those of the right side.  The entries
    /// that are left cannot be reduced by the columns, one row after the other.
    pub fn rest(&self) -> Vec<u32> {
        match &self.elimination {
            Width::Narrow(core) => core.rest.iter().map(|e| e.0).collect(),
            Width::Wide(core) => core.rest.iter().map(|e| e.0).collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::solvable;

    #[test]
    fn same_answers_as_solve() {
        let mut seed = 3u64;
        let mut random = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        // the numbers of unsolvable and of solvable systems, of those solvable only after a
        // later round, and of those with a pivot that is not a unit
        let (mut count, mut late, mut pivots) = ([0, 0], 0, 0);
        for round in 0..4000 {
            let (rows, cols) = (1 + random(9) as u32, 1 + random(13) as usize);
            // entries that are not units, with common factors
            let entries = [0, 0, 0, 0, 0, 0, 1, -1, 2, -2, 3, 4, -6];
            let mut columns: Vec<Sparse> = Vec::new();
            for _ in 0..cols {
                let c = (0..rows).map(|r| (r, entries[random(13) as usize]));
                columns.push(c.filter(|e| e.1 != 0).collect());
            }
            let mut dense = vec![0; rows as usize];
            for c in &columns {
                let t = random(5) as i64 - 2;
                c.iter().for_each(|e| dense[e.0 as usize] += t * e.1);
            }
            if round % 2 == 1 {
                dense[random(rows as u64) as usize] += 1;
            }
            let rhs: Sparse = (0..rows).zip(dense).filter(|e| e.1 != 0).collect();
            let mut system = Growing::default();
            // half of the rows come later, with the first column that needs them
            (0..rows.div_ceil(2)).for_each(|_| {
                system.add_row(random(3) as u32);
            });
            if rhs.last().is_some_and(|e| e.0 >= rows.div_ceil(2)) {
                (rows.div_ceil(2)..rows).for_each(|_| {
                    system.add_row(random(3) as u32);
                });
            }
            system.set_right_side(rhs.clone());
            let mut failed = false;
            let mut at = 0;
            while at < cols {
                let end = cols.min(at + 1 + random(6) as usize);
                for c in &columns[at..end] {
                    while c.last().is_some_and(|e| e.0 as usize >= system.rows()) {
                        system.add_row(random(3) as u32);
                    }
                    system.push(c.clone());
                }
                at = end;
                // the two answers agree after every round
                let x = system.solve();
                assert_eq!(x.is_some(), solvable(&columns[..end], &rhs));
                if let Some(x) = &x {
                    assert!(system.solves(x));
                    assert!(system.rest().is_empty());
                    late += failed as usize;
                    failed = false;
                } else {
                    failed = true;
                    assert!(!system.rest().is_empty());
                }
                count[x.is_some() as usize] += 1;
            }
            if let Width::Narrow(core) = &system.elimination {
                pivots += core.pivots.iter().any(|p| p.1[0].1.abs() > 1) as usize;
            }
        }
        assert!(count[0] > 500 && count[1] > 500, "{count:?}");
        assert!(late > 300 && pivots > 300, "{late} {pivots}");
    }

    #[test]
    fn later_columns_and_wide_numbers() {
        // 2 x = 3, then 5 y with another column, by the Euclidean algorithm
        let mut system = Growing::default();
        system.add_row(0);
        system.set_right_side(vec![(0, 3)]);
        assert_eq!(system.rest(), [0]);
        system.push(vec![(0, 2)]);
        assert_eq!((system.solve(), system.rest()), (None, vec![0]));
        system.push(vec![(0, 5)]);
        let x = system.solve().unwrap();
        assert!(system.solves(&x));
        // numbers that need more than 32 and 64 bits on the way, and columns after that
        for bits in [20, 40] {
            let big = 1i64 << bits;
            let mut system = Growing::default();
            (0..3).for_each(|_| {
                system.add_row(0);
            });
            let rhs = vec![(0, big + 1), (1, big + 1), (2, 1)];
            system.set_right_side(rhs.clone());
            system.push(vec![(0, 1), (1, big)]);
            system.push(vec![(0, big), (1, 1)]);
            assert!(system.solve().is_none());
            assert!(matches!(system.elimination, Width::Wide(_)));
            system.push(vec![(2, 1)]);
            let expected = vec![(0, 1), (1, 1), (2, 1)];
            assert_eq!(system.solve(), Some(expected));
            assert_eq!((system.len(), system.rows(), system.entries()), (3, 3, 5));
        }
    }

    /// The system with the columns `e_0`, `2 e_(j-1) + e_j` for `j = 1..=n` and `e_n`, and the
    /// right side `e_n`.
    fn chain(n: u32) -> Growing {
        let mut system = Growing::default();
        (0..=n).for_each(|_| {
            system.add_row(0);
        });
        system.set_right_side(vec![(n, 1)]);
        system.push(vec![(0, 1)]);
        (1..=n).for_each(|j| system.push(vec![(j - 1, 2), (j, 1)]));
        system.push(vec![(n, 1)]);
        system
    }

    #[test]
    fn solutions_with_large_entries() {
        // the solution of the elimination has the entries `2^j`: beyond 64 bits it is replaced by
        // the reduced one
        for n in [20, 70, 100] {
            let mut system = chain(n);
            let x = system.solve().unwrap();
            assert!(system.solves(&x));
            assert_eq!(x == [(n + 1, 1)], n > 62, "{n}");
        }
    }

    #[test]
    fn systems_without_rows_or_solutions() {
        // no rows: the empty solution, with and without columns
        let mut system = Growing::default();
        system.set_right_side(Vec::new());
        assert_eq!(system.solve(), Some(Vec::new()));
        system.push(Vec::new());
        assert_eq!(system.solve(), Some(Vec::new()));
        // 6 x + 10 y = 1 has a rational solution only; with 15 z it has an integer one
        let mut system = Growing::default();
        system.add_row(0);
        system.set_right_side(vec![(0, 1)]);
        system.push(vec![(0, 6)]);
        system.push(vec![(0, 10)]);
        assert_eq!((system.solve(), system.rest()), (None, vec![0]));
        // the same column again and a zero column change nothing
        system.push(vec![(0, 6)]);
        system.push(Vec::new());
        assert_eq!(system.solve(), None);
        system.push(vec![(0, 15)]);
        let x = system.solve().unwrap();
        assert!(system.solves(&x) && !system.solves(&[(0, 1)]));
    }
}
