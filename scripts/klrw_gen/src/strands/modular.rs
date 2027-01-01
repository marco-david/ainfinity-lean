//! Coefficients modulo a prime, and linear systems over this field.
//!
//! The numbers of the resolutions are integers, or fractions with small denominators in large
//! cases.  They are computed modulo one prime and read off with [`fraction`].

use crate::algebra::residue;
use rustc_hash::FxHashMap;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

/// The prime, `2^31 - 1`.
pub const PRIME: i64 = (1 << 31) - 1;

/// The product of two representatives of least absolute value.
#[inline]
pub fn times(a: i64, b: i64) -> i64 {
    residue(a * b, PRIME)
}

/// The sum of two representatives of least absolute value.
#[inline]
pub fn plus(a: i64, b: i64) -> i64 {
    residue(a + b, PRIME)
}

/// The inverse of a representative that is not 0.
pub fn inverse(a: i64) -> i64 {
    assert!(a % PRIME != 0, "0 has no inverse");
    let (mut r, mut s, mut x, mut y) = (a.rem_euclid(PRIME), PRIME, 1i64, 0i64);
    while s != 0 {
        let q = r / s;
        (r, s) = (s, r - q * s);
        (x, y) = (y, x - q * y);
    }
    residue(x, PRIME)
}

/// The fraction `n / d` with `|n|, d < 2^15` that the residue `a` represents, if there is one.  It
/// is unique.
pub fn fraction(a: i64) -> Option<(i64, i64)> {
    const BOUND: i64 = 1 << 15;
    let (mut r, mut s, mut x, mut y) = (PRIME, a.rem_euclid(PRIME), 0i64, 1i64);
    while s >= BOUND {
        let q = r / s;
        (r, s) = (s, r - q * s);
        (x, y) = (y, x - q * y);
    }
    (y != 0 && y.abs() < BOUND).then(|| if y < 0 { (-s, -y) } else { (s, y) })
}

/// A sparse vector: pairs of a row and a value.
pub type Vector = Vec<(u32, i64)>;

/// A column of the triangular form.
struct Pivot {
    /// The column after the multiples of the earlier ones are subtracted, with 1 at `row`.
    column: Vector,
    row: u32,
    /// The unknown of the column, and the factor that made the entry at `row` equal to 1.
    unknown: u32,
    scale: i64,
    /// The multiples of the earlier columns that were subtracted.
    subtracted: Vector,
}

/// A linear system to which unknowns are added one after the other, in triangular form.  An unknown
/// is used only if its column does not depend on the earlier ones, so the unknowns that should be
/// preferred come first.
#[derive(Default)]
pub struct Echelon {
    pivots: Vec<Pivot>,
    at: FxHashMap<u32, u32>,
    dense: Vec<i64>,
}

impl Echelon {
    /// The number of independent columns.
    pub fn rank(&self) -> usize {
        self.pivots.len()
    }

    /// Subtracts multiples of the columns from `v`, such that the rest is 0 at all their rows:
    /// the rest and the multiples.
    fn reduce(&mut self, v: &[(u32, i64)]) -> (Vector, Vector) {
        let (mut touched, mut multiples) = (Vec::new(), Vec::new());
        let mut heap = BinaryHeap::new();
        let mut add = |dense: &mut Vec<i64>, heap: &mut BinaryHeap<_>, row: u32, x: i64| {
            if dense.len() <= row as usize {
                dense.resize(row as usize + 1, 0);
            }
            let old = dense[row as usize];
            if old == 0 {
                touched.push(row);
                if let Some(&i) = self.at.get(&row) {
                    heap.push(Reverse(i));
                }
            }
            dense[row as usize] = plus(old, x);
        };
        for &(row, x) in v {
            add(&mut self.dense, &mut heap, row, x);
        }
        while let Some(Reverse(i)) = heap.pop() {
            let pivot = &self.pivots[i as usize];
            let c = self.dense[pivot.row as usize];
            if c != 0 {
                multiples.push((i, c));
                for &(row, x) in &pivot.column {
                    add(&mut self.dense, &mut heap, row, times(-c, x));
                }
            }
        }
        let mut rest = Vec::new();
        for row in touched {
            let x = std::mem::take(&mut self.dense[row as usize]);
            if x != 0 {
                rest.push((row, x));
            }
        }
        (rest, multiples)
    }

    /// Adds the unknown `unknown` with the given column.
    pub fn push(&mut self, unknown: u32, column: &[(u32, i64)]) {
        let (mut column, subtracted) = self.reduce(column);
        // a pivot that is a unit of the integers keeps the numbers small
        let Some(&(row, x)) = column.iter().min_by_key(|e| (e.1.abs(), e.0)) else { return };
        let scale = inverse(x);
        column.iter_mut().for_each(|e| e.1 = times(e.1, scale));
        self.at.insert(row, self.pivots.len() as u32);
        self.pivots.push(Pivot { column, row, unknown, scale, subtracted });
    }

    /// The values of the unknowns for the right side `v`, or `None` if there is no solution.
    pub fn solve(&mut self, v: &[(u32, i64)]) -> Option<Vector> {
        let (rest, multiples) = self.reduce(v);
        if !rest.is_empty() {
            return None;
        }
        let mut left: BTreeMap<u32, i64> = multiples.into_iter().collect();
        let mut out = Vector::new();
        while let Some((i, c)) = left.pop_last() {
            let pivot = &self.pivots[i as usize];
            let c = times(c, pivot.scale);
            if c != 0 {
                out.push((pivot.unknown, c));
                for &(j, x) in &pivot.subtracted {
                    let y = left.entry(j).or_default();
                    *y = plus(*y, times(-c, x));
                }
            }
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractions() {
        for (n, d) in [(1, 1), (-1, 2), (3, 7), (-32000, 32001), (0, 1)] {
            assert_eq!(fraction(times(n, inverse(d))), Some((n, d)));
        }
        assert_eq!(fraction(40_000 * 40_000), None);
    }

    #[test]
    fn solutions() {
        let columns: [&[(u32, i64)]; 4] =
            [&[(0, 1), (1, 1)], &[(1, 1), (2, 1)], &[(0, 1), (2, -1)], &[(2, 2), (3, 1)]];
        let mut e = Echelon::default();
        columns.iter().enumerate().for_each(|(i, c)| e.push(i as u32, c));
        assert_eq!(e.rank(), 3);
        let solution = e.solve(&[(0, 1), (2, 1), (3, 1)]).unwrap();
        let mut sum: BTreeMap<u32, i64> = BTreeMap::new();
        for (i, c) in solution {
            for &(row, x) in columns[i as usize] {
                let y = sum.entry(row).or_default();
                *y = plus(*y, times(c, x));
            }
        }
        sum.retain(|_, x| *x != 0);
        assert_eq!(sum.into_iter().collect::<Vec<_>>(), [(0, 1), (2, 1), (3, 1)]);
        assert!(e.solve(&[(0, 1)]).is_none());
    }
}
