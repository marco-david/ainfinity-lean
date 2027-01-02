//! Complexes of numbers, split into their homology and pairs of summands that cancel.

use super::modular::{inverse, plus, times};
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Reverse;

/// A sparse row of numbers, modulo the prime.
pub type Numbers = Vec<(u32, i64)>;

/// A contraction of a complex with the differential `d`: numbers with `i ; p = 1`, `i ; d = 0`,
/// `d ; p = 0` and `1 - p ; i = d ; h + h ; d`, and `h ; h`, `i ; h` and `h ; p` are 0.
///
/// The summands are of three sorts: pairs of a *source* and a *target*, the summand below it, such
/// that `d` is invertible from the sources to the targets, and the others, which are *kept*.
#[derive(Default)]
pub struct Contraction {
    /// The sources.
    pub sources: Vec<u32>,
    /// The rows of the inclusion `i` of the homology, for the kept summands.
    pub i: Vec<(u32, Numbers)>,
    /// The rows of the projection `p` for the targets.  For a kept summand it is the identity, and
    /// for a source 0.
    pub p: Vec<(u32, Numbers)>,
    /// The rows of the homotopy `h`, for the targets; all others are 0.
    pub h: Vec<(u32, Numbers)>,
}

/// The matrix of the differential in one degree, with the operations that were done on its rows.
struct Matrix {
    /// Every row has the `n` entries of the matrix and then those of the operations.
    rows: Vec<Vec<i64>>,
    n: usize,
    /// The pivots: a row and a column.
    pivots: Vec<(usize, usize)>,
}

impl Matrix {
    /// Makes the column `j` 0 but for the entry 1 in the row `r`.
    fn eliminate(&mut self, r: usize, j: usize) {
        let mut pivot = std::mem::take(&mut self.rows[r]);
        let scale = inverse(pivot[j]);
        pivot.iter_mut().filter(|x| **x != 0).for_each(|x| *x = times(*x, scale));
        for row in self.rows.iter_mut().filter(|row| row.get(j).is_some_and(|&x| x != 0)) {
            let c = -row[j];
            let entries = row.iter_mut().zip(&pivot).filter(|x| *x.1 != 0);
            entries.for_each(|(x, &y)| *x = plus(*x, times(c, y)));
        }
        self.rows[r] = pivot;
        self.pivots.push((r, j));
    }

    /// Eliminates until no pivot is left: first a small number, then one that changes few entries,
    /// then one with a large `size`.
    fn reduce(&mut self, size: impl Fn(usize, usize) -> usize) {
        let mut free: Vec<usize> = (0..self.rows.len()).collect();
        loop {
            let in_row = |r: usize| self.rows[r][..self.n].iter().filter(|x| **x != 0).count();
            let in_row: Vec<usize> = free.iter().map(|&r| in_row(r)).collect();
            let mut in_column = vec![0; self.n];
            for row in &self.rows {
                in_column.iter_mut().zip(row).for_each(|(n, &x)| *n += usize::from(x != 0));
            }
            let entries = free.iter().zip(&in_row).flat_map(|(&r, &n)| {
                self.rows[r][..self.n].iter().enumerate().map(move |(j, &x)| (r, j, x, n))
            });
            let best = entries.filter(|x| x.2 != 0).min_by_key(|&(r, j, x, n)| {
                (x.abs(), (n - 1) * (in_column[j] - 1), Reverse(size(r, j)), r, j)
            });
            let Some((r, j, ..)) = best else { return };
            self.eliminate(r, j);
            free.retain(|&other| other != r);
        }
    }

    /// The operations in the row `r`, with the names of the rows.
    fn operations(&self, r: usize, names: &[u32]) -> Numbers {
        let list = names.iter().zip(&self.rows[r][self.n..]);
        list.filter(|x| *x.1 != 0).map(|(&a, &c)| (a, c)).collect()
    }
}

/// A contraction of the complex with the given summands for every degree, the lowest first, and the
/// rows `d` of the differential.  Of two summands the one with the larger `size` is rather removed.
pub fn contract(
    degrees: &[(u32, Vec<u32>)],
    d: impl Fn(u32) -> Numbers,
    size: impl Fn(u32) -> usize,
) -> Contraction {
    let mut out = Contraction::default();
    // the summands of the degree below that are not sources, with their rows of `i`
    let (mut before, mut below): (u32, Vec<(u32, Numbers)>) = (0, Vec::new());
    for (h, names) in degrees {
        if before + 1 != *h {
            out.i.append(&mut below);
        }
        before = *h;
        let columns: Vec<u32> = below.iter().map(|x| x.0).collect();
        let place: FxHashMap<u32, usize> =
            columns.iter().enumerate().map(|(j, &b)| (b, j)).collect();
        let n = columns.len();
        let row = |(r, &a): (usize, &u32)| {
            let mut row = vec![0; n + names.len()];
            row[n + r] = 1;
            for (b, c) in d(a) {
                // the components to the sources below follow from the others
                place.get(&b).into_iter().for_each(|&j| row[j] = c);
            }
            row
        };
        let rows = names.iter().enumerate().map(row).collect();
        let mut matrix = Matrix { rows, n, pivots: Vec::new() };
        matrix.reduce(|r, j| size(names[r]) + size(columns[j]));
        let targets: FxHashSet<usize> = matrix.pivots.iter().map(|x| x.1).collect();
        let sources: FxHashSet<usize> = matrix.pivots.iter().map(|x| x.0).collect();
        for &(r, j) in &matrix.pivots {
            let others = (0..n).filter(|l| !targets.contains(l) && matrix.rows[r][*l] != 0);
            let p = others.map(|l| (columns[l], -matrix.rows[r][l])).collect();
            out.p.push((columns[j], p));
            out.h.push((columns[j], matrix.operations(r, names)));
            out.sources.push(names[r]);
        }
        let kept = below.drain(..).enumerate().filter(|(j, _)| !targets.contains(j));
        out.i.extend(kept.map(|x| x.1));
        let others = (0..names.len()).filter(|r| !sources.contains(r));
        below = others.map(|r| (names[r], matrix.operations(r, names))).collect();
    }
    out.i.append(&mut below);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    type Rows = BTreeMap<u32, BTreeMap<u32, i64>>;

    fn rows(list: &[(u32, Numbers)]) -> Rows {
        list.iter().map(|(a, row)| (*a, row.iter().copied().collect())).collect()
    }

    /// The sum of the products `x ; y` with signs, without zeros.
    fn sum(products: &[(&Rows, &Rows, i64)]) -> Rows {
        let mut out = Rows::new();
        for (x, y, sign) in products {
            for (&a, row) in *x {
                for (b, c) in row {
                    for (&e, v) in y.get(b).into_iter().flatten() {
                        let entry = out.entry(a).or_default().entry(e).or_default();
                        *entry = plus(*entry, sign * times(*c, *v));
                    }
                }
            }
        }
        out.values_mut().for_each(|row| row.retain(|_, c| *c != 0));
        out.retain(|_, row| !row.is_empty());
        out
    }

    /// The identity of some summands.
    fn identity(list: impl IntoIterator<Item = u32>) -> Rows {
        list.into_iter().map(|a| (a, BTreeMap::from([(a, 1)]))).collect()
    }

    /// Checks all identities, and returns the kept summands.
    fn check(degrees: &[(u32, Vec<u32>)], d: &Rows) -> Vec<u32> {
        let row = |a: u32| d.get(&a).into_iter().flatten().map(|(&b, &c)| (b, c)).collect();
        let Contraction { sources, i, p, h } = contract(degrees, row, |a| a as usize % 3);
        let one = identity(degrees.iter().flat_map(|x| x.1.iter().copied()));
        let kept: Vec<u32> = i.iter().map(|x| x.0).collect();
        assert_eq!(kept.len() + 2 * sources.len(), one.len());
        let (i, mut p, h) = (rows(&i), rows(&p), rows(&h));
        p.extend(identity(kept.iter().copied()));
        assert!(sum(&[(d, d, 1)]).is_empty(), "the example is not a complex");
        assert_eq!(sum(&[(&i, &p, 1)]), identity(kept.iter().copied()));
        for (x, y) in [(&i, d), (d, &p), (&h, &h), (&i, &h), (&h, &p)] {
            assert!(sum(&[(x, y, 1)]).is_empty());
        }
        assert_eq!(sum(&[(&p, &i, 1), (d, &h, 1), (&h, d, 1)]), one);
        kept
    }

    /// The cochains of a simplex without some of its faces, and a complex with a gap.
    #[test]
    fn contractions() {
        // the faces of a simplex with 4 corners as sets, and the boundary with signs
        for without in [0, 15, 7] {
            let faces: Vec<u32> =
                (1..16).filter(|f| f & without != without || without == 0).collect();
            let degrees: Vec<(u32, Vec<u32>)> = (1..=4)
                .map(|n| (n, faces.iter().copied().filter(|f| f.count_ones() == n).collect()))
                .collect();
            let boundary = |f: u32| {
                let corners = (0..4).filter(move |c| f >> c & 1 == 1);
                corners
                    .enumerate()
                    .map(move |(n, c)| (f & !(1 << c), if n % 2 == 0 { 3 } else { -3 }))
            };
            let d =
                faces.iter().map(|&f| (f, boundary(f).filter(|x| x.0 != 0).collect())).collect();
            // a point for the full simplex, and a sphere without its interior
            assert_eq!(check(&degrees, &d).len(), if without == 15 { 2 } else { 1 });
        }
        let gap = [(0, vec![0, 1]), (1, vec![2]), (3, vec![3, 4])];
        let d = Rows::from([(2, BTreeMap::from([(0, 2), (1, 5)]))]);
        assert_eq!(check(&gap, &d).len(), 3);
    }
}
