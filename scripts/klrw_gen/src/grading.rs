//! The multigrading of the KLRW algebra with all three scalings.

use crate::dynkin::MinusculeWeight;
use crate::types::{Op, OpKind, Strand, MAX_STRANDS};
use smallvec::SmallVec;
use std::fmt;
use std::ops::{Add, AddAssign, Neg, Sub, SubAssign};

/// The largest number of entries of a multidegree.
const SIZE: usize = 32;

/// A multidegree: an integer vector.  Its entries are those of the Python tuple, in the order of
/// `Multigrading.keys`; the entries from `Multigrading::size` on are 0.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Deg([i16; SIZE]);

impl Deg {
    /// The degree 0.
    pub const ZERO: Deg = Deg([0; SIZE]);

    /// The degree with the given entries.  Panics if there are more than 32.
    pub fn from_slice(v: &[i16]) -> Deg {
        let mut out = Deg::ZERO;
        out.0[..v.len()].copy_from_slice(v);
        out
    }

    /// All entries, including the zeros after the end.
    pub fn as_slice(&self) -> &[i16] {
        &self.0
    }
}

impl std::ops::Index<usize> for Deg {
    type Output = i16;
    fn index(&self, i: usize) -> &i16 {
        &self.0[i]
    }
}

impl std::ops::IndexMut<usize> for Deg {
    fn index_mut(&mut self, i: usize) -> &mut i16 {
        &mut self.0[i]
    }
}

impl AddAssign for Deg {
    fn add_assign(&mut self, other: Deg) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a += b;
        }
    }
}

impl SubAssign for Deg {
    fn sub_assign(&mut self, other: Deg) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a -= b;
        }
    }
}

impl Add for Deg {
    type Output = Deg;
    /// `vadd` in Python.
    fn add(mut self, other: Deg) -> Deg {
        self += other;
        self
    }
}

impl Sub for Deg {
    type Output = Deg;
    /// `vsub` in Python.
    fn sub(mut self, other: Deg) -> Deg {
        self -= other;
        self
    }
}

impl Neg for Deg {
    type Output = Deg;
    fn neg(self) -> Deg {
        Deg::ZERO - self
    }
}

impl fmt::Debug for Deg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = self.0.iter().rposition(|&v| v != 0).map_or(0, |i| i + 1);
        f.debug_list().entries(&self.0[..n]).finish()
    }
}

/// An entry `(p, q, degree)` of [`Multigrading::pair_table`]: the nonzero entries
/// `(index, value)` of the degree of the crossing of the strands at `p < q`.
pub type PairEntry = (usize, usize, SmallVec<[(usize, i16); 2]>);

/// The multigrading; `Multigrading` in Python.  With `n` the rank, the entries of a degree are
/// `q`, `sigma_1..sigma_n`, `delta_1..delta_n`, `epsilon_e` for the sorted edges `e`, and
/// `epsilon_(c, W)` for the sorted colours `c` that label a red strand.
#[derive(Clone, Debug)]
pub struct Multigrading {
    rank: usize,
    red_labels: Vec<u8>,
    edges: Vec<(u8, u8)>,
    framed: Vec<u8>,
    size: usize,
}

impl Multigrading {
    /// The multigrading for the given red labels (one fundamental weight for each red strand).
    /// Panics if a degree has more than 32 entries; two red labels are possible up to
    /// [`MAX_RANK`](crate::dynkin::MAX_RANK).
    pub fn new(wt: &MinusculeWeight, red_labels: &[u8]) -> Multigrading {
        let rank = wt.diagram.rank;
        let mut framed = red_labels.to_vec();
        framed.sort_unstable();
        framed.dedup();
        let edges = wt.diagram.edges.clone();
        let size = 1 + 2 * rank + edges.len() + framed.len();
        assert!(size <= SIZE, "a multidegree with more than {SIZE} entries");
        Multigrading { rank, red_labels: red_labels.to_vec(), edges, framed, size }
    }

    /// The number of entries of a degree.
    pub fn size(&self) -> usize {
        self.size
    }

    /// The fundamental weights that label the red strands.
    pub fn red_labels(&self) -> &[u8] {
        &self.red_labels
    }

    /// The index of `sigma_c`, the key `('s', c)`.
    fn sigma(&self, c: u8) -> usize {
        c as usize
    }

    /// The index of `delta_c`, the key `('d', c)`.
    fn delta(&self, c: u8) -> usize {
        self.rank + c as usize
    }

    /// The index of `epsilon` for the edge of two adjacent colours, the key `('e', (a, b))`;
    /// `None` if they are not adjacent.
    fn edge(&self, a: u8, b: u8) -> Option<usize> {
        let e = (a.min(b), a.max(b));
        self.edges.iter().position(|&f| f == e).map(|i| 1 + 2 * self.rank + i)
    }

    /// The index of `epsilon` for a colour that labels a red strand, the key `('w', c)`.
    fn frame(&self, c: u8) -> Option<usize> {
        let first = 1 + 2 * self.rank + self.edges.len();
        self.framed.iter().position(|&f| f == c).map(|i| first + i)
    }

    /// The nonzero entries `(index, value)` of the degree of the crossing of two strands,
    /// sorted by the index.
    fn cross_entries(&self, a: Strand, b: Strand) -> SmallVec<[(usize, i16); 2]> {
        let ix = match (a, b) {
            (Strand::Black(a), Strand::Black(b)) if a == b => {
                return SmallVec::from_buf([(0, -2), (self.sigma(a), 1)]);
            }
            (Strand::Black(a), Strand::Black(b)) => self.edge(a, b),
            (Strand::Red(m), Strand::Black(c)) | (Strand::Black(c), Strand::Red(m)) => {
                (self.red_labels[m as usize] == c).then(|| self.frame(c)).flatten()
            }
            (Strand::Red(_), Strand::Red(_)) => None,
        };
        match ix {
            Some(i) => SmallVec::from_buf([(0, 1), (i, 1)]),
            None => SmallVec::new(),
        }
    }

    /// The degree of the crossing of two strands; `Multigrading.cross` in Python.
    pub fn cross(&self, a: Strand, b: Strand) -> Deg {
        let mut out = Deg::ZERO;
        for (i, x) in self.cross_entries(a, b) {
            out[i] = x;
        }
        out
    }

    /// The degree of a word from `src`; `Multigrading.ops` in Python.  As there, a crossing of
    /// two red strands has the degree 0 and does not change the state.  Panics for a dot on a
    /// red strand, which has no degree.
    pub fn ops(&self, src: &[Strand], word: &[Op]) -> Deg {
        let mut st: SmallVec<[Strand; MAX_STRANDS]> = SmallVec::from_slice(src);
        let mut out = Deg::ZERO;
        for op in word {
            match op.kind() {
                OpKind::Dot(p) => match st[p] {
                    Strand::Black(c) => {
                        out[0] += 2;
                        out[self.delta(c)] += 1;
                    }
                    Strand::Red(_) => panic!("the degree of a dot on a red strand"),
                },
                OpKind::Cross(k) => {
                    let (a, b) = (st[k], st[k + 1]);
                    for (i, x) in self.cross_entries(a, b) {
                        out[i] += x;
                    }
                    if !(a.is_red() && b.is_red()) {
                        st.swap(k, k + 1);
                    }
                }
            }
        }
        out
    }

    /// The pairs of positions `p < q` of a state whose crossing has a nonzero degree, with that
    /// degree; `Multigrading.pair_table` in Python.
    pub fn pair_table(&self, st: &[Strand]) -> Vec<PairEntry> {
        let mut out = Vec::new();
        for p in 0..st.len() {
            for q in p + 1..st.len() {
                let entries = self.cross_entries(st[p], st[q]);
                if !entries.is_empty() {
                    out.push((p, q, entries));
                }
            }
        }
        out
    }

    /// Twice the difference of the two sides of the one linear condition for the degrees of
    /// parameter monomials: `2 sigma - 2 delta - epsilon`, each summed over its entries, plus
    /// `q`.  It is 0 for every dot, crossing and parameter.
    pub(crate) fn defect(&self, deg: &Deg) -> i32 {
        let sum = |r: std::ops::Range<usize>| deg.0[r].iter().map(|&v| v as i32).sum::<i32>();
        let n = self.rank;
        deg[0] as i32 + 2 * sum(1..n + 1) - 2 * sum(n + 1..2 * n + 1) - sum(2 * n + 1..self.size)
    }

    /// A representative of the degree up to Laurent monomials in the parameters: two degrees have
    /// the same one exactly when their difference satisfies [`Multigrading::monomial_exists`].
    pub fn class(&self, deg: &Deg) -> Deg {
        let mut out = Deg::ZERO;
        out[0] = deg[0];
        let mut sum = self.defect(deg) - deg[0] as i32;
        for i in 2 * self.rank + 1..self.size {
            out[i] = deg[i] & 1;
            sum += out[i] as i32;
        }
        out[1] = (sum / 2) as i16;
        out
    }

    /// Whether the entries for the edges and for the red strands are even in `a - b`.
    pub(crate) fn even_difference(&self, a: &Deg, b: &Deg) -> bool {
        (2 * self.rank + 1..self.size).all(|i| (a[i] ^ b[i]) & 1 == 0)
    }

    /// Whether a Laurent monomial in the parameters `r_c`, `t_(c c')`, `u_c` has this degree:
    /// true exactly when `Multigrading.monomial` in Python returns a tuple.
    ///
    /// Python eliminates the leaves of the diagram one by one.  The condition that is left at
    /// the last vertex is, since the diagram is a tree, the sum of all of them:
    /// `sigma - delta - (epsilon of the edges and the red strands) / 2 = 0`.
    pub fn monomial_exists(&self, deg: &Deg) -> bool {
        deg[0] == 0 && self.even_difference(deg, &Deg::ZERO) && self.defect(deg) == 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn degrees() {
        let wt = MinusculeWeight::new('A', 3, 2).unwrap();
        let grad = Multigrading::new(&wt, &[2, 2]);
        assert_eq!(grad.size(), 10);
        let (a, b, r) = (Strand::Black(1), Strand::Black(2), Strand::Red(1));
        assert_eq!(grad.cross(a, a), Deg::from_slice(&[-2, 1]));
        assert_eq!(grad.cross(b, a), Deg::from_slice(&[1, 0, 0, 0, 0, 0, 0, 1]));
        assert_eq!(grad.cross(r, b), Deg::from_slice(&[1, 0, 0, 0, 0, 0, 0, 0, 0, 1]));
        assert_eq!(grad.cross(r, a), Deg::ZERO);
        assert_eq!(
            grad.ops(&[a, b], &[Op::cross(0), Op::dot(0)]),
            Deg::from_slice(&[3, 0, 0, 0, 0, 1, 0, 1])
        );
        // `r_1` has the degree `sigma_1 + delta_1`, `t_(1 2)` has `2 epsilon - delta_1`
        assert!(grad.monomial_exists(&Deg::from_slice(&[0, 1, 0, 0, 1])));
        assert!(grad.monomial_exists(&Deg::from_slice(&[0, 0, 0, 0, -1, 0, 0, 2])));
        assert!(!grad.monomial_exists(&Deg::from_slice(&[0, 1])));
        assert!(!grad.monomial_exists(&Deg::from_slice(&[0, 0, 0, 0, 0, 0, 0, 1, 1])));
        // the class of a degree
        let degrees = [&[0, 1, 0, 0, 1][..], &[0, 1], &[2, 0, 1, 0, 0, 0, 1, 3, 1], &[2, 1, 0, 0]];
        for (a, b) in degrees.iter().flat_map(|a| degrees.iter().map(move |b| (a, b))) {
            let (a, b) = (Deg::from_slice(a), Deg::from_slice(b));
            assert_eq!(grad.class(&a) == grad.class(&b), grad.monomial_exists(&(a - b)));
            assert!(grad.monomial_exists(&(a - grad.class(&a))));
        }
    }
}
