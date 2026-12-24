//! The cube of a standard module: the mirror images of the cubes of the two blocks of a state,
//! and their product; port of `mirror_state`, `mirror_word`, `block_cube`, `reflect` and
//! `product_cube` of `scripts/klrw_cube.py`.

use crate::algebra::Algebra;
use crate::blockcube::{BlockCube, Side};
use crate::dynkin::MinusculeWeight;
use crate::grading::{Deg, Multigrading};
use crate::types::{Elt, Op, OpKind, Row, RowElt, State, Strand, Word};
use smallvec::SmallVec;
use std::collections::BTreeMap;

/// The state read from the right, with the two red strands exchanged; `mirror_state` in Python.
pub fn mirror_state(st: &[Strand]) -> State {
    let mirror = |s: &Strand| match *s {
        Strand::Red(m) => Strand::Red(1 - m),
        black => black,
    };
    st.iter().rev().map(mirror).collect()
}

/// The reflection of a word from `st`, and its sign: `(-1)^n` for `n` crossings of two black
/// strands of the same colour; `mirror_word` in Python.
pub fn mirror_word(st: &[Strand], word: impl IntoIterator<Item = Op>) -> (Word, i64) {
    let (n, mut sign, mut cur, mut out) = (st.len(), 1, st.to_vec(), Word::new());
    for op in word {
        match op.kind() {
            OpKind::Dot(p) => out.push(Op::dot(n - 1 - p)),
            OpKind::Cross(k) => {
                if !cur[k].is_red() && cur[k] == cur[k + 1] {
                    sign = -sign;
                }
                cur.swap(k, k + 1);
                out.push(Op::cross(n - 2 - k));
            }
        }
    }
    (out, sign)
}

/// The rank of the vertex with the least significant digit of `rank` cleared; `leading_target`
/// in Python.
pub fn leading_target(rank: u32) -> u32 {
    rank & rank.wrapping_sub(1)
}

/// The cube of one block of a state, with the strands of the other block not moved, reflected and
/// with leading coefficients 1: `reflect(block_cube(...))` in Python.  The summands are numbered
/// by their ranks in the iterated cone.
pub struct ReflectedBlock {
    /// The states of the summands, with the red labels `[wt.dual, wt.k]`.
    pub states: Vec<State>,
    /// The multidegrees of the summands.
    pub shifts: Vec<Deg>,
    /// The components, by the source.
    pub rows: Vec<Row>,
    /// The sources of the components into each summand.
    pub sources: Vec<Vec<u32>>,
}

impl ReflectedBlock {
    /// The reflection of the cube of the block `side` of the state with the colours `left`,
    /// `right`.  An error if a leading component is not a diagram with the coefficient 1 or -1, or
    /// a component does not lower the rank, or, with `check`, if the differential does not
    /// square to zero.
    pub fn new(
        wt: &MinusculeWeight,
        cube: &BlockCube,
        side: Side,
        left: &[u8],
        right: &[u8],
        check: bool,
    ) -> Result<ReflectedBlock, String> {
        let blacks =
            |colours: &[u8]| -> State { colours.iter().map(|&c| Strand::Black(c)).collect() };
        // the state with the strands of the other block, and the number of them on the left
        let full = |r: u32| -> State {
            let mut st = cube.state(r);
            match side {
                Side::Left => {
                    let last = st.pop().expect("a red strand");
                    st.extend(blacks(right));
                    st.push(last);
                    st
                }
                Side::Right => blacks(left).into_iter().rev().chain(st).collect(),
            }
        };
        let before = if side == Side::Right { left.len() } else { 0 };
        let count = cube.vertices();
        let mut alg = Algebra::new(&wt.diagram, &[wt.dual, wt.k]);
        let (mut states, mut shifts) = (Vec::new(), Vec::new());
        let mut comps: Vec<Vec<(u32, Elt)>> = Vec::new();
        let mut eps: Vec<i64> = Vec::new();
        for r in 0..count {
            let st = full(r);
            let mirrored = mirror_state(&st);
            let mut row = Vec::new();
            for (t, x, by) in cube.outgoing(r) {
                let y: Vec<(Word, i64)> = x
                    .iter()
                    .map(|(w, c)| {
                        let (w, sign) = mirror_word(&st, w.iter().map(|o| o.moved(by + before)));
                        (w, sign * c)
                    })
                    .collect();
                let y = alg.element(&mirrored, y.iter().map(|(w, c)| (w.as_slice(), *c)));
                if !y.is_empty() {
                    row.push((t, y));
                }
            }
            if row.iter().any(|c| c.0 >= r) {
                return Err("the differential does not lower the rank".into());
            }
            eps.push(if r == 0 {
                1
            } else {
                let lead = row.iter().find(|c| c.0 == leading_target(r)).map(|c| c.1.terms());
                match lead {
                    Some([(_, c)]) if c.abs() == 1 => eps[leading_target(r) as usize] * c,
                    _ => {
                        return Err(format!(
                            "the leading component of the vertex {r} is not a diagram"
                        ))
                    }
                }
            });
            for (t, x) in &mut row {
                x.scale(eps[r as usize] * eps[*t as usize]);
            }
            states.push(mirrored);
            shifts.push(cube.shift(r));
            comps.push(row);
        }
        let rows: Vec<Row> = comps.into_iter().map(Row::new).collect();
        let mut sources = vec![Vec::new(); count as usize];
        for (r, row) in rows.iter().enumerate() {
            row.iter().for_each(|(t, _)| sources[t as usize].push(r as u32));
        }
        let out = ReflectedBlock { states, shifts, rows, sources };
        if check && !out.squares_to_zero(&mut alg) {
            return Err("the reflected differential does not square to zero".into());
        }
        Ok(out)
    }

    /// The number of summands.
    pub fn len(&self) -> usize {
        self.states.len()
    }

    /// The number of components.
    pub fn components(&self) -> usize {
        self.rows.iter().map(|r| r.count()).sum()
    }

    /// Whether there are no summands; this is never the case.
    pub fn is_empty(&self) -> bool {
        self.states.is_empty()
    }

    fn squares_to_zero(&self, alg: &mut Algebra) -> bool {
        self.rows.iter().zip(&self.states).all(|(row, st)| {
            let mut acc: BTreeMap<u32, Elt> = BTreeMap::new();
            for (b, x) in row.iter() {
                let first = alg.first_factor(st, x.iter(), 0);
                for (c, y) in self.rows[b as usize].iter() {
                    acc.entry(c).or_default().absorb(alg.times(&first, y.iter(), 0), 1);
                }
            }
            acc.values().all(|x| x.is_empty())
        })
    }
}

/// A state in a compact form.
pub type ShortState = SmallVec<[Strand; 24]>;

/// The product of the cubes of the two blocks of a state; `product_cube` in Python.  The summand
/// `i * n + j` belongs to the summands `i` of the last block and `j` of the first block, which
/// has `n` summands; the components of the last block have the sign of the degree of `j`.  The
/// components are not stored.
pub struct ProductCube {
    /// The cube of the block of the second red strand (the colours `left`).
    pub last: ReflectedBlock,
    /// The cube of the block of the first red strand (the colours `right`).
    pub first: ReflectedBlock,
    /// The number of strands of the first block with its red strand.
    cut: usize,
}

impl ProductCube {
    /// The product; both tables must be cubes of the state with the colours `left`, `right`,
    /// and `right` is the number of colours in `right`.
    pub fn new(last: ReflectedBlock, first: ReflectedBlock, right: usize) -> ProductCube {
        ProductCube { last, first, cut: 1 + right }
    }

    /// The number of summands.
    pub fn len(&self) -> usize {
        self.last.len() * self.first.len()
    }

    /// Whether there are no summands; this is never the case.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn split(&self, a: usize) -> (usize, usize) {
        (a / self.first.len(), a % self.first.len())
    }

    /// The state of a summand.
    pub fn state(&self, a: usize) -> ShortState {
        let (i, j) = self.split(a);
        let mut st = ShortState::from_slice(&self.first.states[j][..self.cut]);
        st.extend_from_slice(&self.last.states[i][self.cut..]);
        st
    }

    /// The homological degree of a summand: the number of bound strands.
    pub fn h(&self, a: usize) -> u32 {
        // both numbers of summands are powers of 2
        a.count_ones()
    }

    /// The multidegree of a summand.
    pub fn shift(&self, a: usize) -> Deg {
        let (i, j) = self.split(a);
        self.last.shifts[i] + self.first.shifts[j]
    }

    /// The components from a summand, by increasing target: the target, the element and a sign.
    pub fn outgoing(&self, a: usize) -> impl Iterator<Item = (usize, RowElt<'_>, i64)> + '_ {
        let (n, (i, j)) = (self.first.len(), self.split(a));
        let sign = if j.count_ones() % 2 == 1 { -1 } else { 1 };
        let last = self.last.rows[i].iter().map(move |(t, x)| (t as usize * n + j, x, sign));
        last.chain(self.first.rows[j].iter().map(move |(t, x)| (i * n + t as usize, x, 1)))
    }

    /// The sources of the components into a summand.
    pub fn incoming(&self, b: usize) -> impl Iterator<Item = usize> + '_ {
        let (n, (i, j)) = (self.first.len(), self.split(b));
        let last = self.last.sources[i].iter().map(move |&s| s as usize * n + j);
        last.chain(self.first.sources[j].iter().map(move |&s| i * n + s as usize))
    }
}

/// Computes the two reflected blocks of the state with the colours `left`, `right` and their
/// product; the tables of the blocks are taken from or added to `tables`.  `grad` is the
/// multigrading for the red labels `[wt.k, wt.dual]`.
pub fn product_cube(
    wt: &MinusculeWeight,
    grad: &Multigrading,
    (left, right): (&[u8], &[u8]),
    tables: &mut crate::blockcube::Tables,
    run: &crate::blockcube::Run,
    stat: &mut crate::blockcube::BlockStat,
) -> Result<ProductCube, String> {
    let mut block = |side: Side, word: &[u8]| {
        let (cube, new) =
            BlockCube::new(wt, grad, side, word, tables, run).map_err(|e| e.to_string())?;
        stat.add(&new);
        ReflectedBlock::new(wt, &cube, side, left, right, true)
    };
    let last = block(Side::Left, left)?;
    let first = block(Side::Right, right)?;
    Ok(ProductCube::new(last, first, right.len()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use Strand::{Black as B, Red as R};

    #[test]
    fn mirror_images() {
        let st = [R(0), B(1), B(1), B(2), R(1)];
        assert_eq!(mirror_state(&st), [R(0), B(2), B(1), B(1), R(1)]);
        let word = [Op::dot(1), Op::cross(1), Op::cross(0), Op::cross(2)];
        let (image, sign) = mirror_word(&st, word);
        assert_eq!(image.as_slice(), [Op::dot(3), Op::cross(2), Op::cross(3), Op::cross(1)]);
        assert_eq!(sign, -1);
        assert_eq!(leading_target(0b1010), 0b1000);
    }
}
