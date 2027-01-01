//! Strands, states, operations, words and elements, ordered like the Python tuples.

use smallvec::SmallVec;
use std::fmt;
use std::io::{ErrorKind, Read, Write};

/// The largest number of strands of a state.
pub const MAX_STRANDS: usize = 32;

/// A strand of a state.  The order is that of the Python tuples `('b', c) < ('r', m)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Strand {
    /// A black strand with its colour (`1..=rank`), in Python `('b', c)`.
    Black(u8),
    /// The red strand with the given index into the red labels, in Python `('r', m)`.
    Red(u8),
}

impl Strand {
    /// Whether the strand is red.
    #[inline]
    pub fn is_red(self) -> bool {
        matches!(self, Strand::Red(_))
    }
}

/// A state: the strands from left to right (an idempotent of the KLRW algebra).
pub type State = Vec<Strand>;

/// What an [`Op`] is, for pattern matching.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpKind {
    /// The crossing of the positions `k` and `k + 1`, in Python `('c', k)`.
    Cross(usize),
    /// The dot on the position `p`, in Python `('d', p)`.
    Dot(usize),
}

/// A generator of the algebra, in one byte.  The order is that of the Python tuples: every
/// crossing is smaller than every dot, then by position.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Op(u8);

impl Op {
    /// The crossing of the positions `k`, `k + 1`.
    #[inline]
    pub fn cross(k: usize) -> Op {
        debug_assert!(k < 128);
        Op(k as u8)
    }

    /// The dot on the position `p`.
    #[inline]
    pub fn dot(p: usize) -> Op {
        debug_assert!(p < 128);
        Op(p as u8 | 128)
    }

    /// The operation as an enum.
    #[inline]
    pub fn kind(self) -> OpKind {
        if self.0 < 128 {
            OpKind::Cross(self.0 as usize)
        } else {
            OpKind::Dot((self.0 & 127) as usize)
        }
    }

    /// The position of the dot, or of the left strand of the crossing.
    #[inline]
    pub fn position(self) -> usize {
        (self.0 & 127) as usize
    }

    /// Whether the operation is a dot.
    #[inline]
    pub fn is_dot(self) -> bool {
        self.0 >= 128
    }

    /// The byte: `k` for a crossing, `128 + p` for a dot.
    #[inline]
    pub fn code(self) -> u8 {
        self.0
    }

    /// The operation with the given byte (inverse of [`Op::code`]).
    #[inline]
    pub fn from_code(code: u8) -> Op {
        Op(code)
    }

    /// The same generator with its position moved by `by` to the right, one operation of `moved`
    /// of `scripts/klrw_block_cube.py`.
    #[inline]
    pub fn moved(self, by: usize) -> Op {
        debug_assert!((self.0 & 127) as usize + by < 128);
        Op(self.0 + by as u8)
    }

    /// The same generator with its position moved by `by` to the left.  Panics if there is no
    /// such position.
    #[inline]
    pub fn moved_back(self, by: usize) -> Op {
        assert!((self.0 & 127) as usize >= by, "an operation on an idle strand");
        Op(self.0 - by as u8)
    }
}

impl fmt::Debug for Op {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind() {
            OpKind::Cross(k) => write!(f, "c{k}"),
            OpKind::Dot(p) => write!(f, "d{p}"),
        }
    }
}

/// A word of generators in time order.  Compared lexicographically, a proper prefix is smaller,
/// as for Python tuples.
pub type Word = SmallVec<[Op; 40]>;

/// An element of the algebra from a fixed source state: a finite map from words to nonzero
/// integers, in Python a dict `{word: int}`.  The terms are kept sorted by the word, so the
/// iteration order is that of `sorted` in Python and equality is equality of maps.
#[derive(Clone, PartialEq, Eq, Hash, Default)]
pub struct Elt(Vec<(Word, i64)>);

impl Elt {
    /// The element 0.
    pub fn new() -> Elt {
        Elt(Vec::new())
    }

    /// The sum of the given terms (in any order, with repetitions).
    pub fn from_terms(mut terms: Vec<(Word, i64)>) -> Elt {
        terms.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        terms.dedup_by(|later, kept| {
            let same = later.0 == kept.0;
            if same {
                kept.1 = add(kept.1, later.1);
            }
            same
        });
        terms.retain(|t| t.1 != 0);
        Elt(terms)
    }

    /// The number of terms.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the element is 0.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The terms, sorted by the word.
    pub fn terms(&self) -> &[(Word, i64)] {
        &self.0
    }

    /// Iterates over [`Elt::terms`].
    pub fn iter(&self) -> std::slice::Iter<'_, (Word, i64)> {
        self.0.iter()
    }

    /// The terms as pairs of a slice and a coefficient, sorted by the word.
    pub fn words(&self) -> impl Iterator<Item = (&[Op], i64)> {
        self.0.iter().map(|(w, c)| (w.as_slice(), *c))
    }

    /// Adds `coeff * word`.
    pub fn add_term(&mut self, word: &[Op], coeff: i64) {
        if coeff == 0 {
            return;
        }
        match self.0.binary_search_by(|t| t.0.as_slice().cmp(word)) {
            Ok(i) => {
                self.0[i].1 = add(self.0[i].1, coeff);
                if self.0[i].1 == 0 {
                    self.0.remove(i);
                }
            }
            Err(i) => self.0.insert(i, (Word::from_slice(word), coeff)),
        }
    }

    /// Adds `coeff * other`.
    pub fn add_scaled(&mut self, other: &Elt, coeff: i64) {
        self.absorb(other.clone(), coeff);
    }

    /// Adds `coeff * other`, consuming `other`.
    pub fn absorb(&mut self, mut other: Elt, coeff: i64) {
        if coeff == 0 || other.is_empty() {
            return;
        }
        if coeff != 1 {
            other.scale(coeff);
        }
        if self.is_empty() {
            *self = other;
            return;
        }
        if other.len() <= 2 {
            for (w, c) in &other.0 {
                self.add_term(w, *c);
            }
            return;
        }
        let mut out = Vec::with_capacity(self.len() + other.len());
        let mut xs = std::mem::take(&mut self.0).into_iter().peekable();
        let mut ys = other.0.into_iter().peekable();
        while let (Some(x), Some(y)) = (xs.peek(), ys.peek()) {
            match x.0.cmp(&y.0) {
                std::cmp::Ordering::Less => out.extend(xs.next()),
                std::cmp::Ordering::Greater => out.extend(ys.next()),
                std::cmp::Ordering::Equal => {
                    let c = add(x.1, y.1);
                    ys.next();
                    let (w, _) = xs.next().expect("peeked");
                    if c != 0 {
                        out.push((w, c));
                    }
                }
            }
        }
        out.extend(xs);
        out.extend(ys);
        self.0 = out;
    }

    /// Multiplies the element by an integer.
    pub fn scale(&mut self, coeff: i64) {
        if coeff == 0 {
            self.0.clear();
        }
        for t in &mut self.0 {
            t.1 = mul(t.1, coeff);
        }
    }

    /// Replaces every coefficient `c` by `f(c)`, and leaves out the terms that become 0.
    pub fn map_coefficients(&mut self, f: impl Fn(i64) -> i64) {
        self.0.iter_mut().for_each(|t| t.1 = f(t.1));
        self.0.retain(|t| t.1 != 0);
    }

    /// The terms as a vector, sorted by the word.
    pub fn into_terms(self) -> Vec<(Word, i64)> {
        self.0
    }
}

impl<'a> IntoIterator for &'a Elt {
    type Item = &'a (Word, i64);
    type IntoIter = std::slice::Iter<'a, (Word, i64)>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl fmt::Debug for Elt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.0.iter().map(|(w, c)| (w, c))).finish()
    }
}

/// A term of a [`Row`]: the target, the coefficient and the length of the word.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct RowTerm {
    tgt: u32,
    coeff: i32,
    len: u32,
}

/// The components of a differential from one summand: for each target, in increasing order, a
/// nonzero element, all packed into two arrays.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Row {
    terms: Box<[RowTerm]>,
    ops: Box<[Op]>,
}

/// An element in a [`Row`]; it iterates over the pairs of a word and its coefficient, sorted by
/// the word.
#[derive(Clone, Copy, Debug)]
pub struct RowElt<'a> {
    terms: &'a [RowTerm],
    ops: &'a [Op],
}

impl Row {
    /// The row with the given components; zero elements are left out.  Panics if a target is
    /// repeated or a coefficient exceeds 32 bits.
    pub fn new(mut comps: Vec<(u32, Elt)>) -> Row {
        comps.sort_by_key(|c| c.0);
        assert!(comps.windows(2).all(|w| w[0].0 < w[1].0), "Row: a repeated target");
        let (mut terms, mut ops) = (Vec::new(), Vec::new());
        for (tgt, x) in &comps {
            for (w, c) in x {
                let coeff = i32::try_from(*c).expect("klrw_gen: a coefficient exceeds 32 bits");
                terms.push(RowTerm { tgt: *tgt, coeff, len: w.len() as u32 });
                ops.extend_from_slice(w);
            }
        }
        Row { terms: terms.into(), ops: ops.into() }
    }

    /// Whether there are no components.
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// The number of components.
    pub fn count(&self) -> usize {
        self.iter().count()
    }

    /// The components: the targets in increasing order with their elements.
    pub fn iter(&self) -> impl Iterator<Item = (u32, RowElt<'_>)> + '_ {
        let mut ops: &[Op] = &self.ops;
        self.terms.chunk_by(|a, b| a.tgt == b.tgt).map(move |terms| {
            let (own, rest) = ops.split_at(terms.iter().map(|t| t.len as usize).sum());
            ops = rest;
            (terms[0].tgt, RowElt { terms, ops: own })
        })
    }

    /// The number of terms of all components.
    pub fn terms(&self) -> usize {
        self.terms.len()
    }

    /// Writes the row: the number of terms, for each term its target, its coefficient and the
    /// length of its word, then all words.
    pub fn write(&self, out: &mut impl Write) -> std::io::Result<()> {
        out.write_all(&(self.terms.len() as u32).to_le_bytes())?;
        for t in &self.terms {
            out.write_all(&t.tgt.to_le_bytes())?;
            out.write_all(&t.coeff.to_le_bytes())?;
            out.write_all(&t.len.to_le_bytes())?;
        }
        let ops: Vec<u8> = self.ops.iter().map(|o| o.code()).collect();
        out.write_all(&ops)
    }

    /// Reads a row that [`Row::write`] wrote.
    pub fn read(inp: &mut impl Read) -> std::io::Result<Row> {
        let mut word = [0u8; 4];
        let mut next = |inp: &mut dyn Read| -> std::io::Result<[u8; 4]> {
            inp.read_exact(&mut word)?;
            Ok(word)
        };
        let n = u32::from_le_bytes(next(inp)?);
        let (mut terms, mut size) = (Vec::new(), 0);
        for _ in 0..n {
            let tgt = u32::from_le_bytes(next(inp)?);
            let coeff = i32::from_le_bytes(next(inp)?);
            let len = u32::from_le_bytes(next(inp)?);
            size += len as u64;
            terms.push(RowTerm { tgt, coeff, len });
        }
        let mut ops = Vec::new();
        inp.take(size).read_to_end(&mut ops)?;
        if ops.len() as u64 != size {
            return Err(ErrorKind::UnexpectedEof.into());
        }
        Ok(Row { terms: terms.into(), ops: ops.into_iter().map(Op::from_code).collect() })
    }

    /// The component to `tgt`, if there is one.
    pub fn get(&self, tgt: u32) -> Option<RowElt<'_>> {
        self.iter().find(|c| c.0 == tgt).map(|c| c.1)
    }
}

impl<'a> RowElt<'a> {
    /// The terms, sorted by the word.
    pub fn iter(self) -> impl Iterator<Item = (&'a [Op], i64)> {
        let mut ops = self.ops;
        self.terms.iter().map(move |t| {
            let (word, rest) = ops.split_at(t.len as usize);
            ops = rest;
            (word, t.coeff as i64)
        })
    }

    /// The number of terms.
    pub fn terms(self) -> usize {
        self.terms.len()
    }

    /// The element as a map.
    pub fn to_elt(self) -> Elt {
        Elt(self.iter().map(|(w, c)| (Word::from_slice(w), c)).collect())
    }
}

/// Addition of coefficients; panics on overflow.
#[inline]
pub(crate) fn add(a: i64, b: i64) -> i64 {
    a.checked_add(b).expect("klrw_gen: a coefficient of an element exceeds 64 bits")
}

/// Multiplication of coefficients; panics on overflow.
#[inline]
pub(crate) fn mul(a: i64, b: i64) -> i64 {
    a.checked_mul(b).expect("klrw_gen: a coefficient of an element exceeds 64 bits")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn orders_are_those_of_python() {
        assert!(Strand::Black(9) < Strand::Red(0));
        assert!(Strand::Black(1) < Strand::Black(2));
        assert!(Op::cross(30) < Op::dot(0));
        let w = |v: &[Op]| Word::from_slice(v);
        assert!(w(&[Op::cross(3)]) < w(&[Op::cross(3), Op::cross(0)]));
        assert!(w(&[Op::cross(3), Op::cross(0)]) < w(&[Op::dot(0)]));
        assert!(w(&[]) < w(&[Op::cross(0)]));
    }

    #[test]
    fn rows_keep_their_components() {
        let w = |v: &[usize]| Word::from_iter(v.iter().map(|&k| Op::cross(k)));
        let x = Elt::from_terms(vec![(w(&[1, 0]), 2), (w(&[]), -1)]);
        let y = Elt::from_terms(vec![(w(&[3]), 1)]);
        let row = Row::new(vec![(7, x.clone()), (5, Elt::new()), (2, y.clone())]);
        let list: Vec<(u32, Elt)> = row.iter().map(|(t, z)| (t, z.to_elt())).collect();
        assert_eq!(list, [(2, y), (7, x.clone())]);
        assert_eq!((row.count(), row.get(7).unwrap().to_elt()), (2, x));
        assert!(row.get(5).is_none() && Row::default().is_empty());
        let mut file = Vec::new();
        row.write(&mut file).unwrap();
        assert_eq!(Row::read(&mut file.as_slice()).unwrap(), row);
        assert!(Row::read(&mut &file[..file.len() - 1]).is_err());
        assert_eq!(Op::dot(3).moved(4), Op::dot(7));
        assert_eq!(Op::cross(7).moved_back(7), Op::cross(0));
    }

    #[test]
    fn elements_add_and_cancel() {
        let w = |k: usize| Word::from_slice(&[Op::cross(k)]);
        let mut x = Elt::from_terms(vec![(w(2), 1), (w(0), 3), (w(2), -1), (w(5), 7)]);
        assert_eq!(x.terms(), &[(w(0), 3), (w(5), 7)]);
        let y = Elt::from_terms(vec![(w(0), 1), (w(1), 1), (w(4), 2)]);
        x.add_scaled(&y, -3);
        assert_eq!(x.terms(), &[(w(1), -3), (w(4), -6), (w(5), 7)]);
    }
}
