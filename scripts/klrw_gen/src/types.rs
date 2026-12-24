//! Strands, states, operations, words and elements, ordered like the Python tuples.

use smallvec::SmallVec;
use std::fmt;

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

    /// The terms, sorted by the word.
    pub fn iter(&self) -> std::slice::Iter<'_, (Word, i64)> {
        self.0.iter()
    }

    /// The coefficient of a word (0 if it does not occur).
    pub fn get(&self, word: &[Op]) -> i64 {
        match self.0.binary_search_by(|t| t.0.as_slice().cmp(word)) {
            Ok(i) => self.0[i].1,
            Err(_) => 0,
        }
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
    fn elements_add_and_cancel() {
        let w = |k: usize| Word::from_slice(&[Op::cross(k)]);
        let mut x = Elt::from_terms(vec![(w(2), 1), (w(0), 3), (w(2), -1), (w(5), 7)]);
        assert_eq!(x.terms(), &[(w(0), 3), (w(5), 7)]);
        let y = Elt::from_terms(vec![(w(0), 1), (w(1), 1), (w(4), 2)]);
        x.add_scaled(&y, -3);
        assert_eq!(x.terms(), &[(w(1), -3), (w(4), -6), (w(5), 7)]);
        assert_eq!(x.get(&w(4)), -6);
        assert_eq!(x.get(&w(0)), 0);
    }
}
