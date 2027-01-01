//! The KLRW algebra at the parameters `r = t = u = 1`: normal forms and products of elements.
//!
//! An element is an integer combination of normal words: a monomial in the dots at the source
//! times the chosen reduced word of a permutation.  The module `normal_form` describes these words
//! and how the letters of a word are applied to them one after the other; here are the interface
//! [`Algebra`] and the products.

use crate::dynkin::Diagram;
use crate::normal_form::{merge, Pool, Rel, Rules, Source, Term, N};
use crate::types::{mul, Elt, Op, OpKind, State, Strand};

/// The labels of the current state, and an upper bound for the runs that are not empty.
#[derive(Clone, Copy)]
struct Position {
    lab: [u8; N],
    top: usize,
}

/// The first factor of several products, already in normal form; see [`Algebra::first_factor`].
pub struct FirstFactor {
    lab: [u8; N],
    n: usize,
    terms: Vec<Term>,
    end: Option<Position>,
}

/// The KLRW algebra of a simply laced diagram with red strands, at the parameters
/// `r = t = u = 1`; `Algebra` of `scripts/klrw_brane.py` with the algebra `alg.one`.
///
/// An instance owns its working memory (hence `&mut self`) and has no cache; use one per thread.
pub struct Algebra {
    rules: Rules,
    pool: Pool,
    /// The characteristic of the coefficients, 0 for the integers.
    prime: i64,
}

/// The representative of least absolute value of `a` modulo the odd prime `p`.
#[inline]
pub fn residue(a: i64, p: i64) -> i64 {
    let r = a % p;
    if 2 * r > p {
        r - p
    } else if 2 * r < -p {
        r + p
    } else {
        r
    }
}

impl Algebra {
    /// The algebra with the red strands `m` labelled by the fundamental weights
    /// `red_labels[m]`; `Algebra(wt, red_labels)` in Python.
    pub fn new(diagram: &Diagram, red_labels: &[u8]) -> Algebra {
        let reds: Vec<Vec<(u8, u8)>> = red_labels.iter().map(|&c| vec![(c, 1)]).collect();
        Algebra::with_multiplicities(diagram, &reds)
    }

    /// The algebra with the red strands labelled by dominant weights, as lists
    /// `(colour, multiplicity)` (the field `red` of `Alg` in Python); only the tests use
    /// multiplicities above 1.
    fn with_multiplicities(diagram: &Diagram, reds: &[Vec<(u8, u8)>]) -> Algebra {
        let rank = diagram.rank;
        let labels = rank + reds.len();
        assert!(labels < 255, "too many labels");
        let mult = |m: usize, c: usize| {
            reds[m].iter().filter(|x| x.0 as usize == c + 1).map(|x| x.1).sum::<u8>()
        };
        let mut rel = Vec::with_capacity(labels * labels);
        for a in 0..labels {
            for b in 0..labels {
                rel.push(match (a < rank, b < rank) {
                    (true, true) if a == b => Rel::Same,
                    (true, true) if diagram.adjacent(a as u8 + 1, b as u8 + 1) => Rel::Adjacent,
                    (true, true) => Rel::Far,
                    (true, false) => Rel::BlackRed(mult(b - rank, a)),
                    (false, true) => Rel::RedBlack(mult(a - rank, b)),
                    (false, false) => Rel::Reds,
                });
            }
        }
        Algebra { rules: Rules { rank, labels, rel }, pool: Pool::default(), prime: 0 }
    }

    /// The same algebra with coefficients modulo the odd prime `p < 2^31`, as representatives of
    /// least absolute value.  The coefficients of the factors must be such representatives.
    pub fn modulo(mut self, p: i64) -> Algebra {
        assert!(p > 2 && p < 1 << 31, "not an odd prime below 2^31: {p}");
        self.prime = p;
        self
    }

    /// Takes the coefficients modulo the characteristic.
    fn reduce(&self, terms: &mut Vec<Term>) {
        if self.prime != 0 {
            terms.iter_mut().for_each(|t| t.coeff = residue(t.coeff, self.prime));
            terms.retain(|t| t.coeff != 0);
        }
    }

    fn start(&self, src: &[Strand]) -> Position {
        assert!(src.len() <= N, "a state with more than {N} strands");
        let mut lab = [255; N];
        for (x, s) in lab.iter_mut().zip(src) {
            let label = match *s {
                Strand::Black(c) => {
                    assert!(c >= 1 && c as usize <= self.rules.rank, "no such colour: {c}");
                    c as usize - 1
                }
                Strand::Red(m) => self.rules.rank + m as usize,
            };
            assert!(label < self.rules.labels, "no such red strand: {s:?}");
            *x = label as u8;
        }
        Position { lab, top: 0 }
    }

    /// Applies a word to the terms.  False if the word is zero because it has a dot on a red
    /// strand or crosses two red strands; then the terms and `pos` are without meaning.
    fn apply(
        &mut self,
        lab: &[u8; N],
        n: usize,
        terms: &mut Vec<Term>,
        pos: &mut Position,
        word: impl IntoIterator<Item = Op>,
    ) -> bool {
        let source = Source { rules: &self.rules, lab };
        let red = self.rules.rank as u8;
        for op in word {
            match op.kind() {
                OpKind::Dot(p) => {
                    assert!(p < n, "dot on the position {p} of {n} strands");
                    let label = pos.lab[p];
                    if label >= red {
                        return false;
                    }
                    if pos.top <= p && terms.iter().all(|t| t.code[p] == 0) {
                        terms.iter_mut().for_each(|t| t.add_dot(p));
                        continue;
                    }
                    let mut out = self.pool.take();
                    for &t in terms.iter() {
                        source.dot_at(&mut self.pool, t, pos.top.max(p), p, label, &mut out);
                    }
                    std::mem::swap(terms, &mut out);
                    self.pool.put(out);
                    merge(terms);
                }
                OpKind::Cross(k) => {
                    assert!(k + 1 < n, "crossing of the positions {k}, {} of {n} strands", k + 1);
                    let (la, lb) = (pos.lab[k], pos.lab[k + 1]);
                    if la >= red && lb >= red {
                        return false;
                    }
                    pos.top = pos.top.max(k + 1);
                    source.cross(&mut self.pool, terms, pos.top, k, la, lb);
                    pos.lab.swap(k, k + 1);
                }
            }
        }
        true
    }

    /// The terms as an element; `terms` need not be merged.
    fn collect(&self, terms: &mut Vec<Term>, n: usize) -> Elt {
        merge(terms);
        self.reduce(terms);
        Elt::from_terms(terms.iter().map(|t| (t.word(n), t.coeff)).collect())
    }

    /// The normal form of a word from `src`; `Algebra.nf(alg.one, src, word)` in Python.
    /// Panics if a position of the word does not exist.
    pub fn nf(&mut self, src: &[Strand], word: &[Op]) -> Elt {
        self.element(src, std::iter::once((word, 1)))
    }

    /// The normal form of the sum of the terms `coeff * word`; `Algebra.element` in Python.
    pub fn element<'a>(
        &mut self,
        src: &[Strand],
        terms: impl IntoIterator<Item = (&'a [Op], i64)>,
    ) -> Elt {
        let start = self.start(src);
        let (mut all, mut cur) = (self.pool.take(), self.pool.take());
        for (word, coeff) in terms {
            cur.clear();
            cur.push(Term { coeff, ..Term::ONE });
            if coeff != 0
                && self.apply(&start.lab, src.len(), &mut cur, &mut { start }, word.iter().copied())
            {
                all.append(&mut cur);
            }
        }
        let out = self.collect(&mut all, src.len());
        self.pool.put(all);
        self.pool.put(cur);
        out
    }

    /// The product `x ; y` (first `x`, then `y`) in normal form, for `x` from `src` and `y`
    /// from the end state of `x`; `Algebra.mul` in Python.  The words need not be normal.
    /// Panics if the words of `x` do not all end at the same state.
    pub fn mul(&mut self, src: &[Strand], x: &Elt, y: &Elt) -> Elt {
        let first = self.first_factor(src, x.words(), 0);
        self.times(&first, y.words(), 0)
    }

    /// The element `x` from `src`, given by its terms, with all positions of its words moved by
    /// `by` to the right, prepared for [`Algebra::times`].  Panics if its words do not all end at
    /// the same state.
    pub fn first_factor<'a>(
        &mut self,
        src: &[Strand],
        x: impl IntoIterator<Item = (&'a [Op], i64)>,
        by: usize,
    ) -> FirstFactor {
        let n = src.len();
        let start = self.start(src);
        let mut out = FirstFactor { lab: start.lab, n, terms: Vec::new(), end: None };
        let mut cur = self.pool.take();
        for (word, coeff) in x {
            let mut pos = start;
            cur.clear();
            cur.push(Term { coeff, ..Term::ONE });
            let word = word.iter().map(|op| op.moved(by));
            if !self.apply(&start.lab, n, &mut cur, &mut pos, word) {
                continue;
            }
            out.terms.append(&mut cur);
            let end = out.end.get_or_insert(pos);
            assert!(end.lab == pos.lab, "first_factor: the element has several end states");
            end.top = end.top.max(pos.top);
        }
        merge(&mut out.terms);
        self.reduce(&mut out.terms);
        self.pool.put(cur);
        out
    }

    /// The product `x ; y` in normal form, for `y` given by its terms, with all positions of its
    /// words moved by `by` to the right: `mul(x, moved(y, by))` in Python.
    pub fn times<'a>(
        &mut self,
        x: &FirstFactor,
        y: impl IntoIterator<Item = (&'a [Op], i64)>,
        by: usize,
    ) -> Elt {
        let Some(end) = x.end else { return Elt::new() };
        let (mut all, mut cur) = (self.pool.take(), self.pool.take());
        for (word, coeff) in y {
            cur.clear();
            cur.extend(x.terms.iter().map(|t| Term { coeff: mul(t.coeff, coeff), ..*t }));
            self.reduce(&mut cur);
            let word = word.iter().map(|op| op.moved(by));
            if self.apply(&x.lab, x.n, &mut cur, &mut { end }, word) {
                all.append(&mut cur);
            }
        }
        let out = self.collect(&mut all, x.n);
        self.pool.put(all);
        self.pool.put(cur);
        out
    }

    /// Adds `coeff * (x ; y)` to `acc`; `Algebra.mul` with `out` and `coeff` in Python.
    pub fn mul_into(&mut self, src: &[Strand], x: &Elt, y: &Elt, acc: &mut Elt, coeff: i64) {
        if coeff != 0 {
            let xy = self.mul(src, x, y);
            acc.absorb(xy, coeff);
        }
    }
}

/// The state after a word: a crossing exchanges two strands, except that a crossing of two red
/// strands does not change the state (`hm.cross_state` in Python).
pub fn end_state(src: &[Strand], word: &[Op]) -> State {
    let mut st = src.to_vec();
    for op in word {
        if let OpKind::Cross(k) = op.kind() {
            if !(st[k].is_red() && st[k + 1].is_red()) {
                st.swap(k, k + 1);
            }
        }
    }
    st
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Word;
    use Strand::{Black as B, Red as R};

    fn c(k: usize) -> Op {
        Op::cross(k)
    }

    fn d(p: usize) -> Op {
        Op::dot(p)
    }

    fn check(reds: &[Vec<(u8, u8)>], src: &[Strand], word: &[Op], ans: &[(&[Op], i64)]) {
        let diagram = Diagram::new('A', 3).unwrap();
        let mut alg = Algebra::with_multiplicities(&diagram, reds);
        let ans = ans.iter().map(|(w, c)| (Word::from_slice(w), *c)).collect();
        assert_eq!(alg.nf(src, word), Elt::from_terms(ans), "{src:?} {word:?}");
    }

    #[test]
    fn dots_and_crossings() {
        check(&[], &[B(1), B(1)], &[c(0), d(0)], &[(&[d(1), c(0)], 1), (&[], 1)]);
        check(&[], &[B(1), B(1)], &[c(0), d(1)], &[(&[d(0), c(0)], 1), (&[], -1)]);
        check(&[], &[B(1), B(2)], &[c(0), d(1)], &[(&[d(0), c(0)], 1)]);
    }

    #[test]
    fn bigons() {
        check(&[], &[B(1), B(1)], &[c(0), c(0)], &[]);
        check(&[], &[B(1), B(3)], &[c(0), c(0)], &[(&[], 1)]);
        check(&[], &[B(1), B(2)], &[c(0), c(0)], &[(&[d(0)], 1), (&[d(1)], 1)]);
        let reds = [vec![(1, 2)], vec![(2, 1)]];
        check(&reds, &[R(0), B(1)], &[c(0), c(0)], &[(&[d(1), d(1)], 1)]);
        check(&reds, &[B(2), R(1)], &[c(0), c(0)], &[(&[d(0)], 1)]);
        check(&reds, &[B(3), R(1)], &[c(0), c(0)], &[(&[], 1)]);
    }

    #[test]
    fn braids() {
        let w = [c(1), c(0), c(1)];
        let v = [c(0), c(1), c(0)];
        check(&[], &[B(1), B(2), B(1)], &w, &[(&v, 1), (&[], -1)]);
        check(&[], &[B(1), B(3), B(1)], &w, &[(&v, 1)]);
        check(&[], &[B(1), B(1), B(1)], &w, &[(&v, 1)]);
        let reds = [vec![(1, 1)], vec![(1, 2)]];
        check(&reds, &[B(1), R(0), B(1)], &w, &[(&v, 1), (&[], -1)]);
        check(&reds, &[B(1), R(1), B(1)], &w, &[(&v, 1), (&[d(0)], -1), (&[d(2)], -1)]);
    }

    #[test]
    fn several_dots_after_a_correction() {
        // from the reference: the three dots of the bigon move through the crossing `c1`
        check(
            &[vec![(1, 3)]],
            &[B(1), R(0), B(1)],
            &[c(0), c(1), c(0), c(0)],
            &[
                (&[d(0), d(0), c(0)], 1),
                (&[d(0), d(2), c(0)], 1),
                (&[d(2), d(2), c(0)], 1),
                (&[d(2), d(2), d(2), c(0), c(1)], 1),
            ],
        );
        check(
            &[vec![(1, 3)]],
            &[B(1), R(0), B(1)],
            &[c(1), c(0), c(1), c(0)],
            &[(&[d(2), d(2), d(2), c(0), c(1)], 1)],
        );
    }

    #[test]
    fn red_strands_do_not_cross() {
        let reds = [vec![(1, 1)], vec![(1, 1)]];
        check(&reds, &[R(0), R(1)], &[c(0)], &[]);
        check(&reds, &[R(0), B(1)], &[d(0)], &[]);
        assert_eq!(end_state(&[R(0), R(1), B(1)], &[c(0), c(1)]), [R(0), B(1), R(1)]);
    }

    #[test]
    fn products_are_associative() {
        let diagram = Diagram::new('A', 3).unwrap();
        let mut alg = Algebra::new(&diagram, &[2, 2]);
        let src = [B(2), B(1), R(0), B(2), B(3), B(2), R(1)];
        let words: [&[Op]; 3] = [
            &[d(0), c(0), c(1), c(2), c(3), c(4)],
            &[d(4), d(4), c(3), c(4), c(3), c(1), c(0)],
            &[d(1), c(2), c(1), c(3), c(2), c(5), c(5)],
        ];
        let mid = end_state(&src, words[0]);
        let last = end_state(&mid, words[1]);
        let (x, y, z) = (alg.nf(&src, words[0]), alg.nf(&mid, words[1]), alg.nf(&last, words[2]));
        let (xy, yz) = (alg.mul(&src, &x, &y), alg.mul(&mid, &y, &z));
        let all = alg.nf(&src, &words.concat());
        assert_eq!(alg.mul(&src, &xy, &z), all);
        assert_eq!(alg.mul(&src, &x, &yz), all);
        let first = alg.first_factor(&src, x.words(), 0);
        assert_eq!(alg.times(&first, yz.words(), 0), all);
        assert!(!all.is_empty());
    }
}
