//! The KLRW algebra at the parameters `r = t = u = 1`: normal forms and products.
//!
//! # The normal form
//!
//! The reference (`Alg.plan`, `Alg.normalize_word` in `scripts/klrw_reference_check.py`)
//! rewrites a word until no rule applies.  The normal words are: the dots, sorted by position,
//! then for `i = 1, 2, ...` a descending run of crossings `i-1, i-2, ..., i-l_i` with
//! `0 <= l_i <= i`.  (A crossing that follows `k` is `k - 1` or larger than `k`, and the rule for
//! `k+1, k, ..., m, k+1` says that it is larger than the start of the current run.)  So a normal
//! word is a monomial in the dots at the source together with a permutation in the form of its
//! code `(l_i)`, and the crossings of the run `i` move the strand `i` of the source to the left
//! past `l_i` of the strands `0..i`.
//!
//! # The algorithm
//!
//! Instead of rewriting the whole word, the letters are applied one after the other on the
//! right to a linear combination of normal words, stored as pairs (dots, code).  The dots at the
//! source stay outside.  Let the word end with the run of the strand `i`, which now is at the
//! position `m = i - l_i`; then a crossing `k` of the positions `0..=i`
//!
//! * commutes with the run if `k < m - 1`: continue with the runs before `i`;
//! * lengthens the run if `k = m - 1`;
//! * makes a bigon with the last crossing of the run if `k = m`;
//! * passes the run by a braid relation and becomes `k - 1` if `k > m`.  The correction of the
//!   braid relation deletes the crossings `k, k-1` of the run and the new crossing: it is the
//!   run `i-1, ..., k+1` after the previous runs times `k-2, ..., m`.
//!
//! A dot moves to the source through the runs; the correction at a crossing `c` of the run `i`
//! deletes that crossing and leaves the run `i-1, ..., c+1` after the previous runs times
//! `c-1, ..., m`.  In all cases the runs after `i` do not change, and all corrections have fewer
//! crossings.  The two strands of the crossing are the same in all steps down the runs, so that
//! the strands are only looked up once.  Terms with the same normal word are added up after
//! every letter that produces more than one term, which avoids the exponential repetition of
//! work of the reference.
//!
//! The normal words are a basis of the algebra and every step is a relation, so this gives the
//! normal form of the reference.

use crate::dynkin::Diagram;
use crate::types::{add, mul, Elt, Op, OpKind, State, Strand, Word, MAX_STRANDS};

const N: usize = MAX_STRANDS;

/// The relation between the labels of two strands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rel {
    /// Black strands of the same colour.
    Same,
    /// Black strands of adjacent colours.
    Adjacent,
    /// Black strands of different colours that are not adjacent.
    Far,
    /// The first strand is black, the second red with this multiplicity of the colour.
    BlackRed(u8),
    /// The first strand is red with this multiplicity of the colour of the second one.
    RedBlack(u8),
    /// Two red strands.
    Reds,
}

/// A multiple of a normal word: the exponents of the dots at the source and the lengths of the
/// runs of crossings.
#[derive(Clone, Copy)]
struct Term {
    dots: [u8; N],
    code: [u8; N],
    coeff: i64,
}

impl Term {
    const ONE: Term = Term { dots: [0; N], code: [0; N], coeff: 1 };

    fn same_word(&self, other: &Term) -> bool {
        self.code == other.code && self.dots == other.dots
    }

    fn negated(mut self) -> Term {
        self.coeff = self.coeff.checked_neg().expect("klrw_gen: coefficient overflow");
        self
    }

    fn add_dot(&mut self, i: usize) {
        self.dots[i] = self.dots[i].checked_add(1).expect("klrw_gen: more than 255 dots");
    }

    fn word(&self, n: usize) -> Word {
        let mut out = Word::new();
        for p in 0..n {
            for _ in 0..self.dots[p] {
                out.push(Op::dot(p));
            }
        }
        for i in 1..n {
            for k in (i - self.code[i] as usize..i).rev() {
                out.push(Op::cross(k));
            }
        }
        out
    }
}

/// The relations between labels; a label is `colour - 1`, or `rank + m` for the red strand `m`.
#[derive(Clone)]
struct Rules {
    rank: usize,
    labels: usize,
    rel: Vec<Rel>,
}

impl Rules {
    #[inline]
    fn rel(&self, a: u8, b: u8) -> Rel {
        self.rel[a as usize * self.labels + b as usize]
    }
}

/// Buffers that are reused, to avoid allocations.
#[derive(Default)]
struct Pool(Vec<Vec<Term>>);

impl Pool {
    fn take(&mut self) -> Vec<Term> {
        self.0.pop().unwrap_or_default()
    }

    fn put(&mut self, mut v: Vec<Term>) {
        v.clear();
        self.0.push(v);
    }
}

/// Adds up the terms with the same word and drops zeros.
fn merge(terms: &mut Vec<Term>) {
    if terms.len() > 8 {
        terms.sort_unstable_by(|a, b| a.code.cmp(&b.code).then_with(|| a.dots.cmp(&b.dots)));
        let mut last = 0;
        for i in 1..terms.len() {
            let t = terms[i];
            if t.same_word(&terms[last]) {
                terms[last].coeff = add(terms[last].coeff, t.coeff);
            } else {
                last += 1;
                terms[last] = t;
            }
        }
        terms.truncate(last + 1);
    } else {
        let mut i = 1;
        while i < terms.len() {
            let t = terms[i];
            if let Some(s) = terms[..i].iter_mut().find(|s| s.same_word(&t)) {
                s.coeff = add(s.coeff, t.coeff);
                terms.swap_remove(i);
            } else {
                i += 1;
            }
        }
    }
    terms.retain(|t| t.coeff != 0);
}

/// The relations with the labels of the strands of a fixed source state.  In all methods the
/// "level" `i` says that only the runs of the strands `0..=i` are concerned: a letter is applied
/// after the run `i`, on one of the positions `0..=i`, and the later runs stay as they are.
struct Source<'a> {
    rules: &'a Rules,
    lab: &'a [u8; N],
}

impl Source<'_> {
    /// The labels at the positions `0..=level` after the runs `1..=level`.
    fn arrangement(&self, t: &Term, level: usize) -> [u8; N] {
        let mut pos = [0u8; N];
        for i in 0..=level {
            let m = i - t.code[i] as usize;
            let mut j = i;
            while j > m {
                pos[j] = pos[j - 1];
                j -= 1;
            }
            pos[m] = self.lab[i];
        }
        pos
    }

    /// Applies the crossing `k` to all terms; `la`, `lb` are the labels at `k`, `k + 1`.
    fn cross(
        &self,
        pool: &mut Pool,
        terms: &mut Vec<Term>,
        level: usize,
        k: usize,
        la: u8,
        lb: u8,
    ) {
        let rel = self.rules.rel(la, lb);
        debug_assert!(rel != Rel::Reds);
        // the strand that gives a correction in a braid relation; no strand has the label 255
        let bad = match rel {
            Rel::Adjacent => la,
            Rel::BlackRed(n) if n > 0 => la,
            _ => 255,
        };
        let mut extra = pool.take();
        let mut branched = false;
        for t in terms.iter_mut() {
            let (mut i, mut k) = (level, k);
            loop {
                let m = i - t.code[i] as usize;
                if k + 1 == m {
                    t.code[i] += 1;
                    break;
                }
                if k == m || (k > m && self.lab[i] == bad) {
                    branched = true;
                    self.cross_slow(pool, *t, i, k, bad, lb, rel, &mut extra);
                    t.coeff = 0;
                    break;
                }
                k -= (k > m) as usize;
                i -= 1;
            }
        }
        if branched {
            terms.retain(|t| t.coeff != 0);
            terms.append(&mut extra);
            merge(terms);
        }
        pool.put(extra);
    }

    /// The general case of `cross` for one term, from the level `i` on.  `bad` is the label at
    /// `k` if a braid relation with a strand of that label has a correction, else 255.
    #[allow(clippy::too_many_arguments)]
    fn cross_slow(
        &self,
        pool: &mut Pool,
        mut t: Term,
        mut i: usize,
        mut k: usize,
        bad: u8,
        lb: u8,
        rel: Rel,
        out: &mut Vec<Term>,
    ) {
        loop {
            let m = i - t.code[i] as usize;
            if k + 1 == m {
                t.code[i] += 1;
                out.push(t);
                return;
            }
            if k == m {
                return self.bigon(pool, t, i, lb, rel, out);
            }
            if k > m {
                if self.lab[i] == bad {
                    self.braid_correction(pool, t.negated(), i, k, m, rel, out);
                }
                k -= 1;
            }
            i -= 1;
        }
    }

    /// The crossing `k = m` after the run `i-1, ..., m`: the strand `i` crosses back over the
    /// strand with the label `lb`.
    fn bigon(&self, pool: &mut Pool, mut t: Term, i: usize, lb: u8, rel: Rel, out: &mut Vec<Term>) {
        t.code[i] -= 1;
        let m = i - 1 - t.code[i] as usize;
        match rel {
            Rel::Same => {}
            Rel::Far => out.push(t),
            Rel::Adjacent => {
                self.dot_at(pool, t, i - 1, m, lb, out);
                self.dot_on_strand(pool, t, i, out);
            }
            Rel::BlackRed(n) => self.repeat(pool, t, n, out, &|s, pool, t, out| {
                s.dot_at(pool, t, i, m + 1, s.lab[i], out)
            }),
            Rel::RedBlack(n) => self
                .repeat(pool, t, n, out, &|s, pool, t, out| s.dot_at(pool, t, i - 1, m, lb, out)),
            Rel::Reds => unreachable!("bigon of two red strands"),
        }
    }

    /// The correction of the braid relation for the crossing `k > m` after the run
    /// `i-1, ..., m`, where the strand `i` has the label of the strand at `k`: the strand
    /// between them is black of an adjacent colour (`-1`), or red with the multiplicity `n`
    /// (`-` the sum of `x^e y^(n-1-e)`, `x` the dot on the left strand and `y` on the strand
    /// `i`).  The sign is already in `t`.
    #[allow(clippy::too_many_arguments)]
    fn braid_correction(
        &self,
        pool: &mut Pool,
        mut t: Term,
        i: usize,
        k: usize,
        m: usize,
        rel: Rel,
        out: &mut Vec<Term>,
    ) {
        t.code[i] = (i - 1 - k) as u8;
        let n = if let Rel::BlackRed(n) = rel { n } else { 1 };
        if n == 1 {
            return self.descending(pool, t, i - 1, k - 1, m, out);
        }
        for e in 0..n {
            let (mut left, mut moved) = (pool.take(), pool.take());
            self.repeat(pool, t, e, &mut left, &|s, pool, t, out| {
                s.dot_at(pool, t, i - 1, k - 1, s.lab[i], out)
            });
            for &s in &left {
                self.descending(pool, s, i - 1, k - 1, m, &mut moved);
            }
            for &s in &moved {
                self.repeat(pool, s, n - 1 - e, out, &|s, pool, t, out| {
                    s.dot_at(pool, t, i, k + 1, s.lab[i], out)
                });
            }
            pool.put(left);
            pool.put(moved);
        }
    }

    /// Applies `f` to `t` `n` times.  For several dots at one place `f` must be given by the
    /// position: in the corrections of the first dot there is another strand of the same colour.
    fn repeat(
        &self,
        pool: &mut Pool,
        t: Term,
        n: u8,
        out: &mut Vec<Term>,
        f: &dyn Fn(&Self, &mut Pool, Term, &mut Vec<Term>),
    ) {
        match n {
            0 => out.push(t),
            1 => f(self, pool, t, out),
            _ => {
                let mut cur = pool.take();
                f(self, pool, t, &mut cur);
                for &s in &cur {
                    self.repeat(pool, s, n - 1, out, f);
                }
                pool.put(cur);
            }
        }
    }

    /// Applies the crossings `hi-1, hi-2, ..., lo` at the given level.
    fn descending(
        &self,
        pool: &mut Pool,
        t: Term,
        level: usize,
        hi: usize,
        lo: usize,
        out: &mut Vec<Term>,
    ) {
        if hi <= lo {
            out.push(t);
            return;
        }
        let mut pos = self.arrangement(&t, level);
        let mut cur = pool.take();
        cur.push(t);
        for k in (lo..hi).rev() {
            self.cross(pool, &mut cur, level, k, pos[k], pos[k + 1]);
            pos.swap(k, k + 1);
        }
        out.append(&mut cur);
        pool.put(cur);
    }

    /// A dot on the strand `i` after its run.
    fn dot_on_strand(&self, pool: &mut Pool, mut t: Term, i: usize, out: &mut Vec<Term>) {
        let m = i - t.code[i] as usize;
        if m < i {
            let pos = self.arrangement(&t, i - 1);
            for c in m..i {
                if pos[c] == self.lab[i] {
                    let mut s = t;
                    s.code[i] = (i - 1 - c) as u8;
                    self.descending(pool, s, i - 1, c, m, out);
                }
            }
        }
        t.add_dot(i);
        out.push(t);
    }

    /// A dot at the position `p`, on a strand with the label `label`, after the run `j`.
    fn dot_at(
        &self,
        pool: &mut Pool,
        t: Term,
        mut j: usize,
        mut p: usize,
        label: u8,
        out: &mut Vec<Term>,
    ) {
        loop {
            let m = j - t.code[j] as usize;
            if p == m {
                return self.dot_on_strand(pool, t, j, out);
            }
            if p > m {
                p -= 1;
                if self.lab[j] == label {
                    let mut s = t.negated();
                    s.code[j] = (j - 1 - p) as u8;
                    self.descending(pool, s, j - 1, p, m, out);
                }
            }
            j -= 1;
        }
    }
}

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
/// An instance owns its working memory (hence `&mut self`) and is cheap to construct: use one
/// per thread.  It has no cache: the computation is about as fast as a look-up.
pub struct Algebra {
    rules: Rules,
    pool: Pool,
}

impl Algebra {
    /// The algebra with the red strands `m` labelled by the fundamental weights
    /// `red_labels[m]`; `Algebra(wt, red_labels)` in Python.
    pub fn new(diagram: &Diagram, red_labels: &[u8]) -> Algebra {
        let reds: Vec<Vec<(u8, u8)>> = red_labels.iter().map(|&c| vec![(c, 1)]).collect();
        Algebra::with_multiplicities(diagram, &reds)
    }

    /// The algebra with the red strands `m` labelled by arbitrary dominant weights, given as
    /// lists `(colour, multiplicity)`; the field `red` of `Alg` in Python.
    pub fn with_multiplicities(diagram: &Diagram, reds: &[Vec<(u8, u8)>]) -> Algebra {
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
        Algebra { rules: Rules { rank, labels, rel }, pool: Pool::default() }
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
    fn collect(terms: &mut Vec<Term>, n: usize) -> Elt {
        merge(terms);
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
        let out = Self::collect(&mut all, src.len());
        self.pool.put(all);
        self.pool.put(cur);
        out
    }

    /// The product `x ; y` (first `x`, then `y`) in normal form, for `x` from `src` and `y`
    /// from the end state of `x`; `Algebra.mul` in Python.  The words need not be normal.
    /// Panics if the words of `x` do not all end at the same state.
    pub fn mul(&mut self, src: &[Strand], x: &Elt, y: &Elt) -> Elt {
        let n = src.len();
        let start = self.start(src);
        let (mut all, mut xs, mut cur) = (self.pool.take(), self.pool.take(), self.pool.take());
        let mut end: Option<Position> = None;
        for (word, coeff) in x {
            let mut pos = start;
            cur.clear();
            cur.push(Term { coeff: *coeff, ..Term::ONE });
            if !self.apply(&start.lab, n, &mut cur, &mut pos, word.iter().copied()) {
                continue;
            }
            xs.append(&mut cur);
            let end = end.get_or_insert(pos);
            assert!(end.lab == pos.lab, "mul: the first factor has several end states");
            end.top = end.top.max(pos.top);
        }
        merge(&mut xs);
        if let Some(end) = end {
            for (word, coeff) in y {
                cur.clear();
                cur.extend(xs.iter().map(|t| Term { coeff: mul(t.coeff, *coeff), ..*t }));
                if self.apply(&start.lab, n, &mut cur, &mut { end }, word.iter().copied()) {
                    all.append(&mut cur);
                }
            }
        }
        let out = Self::collect(&mut all, n);
        self.pool.put(all);
        self.pool.put(xs);
        self.pool.put(cur);
        out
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
            let word = word.iter().map(|op| op.moved(by));
            if self.apply(&x.lab, x.n, &mut cur, &mut { end }, word) {
                all.append(&mut cur);
            }
        }
        let out = Self::collect(&mut all, x.n);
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
