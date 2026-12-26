//! The normal form of words in the KLRW algebra, by rewriting on the right; the private lower half
//! of [`crate::algebra`].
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

use crate::types::{add, Op, Word, MAX_STRANDS};

/// The length of the arrays that are indexed by the strands of a state.
pub(crate) const N: usize = MAX_STRANDS;

/// The relation between the labels of two strands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Rel {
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
pub(crate) struct Term {
    pub(crate) dots: [u8; N],
    pub(crate) code: [u8; N],
    pub(crate) coeff: i64,
}

impl Term {
    /// The empty word.
    pub(crate) const ONE: Term = Term { dots: [0; N], code: [0; N], coeff: 1 };

    fn same_word(&self, other: &Term) -> bool {
        self.code == other.code && self.dots == other.dots
    }

    fn negated(mut self) -> Term {
        self.coeff = self.coeff.checked_neg().expect("klrw_gen: coefficient overflow");
        self
    }

    /// Multiplies by the dot at the position `i` of the source.
    pub(crate) fn add_dot(&mut self, i: usize) {
        self.dots[i] = self.dots[i].checked_add(1).expect("klrw_gen: more than 255 dots");
    }

    /// The normal word as a word of generators, for `n` strands.
    pub(crate) fn word(&self, n: usize) -> Word {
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
pub(crate) struct Rules {
    pub(crate) rank: usize,
    pub(crate) labels: usize,
    pub(crate) rel: Vec<Rel>,
}

impl Rules {
    #[inline]
    fn rel(&self, a: u8, b: u8) -> Rel {
        self.rel[a as usize * self.labels + b as usize]
    }
}

/// Buffers that are reused, to avoid allocations.
#[derive(Default)]
pub(crate) struct Pool(Vec<Vec<Term>>);

impl Pool {
    /// An empty buffer.
    pub(crate) fn take(&mut self) -> Vec<Term> {
        self.0.pop().unwrap_or_default()
    }

    /// Gives a buffer back.
    pub(crate) fn put(&mut self, mut v: Vec<Term>) {
        v.clear();
        self.0.push(v);
    }
}

/// Adds up the terms with the same word and drops zeros.
pub(crate) fn merge(terms: &mut Vec<Term>) {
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

/// The two strands of a crossing.
#[derive(Clone, Copy)]
struct Crossing {
    /// The relation between the left and the right strand.
    rel: Rel,
    /// The label of the right strand.
    right: u8,
    /// The label of the left strand if a braid relation with another strand of this label has a
    /// correction, else 255, which is no label.
    bad: u8,
}

/// The relations with the labels of the strands of a fixed source state.  In all methods the
/// "level" `i` says that only the runs of the strands `0..=i` are concerned: a letter is applied
/// after the run `i`, on one of the positions `0..=i`, and the later runs stay as they are.
pub(crate) struct Source<'a> {
    pub(crate) rules: &'a Rules,
    pub(crate) lab: &'a [u8; N],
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
    pub(crate) fn cross(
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
        let bad = match rel {
            Rel::Adjacent => la,
            Rel::BlackRed(n) if n > 0 => la,
            _ => 255,
        };
        let crossing = Crossing { rel, right: lb, bad };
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
                    self.cross_slow(pool, *t, i, k, crossing, &mut extra);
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

    /// The general case of `cross` for one term, from the level `i` on.
    fn cross_slow(
        &self,
        pool: &mut Pool,
        mut t: Term,
        mut i: usize,
        mut k: usize,
        crossing: Crossing,
        out: &mut Vec<Term>,
    ) {
        let Crossing { rel, right, bad } = crossing;
        loop {
            let m = i - t.code[i] as usize;
            if k + 1 == m {
                t.code[i] += 1;
                out.push(t);
                return;
            }
            if k == m {
                return self.bigon(pool, t, i, right, rel, out);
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
            for (c, &label) in pos.iter().enumerate().take(i).skip(m) {
                if label == self.lab[i] {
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
    pub(crate) fn dot_at(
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
