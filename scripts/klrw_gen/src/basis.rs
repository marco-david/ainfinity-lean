//! Reduced words, bijections between states, and bases of the graded pieces `e_src A e_tgt`.

use crate::grading::{Deg, Multigrading};
use crate::types::{Op, OpKind, Strand, Word, MAX_STRANDS};
use smallvec::SmallVec;
use std::sync::OnceLock;

/// The largest number of strands with the same label.
pub(crate) const MAX_CLASS: usize = 8;

/// The number of steps in which a triangular lifting takes the basis words, see
/// [`HomSpace::basis_step`]: those without dots, with one dot, with two dots, all others.
pub const LEAF_STAGES: usize = 4;

/// The reduced crossing word that takes the strand `i` to the position `pos[i]`, in the form of
/// a normal word: `i-1, ..., i-l_i` for each `i`, with `l_i` the number of the strands `j < i`
/// with `pos[j] > pos[i]`.
fn crossings_to(pos: &[u8], out: &mut Word) {
    for i in 0..pos.len() {
        let code = pos[..i].iter().filter(|&&p| p > pos[i]).count();
        out.extend((i - code..i).rev().map(Op::cross));
    }
}

/// A reduced crossing word taking the marked strands `src` to `tgt`, a rearrangement of the same
/// marks; `reduced_word` in Python.  The marks must be distinct, which is not checked; panics if
/// the lengths differ or a mark of `src` is missing in `tgt`.
pub fn reduced_word<T: PartialEq>(src: &[T], tgt: &[T]) -> Word {
    assert!(src.len() == tgt.len(), "reduced_word");
    let pos: Vec<u8> = src
        .iter()
        .map(|m| tgt.iter().position(|x| x == m).expect("reduced_word: a missing mark") as u8)
        .collect();
    let mut out = Word::new();
    crossings_to(&pos, &mut out);
    out
}

/// The basis element `x^e psi_w` with dots at the positions `dots` of the source whose strand
/// `i` goes to the position `pos[i]`: the dots by position, then the reduced word.
pub fn basis_word(pos: &[u8], dots: &[u8]) -> Word {
    let mut dots: SmallVec<[u8; 16]> = SmallVec::from_slice(dots);
    dots.sort_unstable();
    let mut out: Word = dots.iter().map(|&p| Op::dot(p as usize)).collect();
    crossings_to(pos, &mut out);
    out
}

/// For a word from a state of `n` strands: the positions at the target of the strands of the
/// source, and the dots of the word by the positions of their strands at the source.  These are
/// the arguments of [`basis_word`].
pub fn strands_of(n: usize, word: &[Op]) -> (SmallVec<[u8; MAX_STRANDS]>, SmallVec<[u8; 16]>) {
    let mut at: SmallVec<[u8; MAX_STRANDS]> = (0..n as u8).collect();
    let mut dots = SmallVec::new();
    for op in word {
        match op.kind() {
            OpKind::Cross(k) => at.swap(k, k + 1),
            OpKind::Dot(p) => dots.push(at[p]),
        }
    }
    let mut pos = SmallVec::from_elem(0, n);
    (0..n).for_each(|q| pos[at[q] as usize] = q as u8);
    (pos, dots)
}

/// The permutations of `0..m` in lexicographic order (`itertools.permutations`).  Panics if `m`
/// is larger than [`MAX_CLASS`].
pub(crate) fn permutations(m: usize) -> &'static [[u8; MAX_CLASS]] {
    static ALL: [OnceLock<Vec<[u8; MAX_CLASS]>>; MAX_CLASS + 1] =
        [const { OnceLock::new() }; MAX_CLASS + 1];
    assert!(m <= MAX_CLASS, "more than {MAX_CLASS} strands with the same label");
    ALL[m].get_or_init(|| {
        fn go(
            m: usize,
            i: usize,
            used: u32,
            cur: &mut [u8; MAX_CLASS],
            out: &mut Vec<[u8; MAX_CLASS]>,
        ) {
            if i == m {
                out.push(*cur);
                return;
            }
            for j in (0..m).filter(|j| used >> j & 1 == 0) {
                cur[i] = j as u8;
                go(m, i + 1, used | 1 << j, cur, out);
            }
        }
        let mut out = Vec::new();
        go(m, 0, 0, &mut [0; MAX_CLASS], &mut out);
        out
    })
}

/// The strands with one label: their positions in the source and in the target.
struct Class {
    label: Strand,
    src: SmallVec<[u8; MAX_CLASS]>,
    tgt: SmallVec<[u8; MAX_CLASS]>,
}

/// The classes sorted by the label, or `None` if the states have different strands.
fn classes(src: &[Strand], tgt: &[Strand]) -> Option<Vec<Class>> {
    assert!(src.len() <= MAX_STRANDS, "a state with more than {MAX_STRANDS} strands");
    if src.len() != tgt.len() {
        return None;
    }
    let mut labels = src.to_vec();
    labels.sort_unstable();
    labels.dedup();
    let places = |st: &[Strand], label| {
        (0..st.len()).filter(|&p| st[p] == label).map(|p| p as u8).collect::<SmallVec<_>>()
    };
    labels
        .into_iter()
        .map(|label| Class { label, src: places(src, label), tgt: places(tgt, label) })
        .map(|c| (c.src.len() == c.tgt.len()).then_some(c))
        .collect()
}

/// The dot words at the source with `k` dots, in the order in which `hom_basis` in Python lists
/// them: for the distributions of the dots to the (sorted) colours in the order of
/// `compositions`, all `dot_placements`.
fn dot_words(blacks: &[Class], k: usize) -> Vec<Word> {
    /// All ways to put dots on the strands of the class `c`, `left` dots from the strand
    /// `from` on.
    fn place(
        blacks: &[Class],
        split: &[usize],
        c: usize,
        from: usize,
        left: usize,
        cur: &mut Vec<u8>,
        out: &mut Vec<Word>,
    ) {
        if left > 0 {
            for j in from..blacks[c].src.len() {
                cur.push(blacks[c].src[j]);
                place(blacks, split, c, j, left - 1, cur, out);
                cur.pop();
            }
        } else if c + 1 < split.len() {
            place(blacks, split, c + 1, 0, split[c + 1], cur, out);
        } else {
            let mut dots: SmallVec<[u8; 16]> = SmallVec::from_slice(cur);
            dots.sort_unstable();
            out.push(dots.iter().map(|&p| Op::dot(p as usize)).collect());
        }
    }
    fn compositions(k: usize, split: &mut [usize], i: usize, f: &mut dyn FnMut(&[usize])) {
        if i + 1 == split.len() {
            split[i] = k;
            f(split);
            return;
        }
        for first in 0..=k {
            split[i] = first;
            compositions(k - first, split, i + 1, f);
        }
    }
    let mut out = Vec::new();
    if blacks.is_empty() {
        if k == 0 {
            out.push(Word::new());
        }
        return out;
    }
    compositions(k, &mut vec![0; blacks.len()], 0, &mut |split| {
        place(blacks, split, 0, 0, split[0], &mut Vec::new(), &mut out)
    });
    out
}

/// For two classes `a`, `b` the numbers of pairs of strands that cross, for all permutations.
struct Pair {
    /// The index of the class `a`, before that of `b`.
    a: usize,
    /// The number of permutations of the class `b`.
    width: usize,
    /// The numbers: `count[x * width + y]` for the permutations `x` of `a` and `y` of `b`.
    count: Vec<u8>,
}

/// The data of a pair of states for [`HomSpace::basis`], to be reused for several degrees.
///
/// # Why this gives the list of `hom_basis` in Python
///
/// The basis elements are `x^e psi_w`, with `w` a bijection of the strands that respects the
/// labels.  Python goes through all bijections and, for the residual degree `res` of `deg` after
/// the crossings of `w`, through all distributions of `res[q] / 2` dots to the colours, and
/// keeps those for which the rest is the degree of a parameter monomial.
///
/// * The one linear condition for parameter monomials (`Multigrading::monomial_exists`) holds
///   for the degrees of all dots and crossings, so it is a condition on `deg` alone.
/// * The number of crossings between two labels has the same parity for all bijections:
///   exchanging the targets of two strands of the same label changes it by an even number.  So
///   the parity conditions for the edges and red strands need to be checked for one bijection
///   only, and then `res[q]` is even for all of them.
///
/// So the answer is empty, or it consists of all bijections with `res[q] >= 0`, each with all
/// distributions of `res[q] / 2` dots.  The bijections are enumerated label by label in the
/// order of Python; a partial choice is given up when `res[q] < 0` for an upper bound over its
/// completions.
pub struct HomSpace {
    n: usize,
    classes: Vec<Class>,
    blacks: usize,
    /// The degree of the crossings of the bijection that keeps the order in each class.
    base: Deg,
    /// For each class the classes before it whose crossings with it have the degree `q`.
    near: Vec<Vec<usize>>,
    /// The tables for the enumeration, computed when they are used for the first time.
    counts: OnceLock<Counts>,
}

/// The numbers of crossings for all permutations of the classes of a [`HomSpace`].
struct Counts {
    /// For each class and permutation, twice the number of the crossings inside the class.
    inside: Vec<Vec<i32>>,
    /// For each class the pairs with the earlier classes whose crossings have the degree `q`.
    earlier: Vec<Vec<Pair>>,
    /// The last of the classes in `earlier`, if any.
    parent: Vec<Option<usize>>,
    /// The classes with a given parent.
    children: Vec<Vec<usize>>,
    /// For each class and permutation of the parent (one entry if there is none), an upper
    /// bound of the contribution to `res[q]` of the class and its descendants.
    best: Vec<Vec<i32>>,
}

impl Counts {
    /// The tables for the classes, with the lists [`HomSpace::near`].
    fn new(classes: &[Class], near: &[Vec<usize>]) -> Counts {
        let count = classes.len();
        let inside = classes.iter().map(Self::inside).collect();
        let pairs = |b: usize| near[b].iter().map(|&a| Self::pair(classes, a, b)).collect();
        let earlier: Vec<Vec<Pair>> = (0..count).map(pairs).collect();
        let parent: Vec<Option<usize>> = near.iter().map(|list| list.last().copied()).collect();
        let children =
            (0..count).map(|a| (0..count).filter(|&b| parent[b] == Some(a)).collect()).collect();
        let mut out = Counts { inside, earlier, parent, children, best: vec![Vec::new(); count] };
        for b in (0..count).rev() {
            out.best[b] = out.bound(b);
        }
        out
    }

    fn inside(c: &Class) -> Vec<i32> {
        let m = c.src.len();
        permutations(m)
            .iter()
            .map(|perm| {
                (0..m).map(|i| (0..i).filter(|&j| perm[j] > perm[i]).count() as i32 * 2).sum()
            })
            .collect()
    }

    fn pair(classes: &[Class], a: usize, b: usize) -> Pair {
        let (ca, cb) = (&classes[a], &classes[b]);
        let (pa, pb) = (permutations(ca.src.len()), permutations(cb.src.len()));
        let mut count = Vec::with_capacity(pa.len() * pb.len());
        for x in pa {
            // the crossings of the class `a` with a strand of `b`, by its target and source
            let mut single = [[0u8; MAX_CLASS]; MAX_CLASS];
            for (t, &q) in cb.tgt.iter().enumerate() {
                for (s, &p) in cb.src.iter().enumerate() {
                    let crossed =
                        |(i, &q2): (usize, &u8)| ((ca.src[x[i] as usize] < p) != (q2 < q)) as u8;
                    single[t][s] = ca.tgt.iter().enumerate().map(crossed).sum();
                }
            }
            let m = cb.src.len();
            count.extend(
                pb.iter().map(|y| -> u8 { (0..m).map(|t| single[t][y[t] as usize]).sum() }),
            );
        }
        Pair { a, width: pb.len(), count }
    }

    /// The entry `best[b]`, once those of the children are known.
    fn bound(&self, b: usize) -> Vec<i32> {
        let mut own = self.inside[b].clone();
        for &e in &self.children[b] {
            own.iter_mut().zip(&self.best[e]).for_each(|(v, w)| *v += w);
        }
        let Some((last, others)) = self.earlier[b].split_last() else {
            return vec![own.into_iter().max().unwrap_or(0)];
        };
        for p in others {
            for (y, v) in own.iter_mut().enumerate() {
                let least = p.count.iter().skip(y).step_by(p.width).min();
                *v -= *least.expect("a class has a permutation") as i32;
            }
        }
        let row = |r: &[u8]| own.iter().zip(r).map(|(v, &c)| v - c as i32).max().unwrap_or(0);
        last.count.chunks_exact(last.width).map(row).collect()
    }
}

impl HomSpace {
    /// The data for `e_src A e_tgt`; `None` if the states do not have the same strands.  Panics
    /// if there are more than [`MAX_STRANDS`] strands.  The functions that enumerate words panic if
    /// a label occurs more than 8 times.
    pub fn new(grad: &Multigrading, src: &[Strand], tgt: &[Strand]) -> Option<HomSpace> {
        let classes = classes(src, tgt)?;
        let mut pos = [0u8; MAX_STRANDS];
        for c in &classes {
            for (&p, &q) in c.src.iter().zip(&c.tgt) {
                pos[p as usize] = q;
            }
        }
        let mut base = Deg::ZERO;
        for (p, q, entries) in grad.pair_table(src) {
            if pos[p] > pos[q] {
                for (i, x) in entries {
                    base[i] += x;
                }
            }
        }
        let near = |b: usize| {
            let near = |a: &usize| grad.cross(classes[*a].label, classes[b].label)[0] == 1;
            (0..b).filter(near).collect()
        };
        let near = (0..classes.len()).map(near).collect();
        let blacks = classes.iter().filter(|c| !c.label.is_red()).count();
        Some(HomSpace { n: src.len(), classes, blacks, base, near, counts: OnceLock::new() })
    }

    /// The tables, computed at the first call.
    fn counts(&self) -> &Counts {
        self.counts.get_or_init(|| Counts::new(&self.classes, &self.near))
    }

    /// The number of dots of the basis elements of multidegree `deg` (up to a Laurent monomial
    /// in the parameters) whose strand `i` of `src` goes to the position `pos[i]`; `None` if
    /// there is no such element.  `src` is the source of the space.
    pub fn dots_of(
        &self,
        grad: &Multigrading,
        src: &[Strand],
        deg: &Deg,
        pos: &[u8],
    ) -> Option<usize> {
        if grad.defect(deg) != 0 || !grad.even_difference(deg, &self.base) {
            return None;
        }
        let mut cross = Word::new();
        crossings_to(pos, &mut cross);
        let res = deg[0] as i32 - grad.ops(src, &cross)[0] as i32;
        (res >= 0 && res % 2 == 0).then_some(res as usize / 2)
    }

    /// The basis elements of multidegree `deg` up to a Laurent monomial in the parameters, as
    /// words: dots at the source, then a reduced crossing word; see [`hom_basis`].
    pub fn basis(&self, grad: &Multigrading, deg: &Deg) -> Vec<Word> {
        self.words(grad, deg, None)
    }

    /// The words of [`HomSpace::basis`] with exactly `dots` dots, in the same order.
    pub fn basis_with_dots(&self, grad: &Multigrading, deg: &Deg, dots: usize) -> Vec<Word> {
        self.words(grad, deg, Some(dots))
    }

    /// The words of [`HomSpace::basis`] in the step `step < LEAF_STAGES` of a triangular lifting:
    /// those with exactly `step` dots, in the last step those with at least `step` dots.
    pub fn basis_step(&self, grad: &Multigrading, deg: &Deg, step: usize) -> Vec<Word> {
        if step + 1 < LEAF_STAGES {
            return self.basis_with_dots(grad, deg, step);
        }
        let mut words = self.basis(grad, deg);
        words.retain(|w| w.iter().filter(|o| o.is_dot()).count() >= step);
        words
    }

    fn words(&self, grad: &Multigrading, deg: &Deg, dots: Option<usize>) -> Vec<Word> {
        let mut out = Vec::new();
        if grad.defect(deg) != 0 || !grad.even_difference(deg, &self.base) {
            return out;
        }
        let counts = self.counts();
        let bound = (0..self.classes.len()).filter(|&b| counts.parent[b].is_none());
        let bound: i32 = bound.map(|b| counts.best[b][0]).sum();
        let (least, only) = (dots.map_or(0, |k| 2 * k as i32), dots.is_some());
        let choice = vec![0; self.classes.len()];
        let mut state = Search { choice, dots: Vec::new(), least, only };
        self.search(counts, 0, deg[0] as i32, bound, &mut state, &mut out);
        out
    }

    /// Chooses the permutations of the classes from `b` on.  `res` is the residual `q`-degree
    /// after the crossings among the earlier classes, `rest` the bound for the other ones.
    fn search(
        &self,
        counts: &Counts,
        b: usize,
        res: i32,
        rest: i32,
        state: &mut Search,
        out: &mut Vec<Word>,
    ) {
        if res + rest < state.least {
            return;
        }
        if b == self.classes.len() {
            if state.only && res != state.least {
                return;
            }
            debug_assert!(res % 2 == 0);
            return self.emit(res as usize / 2, state, out);
        }
        let rest = rest - counts.best[b][counts.parent[b].map_or(0, |a| state.choice[a])];
        for y in 0..counts.inside[b].len() {
            let mut res = res + counts.inside[b][y];
            for p in &counts.earlier[b] {
                res -= p.count[state.choice[p.a] * p.width + y] as i32;
            }
            let more: i32 = counts.children[b].iter().map(|&e| counts.best[e][y]).sum();
            state.choice[b] = y;
            self.search(counts, b + 1, res, rest + more, state, out);
        }
    }

    /// The basis elements for the chosen permutations with `k` dots.
    fn emit(&self, k: usize, state: &mut Search, out: &mut Vec<Word>) {
        let mut pos = [0u8; MAX_STRANDS];
        for (c, &x) in self.classes.iter().zip(&state.choice) {
            for (&q, &j) in c.tgt.iter().zip(&permutations(c.src.len())[x]) {
                pos[c.src[j as usize] as usize] = q;
            }
        }
        let mut cross = Word::new();
        crossings_to(&pos[..self.n], &mut cross);
        if state.dots.len() <= k {
            state.dots.resize(k + 1, None);
        }
        let dots = state.dots[k].get_or_insert_with(|| dot_words(&self.classes[..self.blacks], k));
        out.extend(dots.iter().map(|d| {
            let mut w = d.clone();
            w.extend_from_slice(&cross);
            w
        }));
    }
}

/// The state of the enumeration: the chosen permutations, the dot words by their number of
/// dots, the least residual `q`-degree that is wanted and whether it is the only one.
struct Search {
    choice: Vec<usize>,
    dots: Vec<Option<Vec<Word>>>,
    least: i32,
    only: bool,
}

/// The elements `x^e psi_w` (dots at `src`, then a reduced word) from `src` to `tgt` that are of
/// multidegree `deg` up to a Laurent monomial in the parameters, in the order of the words of
/// `hom_basis(grad, src, tgt, deg)` in Python (`mono=None`).  Their normal forms are themselves:
/// they are a basis of the graded piece of `e_src A e_tgt` at the parameters 1.  The red
/// strands must have the same order in `src` and `tgt`: otherwise the words cross two red
/// strands and are 0 in the algebra.  For several degrees use one [`HomSpace`].  Panics if a label
/// occurs more than 8 times, or if there are more than [`MAX_STRANDS`] strands.
pub fn hom_basis(grad: &Multigrading, src: &[Strand], tgt: &[Strand], deg: &Deg) -> Vec<Word> {
    // most of the empty answers, without the tables
    if grad.defect(deg) != 0 {
        return Vec::new();
    }
    HomSpace::new(grad, src, tgt).map_or_else(Vec::new, |h| h.basis(grad, deg))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dynkin::MinusculeWeight;
    use Strand::{Black as B, Red as R};

    #[test]
    fn reduced_words() {
        let codes = |w: Word| w.iter().map(|o| o.code()).collect::<Vec<_>>();
        assert_eq!(codes(reduced_word(&[0, 1, 2], &[2, 1, 0])), [0, 1, 0]);
        assert_eq!(codes(reduced_word(&[0, 1, 2], &[2, 0, 1])), [1, 0]);
        assert_eq!(codes(reduced_word(&["a", "b"], &["a", "b"])), [0u8; 0]);
    }

    #[test]
    fn endomorphisms_of_two_strands() {
        let wt = MinusculeWeight::new('A', 3, 2).unwrap();
        let grad = Multigrading::new(&wt, &[2, 2]);
        let st = [B(1), B(1)];
        // degree 0: the identity, and a dot times the crossing (up to the parameter `r_1`)
        let id = hom_basis(&grad, &st, &st, &Deg::ZERO);
        let word = |v: &[Op]| Word::from_slice(v);
        let (x, y, c) = (Op::dot(0), Op::dot(1), Op::cross(0));
        assert_eq!(id, [word(&[]), word(&[x, c]), word(&[y, c])]);
        let cross = hom_basis(&grad, &st, &st, &grad.cross(st[0], st[1]));
        assert_eq!(cross, [word(&[c])]);
    }

    #[test]
    fn words_from_strands() {
        let wt = MinusculeWeight::new('A', 3, 2).unwrap();
        let grad = Multigrading::new(&wt, &[2, 2]);
        let src = [R(0), B(2), B(1), B(3), B(2), R(1)];
        let tgt = [B(2), R(0), B(3), B(2), R(1), B(1)];
        let space = HomSpace::new(&grad, &src, &tgt).unwrap();
        let mut count = 0;
        for dots in 0..3 {
            let mut deg = space.base;
            for p in 1..=dots {
                deg += grad.ops(&src, &[Op::dot(p)]);
            }
            for w in space.basis(&grad, &deg) {
                let (pos, dots) = strands_of(src.len(), &w);
                assert_eq!(basis_word(&pos, &dots), w);
                assert_eq!(space.dots_of(&grad, &src, &deg, &pos), Some(dots.len()));
                count += 1;
            }
        }
        assert!(count > 20);
    }

    #[test]
    fn numbers_of_dots() {
        let wt = MinusculeWeight::new('E', 6, 1).unwrap();
        let grad = Multigrading::new(&wt, &[1, 6]);
        let src: Vec<_> = [4, 3, 1, 5, 4, 2, 4, 3].map(B).into_iter().chain([R(0)]).collect();
        let mut count = [0; 3];
        // cyclic rotations and, as degrees, those of all words of one crossing pattern
        for turn in 0..src.len() {
            let mut tgt = src.clone();
            tgt.rotate_left(turn);
            let space = HomSpace::new(&grad, &src, &tgt).unwrap();
            for dots in 0..3 {
                let mut deg = space.base;
                for p in 0..dots {
                    deg += grad.ops(&src, &[Op::dot(p)]);
                }
                let all = space.basis(&grad, &deg);
                for (k, count) in count.iter_mut().enumerate() {
                    let dots = |w: &Word| w.iter().filter(|o| o.is_dot()).count();
                    let filtered: Vec<_> = all.iter().filter(|w| dots(w) == k).cloned().collect();
                    *count += filtered.len();
                    assert_eq!(space.basis_with_dots(&grad, &deg, k), filtered);
                }
                // the steps of a lifting give every word once
                let steps = (0..LEAF_STAGES).flat_map(|s| space.basis_step(&grad, &deg, s));
                let (mut steps, mut all) = (steps.collect::<Vec<_>>(), all);
                steps.sort_unstable();
                all.sort_unstable();
                assert_eq!(steps, all);
            }
        }
        assert!(count.iter().all(|&c| c > 20), "{count:?}");
    }
}
