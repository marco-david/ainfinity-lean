//! States with divided powers, and bases of the morphisms between them.
//!
//! A [`Runs`] is a list of runs of neighbouring strands with the same label.  Its idempotent is the
//! product of the primitive idempotents of the nil-Hecke algebras of the runs.  The morphisms
//! between two such idempotents have a basis given by double cosets: tables that say how many
//! strands go from each run to each run, with dots that are symmetric on each such part.
//!
//! *Normalized degrees.*  A run of `m` strands shifts the degree by `m (m - 1) / 2`, such that the
//! graded rank of the endomorphisms of an idempotent is symmetric.  See `docs/plan-type-e.md`,
//! 11.36.

use super::block::Calculus;
use super::modular::times;
use crate::basis::basis_word;
use crate::types::{Elt, State, Strand, Word};
use smallvec::SmallVec;

/// Runs of strands with the same label, from left to right, with their lengths.
pub type Runs = Vec<(Strand, u8)>;

/// The state of the strands.
pub fn expand(runs: &[(Strand, u8)]) -> State {
    runs.iter().flat_map(|&(s, m)| std::iter::repeat_n(s, m as usize)).collect()
}

/// Half of the sum of the numbers `m (m - 1)`, the shift of the normalized degree.
pub fn center(runs: &[(Strand, u8)]) -> i32 {
    runs.iter().map(|&(_, m)| m as i32 * (m as i32 - 1) / 2).sum()
}

/// The first strand of every run.
fn starts(runs: &[(Strand, u8)]) -> SmallVec<[u8; 24]> {
    let ends = runs.iter().scan(0, |p, r| {
        *p += r.1;
        Some(*p)
    });
    ends.zip(runs).map(|(end, r)| end - r.1).collect()
}

/// The idempotent of the runs: in each run the dots `m - 1, ..., 1, 0` and the longest element.
pub fn idempotent(calc: &mut Calculus, runs: &[(Strand, u8)]) -> Elt {
    let (mut pos, mut dots) = (Vec::new(), Vec::new());
    for (&(_, m), p) in runs.iter().zip(starts(runs)) {
        for j in 0..m {
            pos.push(p + m - 1 - j);
            dots.extend(std::iter::repeat_n(p + j, (m - 1 - j) as usize));
        }
    }
    let st = expand(runs);
    let mut e = calc.word(&st, &basis_word(&pos, &dots));
    let square = calc.mul(&st, &e, &e);
    if square != e {
        // the sign of the nil-Hecke relation
        e.map_coefficients(|c| times(c, -1));
        debug_assert!(calc.mul(&st, &e, &e) == e);
    }
    e
}

/// One way to distribute the strands of a label.
struct Choice {
    /// The positions of the strands in the source and in the target.
    at: SmallVec<[(u8, u8); 4]>,
    /// The parts: the first strand in the source and the number of strands.
    parts: SmallVec<[(u8, u8); 4]>,
    /// The least degree of the crossings of the strands of this label with each other, with the red
    /// strands, and with the labels that come later.
    least: i32,
}

/// A black label with its choices.
struct Label {
    strand: Strand,
    choices: Vec<Choice>,
    /// The number of an earlier label that interacts with this one, and the degrees of the
    /// crossings with it, by the choices of the earlier label and then of this one.
    parent: Option<(usize, Vec<i32>)>,
}

/// The double cosets of the runs of two states with the same strands.
///
/// The degree of a double coset is a sum over the labels and over the pairs of labels that
/// interact.  The diagram is a tree, so the least degree is found from the leaves, and the double
/// cosets with at most a given degree are listed without a search.
pub struct Cosets {
    n: usize,
    /// The normalized degree of an empty diagram.
    base: i32,
    /// The black labels, each one after the label that is next to it on the way to the root.
    labels: SmallVec<[Label; 8]>,
    reds: SmallVec<[(u8, u8); 2]>,
}

/// A double coset: the normalized degree without dots, the positions in the target, the parts.
pub struct Coset {
    /// The normalized degree of the diagram without further dots.
    pub degree: i32,
    pos: Vec<u8>,
    parts: Vec<(u8, u8)>,
}

/// A run of a label: its first strand, and its length.
type Place = (u8, u8);

/// Calls `found` with all tables of numbers with the lengths of `a` and `b` as row and column sums.
fn tables(a: &[Place], b: &[Place], found: &mut dyn FnMut(&[u8])) {
    fn go(
        a: &[Place],
        left: u8,
        b: &mut [u8],
        j: usize,
        cur: &mut SmallVec<[u8; 16]>,
        found: &mut dyn FnMut(&[u8]),
    ) {
        if j == b.len() {
            return match a {
                _ if left > 0 => (),
                [] => found(cur),
                [next, rest @ ..] => go(rest, next.1, b, 0, cur, found),
            };
        }
        for k in 0..=left.min(b[j]) {
            b[j] -= k;
            cur.push(k);
            go(a, left - k, b, j + 1, cur, found);
            cur.pop();
            b[j] += k;
        }
    }
    let mut left: SmallVec<[u8; 8]> = b.iter().map(|p| p.1).collect();
    go(&a[1..], a[0].1, &mut left, 0, &mut SmallVec::new(), found);
}

/// Whether two strands cross.
#[inline]
fn cross(x: (u8, u8), y: (u8, u8)) -> bool {
    (x.0 < y.0) != (x.1 < y.1)
}

impl Cosets {
    /// The double cosets from the runs `f` to the runs `t`, which must have the same strands.
    pub fn new(calc: &Calculus, f: &[(Strand, u8)], t: &[(Strand, u8)]) -> Cosets {
        // the runs of every strand, in the order of the first runs
        type Places = (Strand, SmallVec<[Place; 4]>, SmallVec<[Place; 4]>);
        let mut places: SmallVec<[Places; 12]> = SmallVec::new();
        let mut n = 0;
        for &(s, m) in f {
            match places.iter_mut().find(|p| p.0 == s) {
                Some(p) => p.1.push((n, m)),
                None => places.push((s, SmallVec::from_slice(&[(n, m)]), SmallVec::new())),
            }
            n += m;
        }
        let mut end = 0;
        for &(s, m) in t {
            places.iter_mut().find(|p| p.0 == s).expect("the same strands").2.push((end, m));
            end += m;
        }
        assert_eq!(n, end, "the same strands");
        let reds: SmallVec<[Places; 2]> = places.iter().filter(|p| p.0.is_red()).cloned().collect();
        let mut labels: SmallVec<[Label; 8]> = SmallVec::new();
        places.retain(|p| !p.0.is_red());
        while !places.is_empty() {
            let parent = |p: &Places| labels.iter().position(|l| calc.link(l.strand, p.0) != 0);
            let i = places.iter().position(|p| parent(p).is_some()).unwrap_or(0);
            let parent = parent(&places[i]);
            let (strand, a, b) = places.remove(i);
            let walls: SmallVec<[(u8, u8); 2]> = reds
                .iter()
                .filter(|r| calc.link(r.0, strand) != 0)
                .map(|r| (r.1[0].0, r.2[0].0))
                .collect();
            let mut choices = Vec::new();
            tables(&a, &b, &mut |table| choices.push(Choice::new(&a, &b, table, &walls)));
            let parent = parent.map(|k| (k, crossings(&labels[k].choices, &choices)));
            labels.push(Label { strand, choices, parent });
        }
        // the least degrees, from the leaves
        for l in (0..labels.len()).rev() {
            let (before, after) = labels.split_at_mut(l);
            if let Some((k, degrees)) = &after[0].parent {
                let m = after[0].choices.len();
                for (x, row) in before[*k].choices.iter_mut().zip(degrees.chunks(m)) {
                    x.least += after[0].least(Some(row));
                }
            }
        }
        let reds = reds.into_iter().map(|r| (r.1[0].0, r.2[0].0)).collect();
        Cosets { n: n as usize, base: center(t) - center(f), labels, reds }
    }

    /// The least normalized degree of a morphism that is not 0.
    pub fn least(&self) -> i32 {
        let roots = self.labels.iter().filter(|l| l.parent.is_none());
        self.base + roots.map(|l| l.least(None)).sum::<i32>()
    }

    /// The double cosets with at most the given normalized degree.
    pub fn up_to(&self, most: i32) -> Vec<Coset> {
        fn go(
            c: &Cosets,
            degree: i32,
            most: i32,
            chosen: &mut SmallVec<[usize; 8]>,
            out: &mut Vec<Coset>,
        ) {
            if degree > most {
                return;
            }
            let Some(label) = c.labels.get(chosen.len()) else {
                let mut pos = vec![0; c.n];
                let mut parts = Vec::new();
                c.reds.iter().for_each(|&(p, q)| pos[p as usize] = q);
                for (l, &i) in c.labels.iter().zip(chosen.iter()) {
                    l.choices[i].at.iter().for_each(|&(p, q)| pos[p as usize] = q);
                    parts.extend_from_slice(&l.choices[i].parts);
                }
                parts.sort_unstable();
                return out.push(Coset { degree, pos, parts });
            };
            let m = label.choices.len();
            let row = label.parent.as_ref().map(|(k, d)| &d[chosen[*k] * m..][..m]);
            let least = label.least(row);
            for (i, x) in label.choices.iter().enumerate() {
                chosen.push(i);
                go(c, degree - least + x.least + row.map_or(0, |r| r[i]), most, chosen, out);
                chosen.pop();
            }
        }
        let mut out = Vec::new();
        go(self, self.least(), most, &mut SmallVec::new(), &mut out);
        out
    }

    /// The numbers of the elements of a basis of the morphisms with at most the normalized degree
    /// `least`, `least + 2`, ..., up to `most`.
    pub fn numbers(&self, most: i32) -> Vec<i64> {
        if most < self.least() {
            return Vec::new();
        }
        let n = (most - self.least()) as usize / 2 + 1;
        let times = |a: &[i64], b: &[i64]| -> Vec<i64> {
            (0..n).map(|d| (0..=d).map(|i| a[i] * b[d - i]).sum()).collect()
        };
        let one: Vec<i64> = (0..n).map(|d| i64::from(d == 0)).collect();
        // for every choice the numbers of symmetric dots, and of all that belongs to labels that
        // come later and hang on this one, by half of the degree above the least one
        let dots = |x: &Choice| {
            let mut out = one.clone();
            for j in x.parts.iter().flat_map(|p| 1..=p.1 as usize) {
                (j..n).for_each(|d| out[d] += out[d - j]);
            }
            out
        };
        let mut all: Vec<Vec<Vec<i64>>> =
            self.labels.iter().map(|l| l.choices.iter().map(dots).collect()).collect();
        let mut out = one.clone();
        for (l, label) in self.labels.iter().enumerate().rev() {
            let own = std::mem::take(&mut all[l]);
            let sum = |row: Option<&[i32]>| {
                let least = label.least(row);
                let mut out = vec![0; n];
                for (i, (x, numbers)) in label.choices.iter().zip(&own).enumerate() {
                    let above = (x.least + row.map_or(0, |r| r[i]) - least) as usize / 2;
                    (above..n).for_each(|d| out[d] += numbers[d - above]);
                }
                out
            };
            match &label.parent {
                None => out = times(&out, &sum(None)),
                Some((k, degrees)) => {
                    for (x, row) in all[*k].iter_mut().zip(degrees.chunks(own.len())) {
                        *x = times(x, &sum(Some(row)));
                    }
                }
            }
        }
        (1..n).for_each(|d| out[d] += out[d - 1]);
        out
    }

    /// The words `w` for which the elements `e ; w`, with `e` the idempotent of the source, are a
    /// basis of the morphisms of the normalized degree `degree`.
    pub fn words(&self, degree: i32) -> Vec<Word> {
        let mut out = Vec::new();
        for c in self.up_to(degree).iter().filter(|c| (degree - c.degree) % 2 == 0) {
            let mut dots: Vec<u8> = Vec::new();
            for &(p, k) in &c.parts {
                (0..k).for_each(|j| dots.extend(std::iter::repeat_n(p + j, (k - 1 - j) as usize)));
            }
            let mut found = |dots: &[u8]| out.push(basis_word(&c.pos, dots));
            symmetric(&c.parts, 0, i32::MAX, (degree - c.degree) / 2, &mut dots, &mut found);
        }
        out
    }
}

impl Label {
    /// The least degree of a choice, with `row` the degrees of the crossings with the choice for
    /// the earlier label.
    fn least(&self, row: Option<&[i32]>) -> i32 {
        let degree = |(i, x): (usize, &Choice)| x.least + row.map_or(0, |r| r[i]);
        self.choices.iter().enumerate().map(degree).min().expect("a label has a choice")
    }
}

impl Choice {
    /// The choice for a table of the numbers of strands from the runs `a` to the runs `b`.  The
    /// strands of a part cross each other.
    fn new(a: &[Place], b: &[Place], table: &[u8], walls: &[(u8, u8)]) -> Choice {
        let mut out = Choice { at: SmallVec::new(), parts: SmallVec::new(), least: 0 };
        let mut ends: SmallVec<[u8; 4]> = b.iter().map(|r| r.0 + r.1).collect();
        for (&(mut p, _), row) in a.iter().zip(table.chunks(b.len())) {
            for (&k, end) in row.iter().zip(&mut ends).filter(|x| *x.0 > 0) {
                out.parts.push((p, k));
                // the dots on the part
                out.least += k as i32 * (k as i32 - 1);
                for _ in 0..k {
                    *end -= 1;
                    let new = (p, *end);
                    out.least -= 2 * out.at.iter().filter(|x| cross(**x, new)).count() as i32;
                    out.least += walls.iter().filter(|x| cross(**x, new)).count() as i32;
                    out.at.push(new);
                    p += 1;
                }
            }
        }
        out
    }
}

/// The numbers of crossings between two labels.
fn crossings(first: &[Choice], second: &[Choice]) -> Vec<i32> {
    let mut out = Vec::with_capacity(first.len() * second.len());
    for (x, y) in first.iter().flat_map(|x| second.iter().map(move |y| (x, y))) {
        let count = |&p: &(u8, u8)| y.at.iter().filter(|q| cross(p, **q)).count() as i32;
        out.push(x.at.iter().map(count).sum());
    }
    out
}

/// Adds `left` dots in all ways in which the numbers of dots on each part do not increase.
fn symmetric(
    parts: &[(u8, u8)],
    j: u8,
    most: i32,
    left: i32,
    dots: &mut Vec<u8>,
    found: &mut dyn FnMut(&[u8]),
) {
    let Some(&(p, k)) = parts.first() else {
        if left == 0 {
            found(dots);
        }
        return;
    };
    if j == k {
        return symmetric(&parts[1..], 0, i32::MAX, left, dots, found);
    }
    for x in 0..=left.min(most) {
        let len = dots.len();
        dots.extend(std::iter::repeat_n(p + j, x as usize));
        symmetric(parts, j + 1, x, left - x, dots, found);
        dots.truncate(len);
    }
}

/// Whether two strands cannot be exchanged.
fn fixed(calc: &Calculus, a: Strand, b: Strand) -> bool {
    calc.link(a, b) != 0 || (a.is_red() && b.is_red())
}

/// The order of the runs in the least word that arises by exchanges of strands that do not
/// interact.
fn order(calc: &Calculus, runs: &[(Strand, u8)]) -> SmallVec<[usize; 24]> {
    let n = runs.len();
    let before = |i: usize| (0..i).filter(move |&j| fixed(calc, runs[j].0, runs[i].0));
    let before: SmallVec<[u32; 24]> =
        (0..n).map(|i| before(i).fold(0, |m, j| m | 1 << j)).collect();
    let mut left = (1u32 << n) - 1;
    (0..n)
        .map(|_| {
            let free = |&i: &usize| left >> i & 1 == 1 && before[i] & left == 0;
            let next = (0..n).filter(free).min_by_key(|&i| (runs[i].0, i)).expect("a first run");
            left &= !(1 << next);
            next
        })
        .collect()
}

/// The runs in the order of the least word that arises by exchanges of strands that do not
/// interact.
pub fn arranged(calc: &Calculus, runs: &[(Strand, u8)]) -> Runs {
    order(calc, runs).into_iter().map(|i| runs[i]).collect()
}

/// The word of the exchanges that lead to the order of [`arranged`].
pub fn exchange(calc: &Calculus, runs: &[(Strand, u8)]) -> Word {
    let order = order(calc, runs);
    let mut first: SmallVec<[u8; 24]> = SmallVec::from_elem(0, runs.len());
    let mut p = 0;
    for &i in &order {
        first[i] = p;
        p += runs[i].1;
    }
    let pos: Vec<u8> = runs.iter().zip(first).flat_map(|(r, p)| p..p + r.1).collect();
    basis_word(&pos, &[])
}

/// Arranged runs in which runs of the same label with no interacting strand between them are
/// joined.
pub fn merged(calc: &Calculus, runs: &[(Strand, u8)]) -> Runs {
    let mut out = arranged(calc, runs);
    loop {
        let n = out.len();
        let mut i = 0;
        while i < out.len() {
            let (s, _) = out[i];
            let next = (i + 1..out.len()).find(|&j| fixed(calc, out[j].0, s));
            if let Some(j) = next.filter(|&j| !s.is_red() && out[j].0 == s) {
                out[i].1 += out.remove(j).1;
            } else {
                i += 1;
            }
        }
        if out.len() == n {
            return out;
        }
        out = arranged(calc, &out);
    }
}

/// The runs that arise from joined runs by moving one strand to another run of its label, arranged
/// and joined.
pub fn joins(calc: &Calculus, runs: &[(Strand, u8)]) -> Vec<Runs> {
    let mut out = Vec::new();
    for (i, &(label, m)) in runs.iter().enumerate() {
        for j in (0..runs.len()).filter(|&j| j != i && runs[j].0 == label) {
            let mut new = runs.to_vec();
            new[j].1 += 1;
            new[i].1 -= 1;
            new.retain(|r| r.1 > 0);
            out.push(if m == 1 { merged(calc, &new) } else { arranged(calc, &new) });
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}
