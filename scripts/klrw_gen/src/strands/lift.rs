//! The chain map that moves a strand from the left end of a block to its right end.

use super::block::{add_to, combination, is_one, Block, Calculus, Line};
use super::modular::{Echelon, Vector};
use crate::basis::hom_basis;
use crate::grading::Deg;
use crate::types::{Elt, Op, Strand, Word};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

/// The linear system for one row of a chain map: the elements `x` with `x ; d` given.  The unknowns
/// are added when the right side needs them.
struct RowSystem<'a> {
    target: &'a Block,
    /// The sources of the components to every summand of `target`.
    sources: &'a [Vec<u32>],
    /// The state of the row, and the degree of an element from it to the state of the target.
    state: &'a [Strand],
    degree: Deg,
    rows: FxHashMap<(u32, Word), u32>,
    unknowns: Vec<(u32, Elt)>,
    system: Echelon,
    seen: FxHashSet<u32>,
}

impl RowSystem<'_> {
    fn vector(&mut self, line: &Line) -> Vector {
        let mut out = Vector::new();
        for (&c, x) in line {
            for (w, v) in x {
                let next = self.rows.len() as u32;
                out.push((*self.rows.entry((c, w.clone())).or_insert(next), *v));
            }
        }
        out
    }

    /// Adds the unknowns at all summands with a component to one of `targets`, and returns the
    /// other summands to which they have components.
    fn grow(&mut self, calc: &mut Calculus, targets: &[u32]) -> Vec<u32> {
        let mut new: Vec<(usize, u32, Elt)> = Vec::new();
        for b in targets.iter().flat_map(|&c| &self.sources[c as usize]) {
            if !self.seen.insert(*b) {
                continue;
            }
            let to = &self.target.summands[*b as usize];
            for w in hom_basis(&calc.grad, self.state, &to.state, &(self.degree - to.shift)) {
                let dots = w.iter().filter(|o| o.is_dot()).count();
                let x = Elt::from_terms(vec![(w, 1)]);
                new.push((dots, *b, calc.mul(self.state, &x, &to.idem)));
            }
        }
        // the system prefers the first unknowns: few dots, then few terms
        new.sort_by_key(|(dots, b, x)| (*dots, x.len(), *b));
        let mut out = FxHashSet::default();
        for (_, b, x) in new {
            let mut line = Line::new();
            calc.mul_line(self.state, &x, &self.target.d[b as usize], &mut line, 1);
            out.extend(line.keys().copied());
            let column = self.vector(&line);
            self.system.push(self.unknowns.len() as u32, &column);
            self.unknowns.push((b, x));
        }
        let mut out: Vec<u32> = out.into_iter().collect();
        out.sort_unstable();
        out
    }

    /// The row `f` with `f ; d = right`, if there is one.
    fn solve(&mut self, calc: &mut Calculus, right: &Line) -> Option<Line> {
        let vector = self.vector(right);
        let mut done: FxHashSet<u32> = right.keys().copied().collect();
        let mut targets: Vec<u32> = right.keys().copied().collect();
        loop {
            let next = self.grow(calc, &targets);
            if let Some(solution) = self.system.solve(&vector) {
                let mut parts: FxHashMap<u32, Vec<(&Elt, i64)>> = FxHashMap::default();
                for (i, c) in solution {
                    let (b, x) = &self.unknowns[i as usize];
                    parts.entry(*b).or_default().push((x, c));
                }
                return Some(parts.into_iter().map(|(b, p)| (b, combination(p))).collect());
            }
            targets = next.into_iter().filter(|&c| done.insert(c)).collect();
            if targets.is_empty() {
                return None;
            }
        }
    }
}

/// The chain map from `left` to `right` that lifts the diagram in which the first strand of
/// `left.point` moves to the right end, by its rows.  In degree 0 it is `u ; move ; v`.  The
/// shifts of `left` are changed to those of its summands in the cone.  An error if a row cannot be
/// lifted.
pub fn step_map(calc: &Calculus, left: &mut Block, right: &Block) -> Result<Vec<Line>, String> {
    let word: Word = (0..left.point.len() - 1).map(Op::cross).collect();
    let mut own = calc.fresh();
    let strand = own.word(&left.point, &word);
    let base = own.degree(&left.point, &strand);
    left.summands.iter_mut().for_each(|s| s.shift += base);
    let mut f = vec![Line::new(); left.len()];
    for (&a, x) in &left.u {
        let st = &left.summands[a as usize].state;
        let x = own.mul(st, x, &strand);
        own.mul_line(st, &x, &right.v, &mut f[a as usize], 1);
    }
    let sources = right.sources();
    for h in 1..=left.top() {
        let list: Vec<usize> = (0..left.len()).filter(|&a| left.summands[a].h == h).collect();
        let rows: Vec<Result<Line, String>> = list
            .par_iter()
            .map_init(
                || calc.fresh(),
                |calc, &a| {
                    let s = &left.summands[a];
                    let mut goal = Line::new();
                    for (&a2, x) in &left.d[a] {
                        calc.mul_line(&s.state, x, &f[a2 as usize], &mut goal, 1);
                    }
                    if goal.is_empty() {
                        return Ok(goal);
                    }
                    let mut system = RowSystem {
                        target: right,
                        sources: &sources,
                        state: &s.state,
                        degree: s.shift,
                        rows: FxHashMap::default(),
                        unknowns: Vec::new(),
                        system: Echelon::default(),
                        seen: FxHashSet::default(),
                    };
                    let row = system.solve(calc, &goal);
                    let row = row.ok_or(format!("the summand {a} of degree {h} has no lift"))?;
                    if is_one(&s.idem) {
                        return Ok(row);
                    }
                    let mut out = Line::new();
                    row.into_iter().for_each(|(b, x)| {
                        let x = calc.mul(&s.state, &s.idem, &x);
                        add_to(&mut out, b, x, 1)
                    });
                    Ok(out)
                },
            )
            .collect();
        for (a, row) in list.into_iter().zip(rows) {
            f[a] = row?;
        }
    }
    Ok(f)
}
