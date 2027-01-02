//! The chain map that moves a strand from the left end of a block to its right end.

use super::block::{combination, Block, Calculus, Line};
use super::kinds::morphisms;
use super::modular::{Echelon, Vector};
use super::thick::{center, Cosets};
use crate::grading::Deg;
use crate::types::{Elt, Op, Word};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

/// The linear systems for the rows of a chain map from summands with the same object and the same
/// shift: the elements `x` with `x ; d` given.  The unknowns are added when a right side needs
/// them.
struct RowSystem<'a> {
    left: &'a Block,
    target: &'a Block,
    /// The sources of the components to every summand of `target`.
    sources: &'a [Vec<u32>],
    /// The object of the rows, and the degree of an element from it to the state of the target.
    object: u32,
    degree: Deg,
    /// The morphisms to an object of the target with a given shift.
    basis: FxHashMap<(u32, Deg), Vec<Elt>>,
    rows: FxHashMap<(u32, Word), u32>,
    unknowns: Vec<(u32, Elt)>,
    system: Echelon,
    /// The summands whose unknowns are in the system, with the targets of their components.
    seen: FxHashMap<u32, Vec<u32>>,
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
    /// summands to which these have components.
    fn grow(&mut self, calc: &mut Calculus, targets: &[u32]) -> Vec<u32> {
        let object = &self.left.objects[self.object as usize];
        let mut out = FxHashSet::default();
        let mut new: Vec<(usize, u32, Elt)> = Vec::new();
        for b in targets.iter().flat_map(|&c| &self.sources[c as usize]) {
            if let Some(list) = self.seen.get(b) {
                out.extend(list.iter().copied());
                continue;
            }
            let to = &self.target.summands[*b as usize];
            let basis = self.basis.entry((to.object, to.shift)).or_insert_with(|| {
                let y = &self.target.objects[to.object as usize];
                let degree = self.degree - to.shift;
                let normal = degree[0] as i32 + center(&y.runs) - center(&object.runs);
                let cosets = Cosets::new(calc, &object.runs, &y.runs);
                morphisms(calc, object, y, &cosets, normal, Some(&degree))
            });
            for x in basis.iter() {
                let dots = x.terms()[0].0.iter().filter(|o| o.is_dot()).count();
                new.push((dots, *b, x.clone()));
            }
            self.seen.insert(*b, Vec::new());
        }
        // the system prefers the first unknowns: few dots, then few terms
        new.sort_by_key(|(dots, b, x)| (*dots, x.len(), *b));
        for (_, b, x) in new {
            let mut line = Line::new();
            calc.mul_line(&object.state, &x, &self.target.d[b as usize], &mut line, 1);
            let list = self.seen.get_mut(&b).expect("the summand was added");
            list.extend(line.keys().copied());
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
    let left = &*left;
    let mut f = vec![Line::new(); left.len()];
    for (&a, x) in &left.u {
        let st = &left.object(a as usize).state;
        let x = own.mul(st, x, &strand);
        own.mul_line(st, &x, &right.v, &mut f[a as usize], 1);
    }
    let sources = right.sources();
    for h in 1..=left.top() {
        let mut groups: BTreeMap<(u32, Deg), Vec<usize>> = BTreeMap::new();
        for (a, s) in left.summands.iter().enumerate().filter(|(_, s)| s.h == h) {
            groups.entry((s.object, calc.grad.class(&s.shift))).or_default().push(a);
        }
        let groups: Vec<((u32, Deg), Vec<usize>)> = groups.into_iter().collect();
        let rows: Vec<Result<Vec<(usize, Line)>, String>> = groups
            .par_iter()
            .map_init(
                || calc.fresh(),
                |calc, ((object, degree), list)| {
                    let mut system = RowSystem {
                        left,
                        target: right,
                        sources: &sources,
                        object: *object,
                        degree: *degree,
                        basis: FxHashMap::default(),
                        rows: FxHashMap::default(),
                        unknowns: Vec::new(),
                        system: Echelon::default(),
                        seen: FxHashMap::default(),
                    };
                    let state = &left.objects[*object as usize].state;
                    let row = |&a: &usize| {
                        let mut goal = Line::new();
                        for (&b, x) in &left.d[a] {
                            calc.mul_line(state, x, &f[b as usize], &mut goal, 1);
                        }
                        if goal.is_empty() {
                            return Ok((a, goal));
                        }
                        let row = system.solve(calc, &goal);
                        row.map(|r| (a, r)).ok_or(format!("no lift of the summand {a}, degree {h}"))
                    };
                    list.iter().map(row).collect()
                },
            )
            .collect();
        for group in rows {
            group?.into_iter().for_each(|(a, row)| f[a] = row);
        }
    }
    Ok(f)
}
