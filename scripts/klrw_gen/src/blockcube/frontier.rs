//! The frontier method of Python: the components of a vertex by one linear system over a growing
//! set of targets, with candidates that are taken in stages.

use super::stats::Clock;
use super::{binary, digits, BlockCube, Entry, Method, Run, Vertex};
use crate::algebra::Algebra;
use crate::basis::{permutations, reduced_word, HomSpace};
use crate::system::System;
use crate::types::{Elt, Op, Word};
use rustc_hash::FxHashSet;

/// The components of a vertex that the frontier method found.
pub(super) struct Found {
    /// The stage and the step that solved the system.
    pub(super) stage: usize,
    pub(super) step: usize,
    /// The number of unknowns of the system.
    pub(super) unknowns: usize,
    /// The components to be added to the uncorrected one; a target can occur several times.
    pub(super) components: Vec<Entry>,
    /// The description of a solution of a late stage, if it is wanted.
    pub(super) text: Option<String>,
}

/// The unknowns of a search so far: the target with the element, and their system.
#[derive(Default)]
struct Search {
    cands: Vec<(u32, Elt)>,
    system: System,
    words: FxHashSet<(u32, Word)>,
}

/// A word as text, `c3 d0 ...`.
pub(super) fn word_text(word: &[Op]) -> String {
    word.iter().map(|o| format!("{o:?}")).collect::<Vec<_>>().join(" ")
}

impl BlockCube<'_> {
    /// Searches the components of the vertex `v` with the defect `flat`; `None` if no stage of the
    /// run has a solution.
    pub(super) fn search(
        &self,
        alg: &mut Algebra,
        v: &Vertex,
        flat: &[Entry],
        run: &Run,
        clock: &mut Clock,
    ) -> Option<Found> {
        // At each set of targets: swaps, all matchings, the basis elements without dots, those
        // with one dot; the full basis only if all four fail.  Or only the first two of them.
        let searches: &[&[usize]] = match run.method {
            Method::Lifting if run.swaps_only => &[&[0]],
            Method::Lifting => &[&[0, 1]],
            Method::Frontier => &[&[0, 1, 2, 3], &[4]],
            Method::LiftingOnly => &[],
        };
        searches.iter().find_map(|stages| self.search_stages(alg, v, flat, stages, run, clock))
    }

    /// One search with the candidates of the given stages at each set of targets.
    fn search_stages(
        &self,
        alg: &mut Algebra,
        v: &Vertex,
        flat: &[Entry],
        stages: &[usize],
        run: &Run,
        clock: &mut Clock,
    ) -> Option<Found> {
        let mut search = Search::default();
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        // the vertices are recovered from their keys, which are involutive
        let mut frontier: FxHashSet<u32> = flat.iter().map(|e| self.key(e.0)).collect();
        for step in 1..=run.frontier_steps() {
            let new = frontier.difference(&seen);
            let mut targets: Vec<u32> = new.flat_map(|&c| self.incoming(c, v.j + 1)).collect();
            targets.sort_unstable_by_key(|&b| self.key(b));
            targets.dedup();
            seen.extend(&frontier);
            for &stage in stages {
                let before = search.system.len();
                self.extend(alg, v, &targets, stage, &mut search, clock);
                let system = &search.system;
                if system.len() == before {
                    // without new unknowns there still is no solution
                    continue;
                }
                let sol = system.solve(flat, false);
                clock.lap(|t| &mut t.solver);
                let describe = run.progress > 0 && stage >= 2;
                if describe {
                    eprintln!(
                        "  vertex {}, stage {stage}, step {step}: {} targets, {} unknowns, \
                         {} rows, {}; so far {}",
                        binary(v.s, self.word.len() - v.j - 1),
                        targets.len(),
                        system.len(),
                        system.rows(),
                        if sol.is_some() { "solved" } else { "no solution" },
                        clock.times
                    );
                }
                let Some(sol) = sol else { continue };
                let component = |&(k, c): &(u32, i64)| {
                    let (b, mut x) = search.cands[k as usize].clone();
                    x.scale(c);
                    (b, x)
                };
                return Some(Found {
                    stage,
                    step,
                    unknowns: system.len(),
                    components: sol.iter().map(component).collect(),
                    text: describe.then(|| self.describe(v, stage, &search.cands, &sol)),
                });
            }
            frontier = search.system.targets().into_iter().map(|c| self.key(c)).collect();
        }
        None
    }

    /// Adds the unknowns of one stage from the vertex `v` to the `targets` to the system; `extend`
    /// in Python.
    fn extend(
        &self,
        alg: &mut Algebra,
        v: &Vertex,
        targets: &[u32],
        stage: usize,
        search: &mut Search,
        clock: &mut Clock,
    ) {
        for &b in targets {
            let list = self.candidates(v.a, b, stage);
            clock.lap(|t| &mut t.candidates);
            for w in list {
                if (b == v.low && w == v.ops) || !search.words.insert((b, w.clone())) {
                    continue;
                }
                let x = alg.element(&v.src, [(w.as_slice(), 1)]);
                let first = alg.first_factor(&v.src, x.words(), 0);
                search.system.push(
                    self.outgoing_from(b, v.j + 1)
                        .map(|(c, y, by)| (self.key(c), alg.times(&first, y.iter(), by))),
                );
                search.cands.push((b, x));
            }
            clock.lap(|t| &mut t.products);
        }
    }

    /// The components that a late stage found for a vertex, as text; `describe` in Python.
    fn describe(
        &self,
        v: &Vertex,
        stage: usize,
        cands: &[(u32, Elt)],
        sol: &[(u32, i64)],
    ) -> String {
        let rest = self.word.len() - v.j - 1;
        let name = if stage == 4 { "last stage".into() } else { format!("stage {stage}") };
        let mut lines = vec![format!(
            "{name}: word {}, level {}, vertex {}:",
            digits(&self.word),
            v.j,
            binary(v.s, rest)
        )];
        let mut found: Vec<(u32, i64, &Elt)> =
            sol.iter().map(|&(k, v)| (cands[k as usize].0, v, &cands[k as usize].1)).collect();
        found.sort_by_key(|f| f.0);
        for (t, v, x) in found {
            let terms: Vec<String> =
                x.iter().map(|(w, c)| format!("{c} {}", word_text(w))).collect();
            lines.push(format!("   to {}: {v} * ({})", binary(t, rest), terms.join(" + ")));
        }
        lines.join("\n")
    }

    /// The strands that are bound in `a` but not in `b`, and conversely; `None` if the first are
    /// not one more than the second.
    fn change(&self, a: u32, b: u32) -> Option<(Vec<usize>, Vec<usize>)> {
        let only = |a, b| {
            (0..self.word.len())
                .filter(|&x| self.bound(a, x) && !self.bound(b, x))
                .collect::<Vec<_>>()
        };
        let (removed, added) = (only(a, b), only(b, a));
        (removed.len() == added.len() + 1).then_some((removed, added))
    }

    /// The reduced words from `a` to `b` for the sets of swaps that explain the change from `a`
    /// to `b`: pairs of strands of one colour, one of them bound at the source and the other at
    /// the target, change places; `pairings` and `swap_word` in Python.
    fn swap_words(&self, a: u32, b: u32, out: &mut Vec<Word>) {
        let Some((removed, added)) = self.change(a, b) else { return };
        if added.is_empty() {
            return;
        }
        // the choices of `itertools.product`, the last strand fastest
        let mut choices: Vec<Vec<usize>> = vec![Vec::new()];
        for &y in &added {
            let same = |x: &&usize| self.word[**x] == self.word[y];
            choices = choices
                .iter()
                .flat_map(|c| {
                    let free = removed.iter().filter(same).filter(move |x| !c.contains(x));
                    free.map(move |&x| c.iter().copied().chain([x]).collect())
                })
                .collect();
        }
        for choice in choices {
            let mut change: Vec<u8> = (0..self.word.len() as u8).collect();
            for (&x, &y) in choice.iter().zip(&added) {
                change[x] = y as u8;
                change[y] = x as u8;
            }
            out.extend(self.matching_word(a, b, &change));
        }
    }

    /// The reduced words from `a` to `b` for all matchings of the strands of the colours that
    /// change; `matchings` and `matching_word` in Python.
    fn matching_words(&self, a: u32, b: u32, out: &mut Vec<Word>) {
        let Some((removed, added)) = self.change(a, b) else { return };
        let m = self.word.len();
        let mut colours: Vec<u8> = removed.iter().chain(&added).map(|&x| self.word[x]).collect();
        colours.sort_unstable();
        colours.dedup();
        let groups: Vec<Vec<usize>> =
            colours.iter().map(|&c| (0..m).filter(|&x| self.word[x] == c).collect()).collect();
        let mut changes: Vec<Vec<u8>> = vec![(0..m as u8).collect()];
        for g in &groups {
            changes = changes
                .iter()
                .flat_map(|change| {
                    permutations(g.len()).iter().map(move |p| {
                        let mut change = change.clone();
                        for (i, &x) in g.iter().enumerate() {
                            change[x] = g[p[i] as usize] as u8;
                        }
                        change
                    })
                })
                .collect();
        }
        for change in changes {
            if change.iter().enumerate().any(|(x, &y)| x != y as usize) {
                out.extend(self.matching_word(a, b, &change));
            }
        }
    }

    /// The reduced word from `a` to `b` in which the strand `change[x]` takes the place of the
    /// strand `x`; `None` if its degree is not that of a component.
    fn matching_word(&self, a: u32, b: u32, change: &[u8]) -> Option<Word> {
        let replace = |mk: u8| change.get(mk as usize).copied().unwrap_or(mk);
        let marks: Vec<u8> = self.marked(b).into_iter().map(replace).collect();
        let ops = reduced_word(&self.marked(a), &marks);
        let deg = self.shift(b) - self.shift(a) - self.grad.ops(&self.state(a), &ops);
        self.grad.monomial_exists(&deg).then_some(ops)
    }

    /// The words of the unknowns from `a` to `b`; `candidates` in Python.
    fn candidates(&self, a: u32, b: u32, stage: usize) -> Vec<Word> {
        let mut out = Vec::new();
        match stage {
            0 => self.swap_words(a, b, &mut out),
            1 => self.matching_words(a, b, &mut out),
            _ => {
                let deg = self.shift(b) - self.shift(a);
                if let Some(space) = HomSpace::new(self.grad, &self.state(a), &self.state(b)) {
                    out = match stage {
                        4 => space.basis(self.grad, &deg),
                        _ => space.basis_with_dots(self.grad, &deg, stage - 2),
                    };
                }
            }
        }
        out
    }
}
