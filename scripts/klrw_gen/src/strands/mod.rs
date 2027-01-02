//! Blocks that are built one strand at a time (`docs/strand-variant.md`).
//!
//! Every standard module of a minuscule representation has the state `R w_a R w_b` with two words
//! `w_a` and `w_b` of black strands.  This module computes
//!
//! * for both words a [`Tower`] of blocks with one red strand.  A step adds the next strand `i`:
//!   with the block `M` so far, the chain map from `i M` (the strand on the left) to `M i` (the
//!   strand on the right) that lifts the diagram in which `i` moves from the left to the right
//!   ([`lift`]), its cone, and the minimal retract of the cone, the next block;
//! * for every module the minimal retract of the product of its two blocks.
//!
//! For a minimal retract all summands are split into indecomposable pieces ([`kinds`]).  Then only
//! numbers, the components between equal pieces, have to be cancelled, in small matrices
//! ([`contract`]), and they determine the retract ([`cancel`]).  So the summands of all blocks are
//! indecomposable.
//!
//! The components of the differential between the modules are not computed: Lean proves that they
//! exist (`KLRW.Certificate.RawBlockCone.exists_projectiveResolution_of_blocks`).
//!
//! This is the program for large cases; `scripts/klrw_strand_blocks.py` is the one for small
//! cases, with the components between the modules.  The signs and the numbers of the summands
//! before a retract are the same in both, those of Lean.  The retracts differ: the Python program
//! takes its idempotents from a list and does not split a summand that stays, and here the
//! coefficients are residues modulo a prime ([`modular`]).  Nothing here is trusted: Lean checks
//! the file, and [`check`] tests the same identities modulo the prime.

pub mod block;
pub mod cancel;
pub mod check;
pub mod class;
pub mod contract;
pub mod json;
pub mod kinds;
pub mod lift;
pub mod modular;
pub mod thick;

use crate::dynkin::{sequences, MinusculeWeight};
use crate::types::Strand;
use block::{Block, Calculus, Line, Object};
use cancel::{reduce, Counts, Retract};
use check::Cost;
use rayon::prelude::*;
use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::Instant;

/// A step of a tower.
pub struct Step {
    /// The colour of the new strand.
    pub letter: u8,
    /// The chain map by its rows.
    pub map: Vec<Line>,
    /// The next block as a retract of the cone.
    pub retract: Retract,
}

/// The blocks for the beginnings of a word of colours, next to one red strand.
pub struct Tower {
    /// The word.
    pub word: Vec<u8>,
    /// The block without black strands.
    start: Block,
    /// The steps, the first one first.
    pub steps: Vec<Step>,
}

/// The block of a standard module as a retract of the product of two blocks.
pub struct PairBlock {
    /// For both sides the tower and the number of its steps.
    pub parts: [(usize, usize); 2],
    /// The block.
    pub retract: Retract,
}

/// The towers, and the blocks of the standard modules.
pub struct Resolution {
    /// The towers.
    pub towers: Vec<Tower>,
    /// The blocks in the order of the lengths of their second words.
    pub blocks: Vec<PairBlock>,
}

/// How a resolution is computed.
#[derive(Clone, Copy, Default)]
pub struct Options {
    /// Whether the identities are tested.
    pub check: bool,
    /// Only the steps of the towers up to this length, and no blocks; 0 for everything.
    pub max_steps: usize,
}

/// What was done for a retract, as a line of the log.
fn report(
    calc: &Calculus,
    big: &Block,
    r: &Retract,
    counts: Counts,
    check: bool,
    start: Instant,
) -> Result<String, String> {
    let made = start.elapsed().as_secs_f64();
    let small = &r.small;
    let mut line = format!(
        "{} summands of {} kinds from {}, {} pieces, {} pairs cancelled",
        small.len(),
        counts.kinds,
        big.len(),
        counts.pieces,
        counts.cancelled
    );
    let terms = |m: &[Line]| m.iter().flat_map(|l| l.values()).map(|x| x.len()).sum::<usize>();
    line += &format!("; terms of d {}, f {}, g {}", terms(&small.d), terms(&r.f), terms(&r.g));
    let all = [&small.d, &r.f, &r.g].into_iter().flatten().flat_map(|l| l.values());
    let all = all.chain(small.objects.iter().map(|x| &x.idem)).chain(r.h.values());
    match check::denominators(all).ok_or("a number is not a small fraction")? {
        (1, most) => line += &format!(", integers up to {most}"),
        (d, most) => line += &format!(", denominators {d}, numerators up to {most}"),
    }
    if check {
        let Cost { products, pairs } = check::retract(calc, big, r)?;
        line += &format!("; tested with {products} products, {pairs} pairs of terms");
    }
    Ok(line + &format!(" ({made:.2} s of {:.2})", start.elapsed().as_secs_f64()))
}

impl Tower {
    /// The tower for a word, with the red strand number `red`.
    pub fn new(
        calc: &Calculus,
        red: u8,
        word: &[u8],
        options: Options,
        log: &(dyn Fn(String) + Sync),
    ) -> Result<Tower, String> {
        let name: String = word.iter().map(|c| c.to_string()).collect();
        let start = Block::single(vec![Strand::Red(red)]);
        let mut out = Tower { word: word.to_vec(), start, steps: Vec::new() };
        let mut own = calc.fresh();
        for &letter in word {
            let clock = Instant::now();
            let n = out.steps.len();
            let error = |e| format!("tower {name}, step {}: {e}", n + 1);
            let (strand, block) = ([Strand::Black(letter)], out.block(n));
            let (right, mut left) = (block.place(&[], &strand), block.place(&strand, &[]));
            let map = lift::step_map(calc, &mut left, &right).map_err(error)?;
            let lifted = clock.elapsed().as_secs_f64();
            if options.check {
                check::chain_map(calc, &left, &right, &map).map_err(error)?;
            }
            let big = right.cone(left, &map);
            let pieces = kinds::split(&mut own, &big.objects).map_err(error)?;
            let split = clock.elapsed().as_secs_f64() - lifted;
            let (retract, counts) = reduce(&mut own, &big, &pieces);
            let line = report(calc, &big, &retract, counts, options.check, clock).map_err(error)?;
            log(format!(
                "tower {name}, step {}: map {lifted:.2} s, split {split:.2} s, {line}",
                n + 1
            ));
            out.steps.push(Step { letter, map, retract });
        }
        Ok(out)
    }

    /// The block after the first `n` steps.
    pub fn block(&self, n: usize) -> &Block {
        n.checked_sub(1).map_or(&self.start, |i| &self.steps[i].retract.small)
    }
}

/// The words of the modules, with the word of the second red strand last: in the order of the
/// lengths of the second words, as in `scripts/klrw_strand_blocks.py`.
fn module_words(wt: &MinusculeWeight, seq: &[u8]) -> Vec<[Vec<u8>; 2]> {
    let mut out: Vec<[Vec<u8>; 2]> = sequences(wt, seq)
        .into_iter()
        .map(|s| [s.right.into_iter().rev().collect(), s.left])
        .collect();
    out.sort_by_key(|w| w[1].len());
    out
}

impl Resolution {
    /// The towers and blocks for the cup state with the given black strands.  `log` gets a line for
    /// every step and every block.
    pub fn new(
        wt: &MinusculeWeight,
        seq: &[u8],
        options: Options,
        log: &(dyn Fn(String) + Sync),
    ) -> Result<Resolution, String> {
        let calc = Calculus::new(wt, [wt.dual, wt.k]);
        let words = module_words(wt, seq);
        // the two red strands have the same label if the weight is self-dual: one set of towers
        let side = |s: usize| if wt.dual == wt.k { 0 } else { s };
        let mut todo: Vec<(usize, &Vec<u8>)> =
            words.iter().flat_map(|w| [(side(0), &w[0]), (side(1), &w[1])]).collect();
        todo.sort_by_key(|&(s, w)| (s, std::cmp::Reverse(w.len()), w));
        let mut place: BTreeMap<(usize, &[u8]), (usize, usize)> = BTreeMap::new();
        let mut list: Vec<(usize, &[u8])> = Vec::new();
        for (s, w) in todo {
            if !place.contains_key(&(s, &w[..])) {
                list.push((s, w));
                for n in 0..=w.len() {
                    place.entry((s, &w[..n])).or_insert((list.len() - 1, n));
                }
            }
        }
        let limit = if options.max_steps == 0 { usize::MAX } else { options.max_steps };
        let towers: Result<Vec<Tower>, String> = list
            .par_iter()
            .map(|(s, w)| Tower::new(&calc, *s as u8, &w[..w.len().min(limit)], options, log))
            .collect();
        let towers = towers?;
        if options.max_steps != 0 {
            return Ok(Resolution { towers, blocks: Vec::new() });
        }
        let blocks: Result<Vec<PairBlock>, String> = words
            .par_iter()
            .map_init(
                || calc.fresh(),
                |calc, w| {
                    let clock = Instant::now();
                    let parts = [0, 1].map(|s| place[&(side(s), &w[s][..])]);
                    let [first, second] = parts.map(|(t, n)| towers[t].block(n));
                    let second = second_red(second);
                    let big = Block::product(calc, first, &second);
                    let name =
                        w.each_ref().map(|w| w.iter().map(u8::to_string).collect::<String>());
                    let name = format!("block R {} R {}", name[0], name[1]);
                    let pieces =
                        kinds::split(calc, &big.objects).map_err(|e| format!("{name}: {e}"))?;
                    let split = clock.elapsed().as_secs_f64();
                    let (retract, counts) = reduce(calc, &big, &pieces);
                    let line = report(calc, &big, &retract, counts, options.check, clock)
                        .map_err(|e| format!("{name}: {e}"))?;
                    log(format!("{name}: split {split:.2} s, {line}"));
                    Ok(PairBlock { parts, retract })
                },
            )
            .collect();
        Ok(Resolution { towers, blocks: blocks? })
    }
}

/// The block with the red strand named as the second one.
fn second_red(m: &Block) -> Block {
    let name = |s: Strand| if s.is_red() { Strand::Red(1) } else { s };
    let object = |x: &Object| Object {
        runs: x.runs.iter().map(|&(s, m)| (name(s), m)).collect(),
        state: x.state.iter().map(|&s| name(s)).collect(),
        idem: x.idem.clone(),
        whole: x.whole,
        class: x.class.renamed(name),
    };
    Block {
        point: m.point.iter().map(|&s| name(s)).collect(),
        objects: m.objects.iter().map(|x| Arc::new(object(x))).collect(),
        ..m.clone()
    }
}
