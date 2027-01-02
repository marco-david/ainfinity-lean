//! Blocks that are built one strand at a time: the identities that Lean tests, the numbers of the
//! summands, and wrong data.

use klrw_gen::dynkin::cup_data;
use klrw_gen::strands::block::{Block, Calculus};
use klrw_gen::strands::cancel::reduce;
use klrw_gen::strands::kinds::split;
use klrw_gen::strands::{check, json, Options, Resolution};
use klrw_gen::types::Strand;

/// The resolution of a cup state with all tests.
fn resolution(typ: char, rank: usize, k: usize, state: &str) -> Resolution {
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens).unwrap();
    let options = Options { check: true, max_steps: 0 };
    Resolution::new(&wt, &seq, options, &|_| ()).unwrap()
}

/// The number of the summands of all blocks.
fn size(r: &Resolution) -> usize {
    r.blocks.iter().map(|b| b.retract.small.len()).sum()
}

/// The numbers of the indecomposable summands, which were first computed in another way: from the
/// dimensions of the spaces of morphisms (`docs/plan-type-e.md`, 11.24).
#[test]
fn numbers_of_pieces() {
    let cases = [
        ('A', 2, 1, "W1 V1 V2 W2", 3, 12),
        ('A', 3, 2, "W2 V2 V1 V3 V2 W2", 6, 100),
        ('D', 4, 1, "W1 V1 V2 V3 V4 V2 V1 W1", 8, 554),
        ('A', 4, 2, "W2 V2 V1 V3 V2 V4 V3 W3", 10, 692),
        ('D', 5, 1, "W1 V1 V2 V3 V4 V5 V3 V2 V1 W1", 10, 2854),
    ];
    for (typ, rank, k, state, blocks, pieces) in cases {
        let r = resolution(typ, rank, k, state);
        assert_eq!((r.blocks.len(), size(&r)), (blocks, pieces), "{typ}{rank}, w{k}");
    }
}

/// No component of the differential goes between equal summands with the same shift, so none has an
/// isomorphism of two pieces as a part.
#[test]
fn blocks_are_minimal() {
    let r = resolution('D', 4, 1, "W1 V1 V2 V3 V4 V2 V1 W1");
    for block in r.blocks.iter().map(|b| &b.retract.small) {
        for (a, row) in block.d.iter().enumerate() {
            let s = &block.summands[a];
            let equal = |b: u32| {
                let t = &block.summands[b as usize];
                (t.object, t.shift) == (s.object, s.shift)
            };
            assert!(!row.keys().any(|&b| equal(b)));
        }
    }
}

#[test]
fn file_for_lean() {
    let r = resolution('A', 3, 2, "W2 V2 V1 V3 V2 W2");
    let mut out = Vec::new();
    json::write(&mut out, "A3, w2", &r).unwrap();
    let value: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(value["maps"].as_array().unwrap().len(), 0);
    let blocks = value["blocks"].as_array().unwrap();
    assert_eq!(blocks.len(), r.blocks.len());
    for (block, written) in r.blocks.iter().zip(blocks) {
        let summands = written["summands"].as_array().unwrap();
        assert_eq!(summands.len(), block.retract.small.len());
        let steps = |side: &str| written[side][1].as_u64().unwrap();
        assert_eq!(steps("fst") + steps("snd"), 4);
        // the towers are as long as the blocks need
        for side in ["fst", "snd"] {
            let tower = &value["towers"][written[side][0].as_u64().unwrap() as usize];
            assert!(tower.as_array().unwrap().len() as u64 >= steps(side));
        }
    }
}

/// The tests reject a retract with one changed sign, and accept it before.
#[test]
fn wrong_retracts() {
    let (wt, _) = cup_data('A', 3, Some(2), &["W2", "V2", "V1", "V3", "V2", "W2"]).unwrap();
    let r = resolution('A', 3, 2, "W2 V2 V1 V3 V2 W2");
    let mut calc = Calculus::new(&wt, [wt.dual, wt.k]);
    let strand = [Strand::Black(r.towers[0].word[3])];
    let small = r.towers[0].block(3);
    let (right, mut left) = (small.place(&[], &strand), small.place(&strand, &[]));
    let map = klrw_gen::strands::lift::step_map(&calc, &mut left, &right).unwrap();
    let big: Block = right.cone(left, &map);
    let pieces = split(&mut calc, &big.objects).unwrap();
    for change in 0..4 {
        let (mut retract, counts) = reduce(&mut calc, &big, &pieces);
        assert!(counts.cancelled > 0);
        check::retract(&calc, &big, &retract).unwrap();
        let line = match change {
            0 => retract.small.d.iter_mut().find(|l| !l.is_empty()).unwrap(),
            1 => retract.f.iter_mut().find(|l| l.len() > 1).unwrap(),
            2 => retract.g.iter_mut().find(|l| l.len() > 1).unwrap(),
            _ => &mut retract.small.v,
        };
        line.values_mut().next().unwrap().map_coefficients(|c| -c);
        assert!(check::retract(&calc, &big, &retract).is_err(), "change {change}");
    }
}
