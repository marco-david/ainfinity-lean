//! Blocks that are built one strand at a time: the identities that Lean tests, the numbers of the
//! summands, and wrong data.

use klrw_gen::dynkin::cup_data;
use klrw_gen::strands::block::{Block, Calculus};
use klrw_gen::strands::cancel::reduce;
use klrw_gen::strands::{check, json, Options, Resolution};
use klrw_gen::types::Strand;

/// The resolution of a cup state with all tests.
fn resolution(typ: char, rank: usize, k: usize, state: &str) -> Resolution {
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens).unwrap();
    let options = Options { check: true, max_steps: 0 };
    Resolution::new(&wt, &seq, options, &|_| ()).unwrap()
}

/// The numbers of the summands of the blocks.
fn sizes(r: &Resolution) -> Vec<usize> {
    r.blocks.iter().map(|b| b.retract.small.len()).collect()
}

#[test]
fn blocks_of_small_cases() {
    let sl3 = resolution('A', 2, 1, "W1 V1 V2 W2");
    assert_eq!(sizes(&sl3), [4, 4, 4]);
    let sl4 = resolution('A', 3, 2, "W2 V2 V1 V3 V2 W2");
    assert_eq!(sizes(&sl4).len(), 6);
    assert_eq!(sizes(&sl4).iter().sum::<usize>(), 88);
    let d4 = resolution('D', 4, 1, "W1 V1 V2 V3 V4 V2 V1 W1");
    assert_eq!(d4.towers.len(), 2);
    assert_eq!(sizes(&d4).len(), 8);
    assert!(sizes(&d4).iter().all(|&n| n < 64));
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
    for change in 0..4 {
        let (mut retract, counts) = reduce(&mut calc, &big);
        assert!(counts.parts + counts.whole > 0);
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
