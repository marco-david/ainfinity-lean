//! The triangular lifting of `blockcube/lifting.rs` on small blocks, forced for every vertex
//! with a linear system: the differential squares to zero.  And the triangular lifting of
//! `cone/lift.rs` for the components between the cubes: the cone squares to zero.

use klrw_gen::blockcube::{BlockCube, Method, Run, Side, Tables, LIFTED, TRIVIAL};
use klrw_gen::cone::Cone;
use klrw_gen::{cup_data, MinusculeWeight, Multigrading};

/// Without and with normalized leading components; the smaller number of lifted vertices (it
/// depends on the choices for the vertices before).
fn check(typ: char, rank: usize, k: usize, max: usize) -> usize {
    let count = |normalize| check_with(typ, rank, k, max, normalize);
    count(false).min(count(true))
}

/// The blocks of all weights with at most `max` strands; returns the number of lifted vertices.
fn check_with(typ: char, rank: usize, k: usize, max: usize, normalize: bool) -> usize {
    let wt = MinusculeWeight::new(typ, rank, k).unwrap();
    let grad = Multigrading::new(&wt, &[wt.k, wt.dual]);
    let run = Run { method: Method::LiftingOnly, normalize, ..Run::default() };
    let (mut tables, mut lifted) = (Tables::new(), 0);
    let mut words = Vec::new();
    for (mu, _) in &wt.weights {
        words.push((Side::Left, wt.chain_up(mu)));
        words.push((Side::Right, wt.chain_down(mu)));
    }
    words.retain(|w| (1..=max).contains(&w.1.len()));
    words.sort_by_key(|w| w.1.len());
    for (side, word) in words {
        let (cube, stat) = BlockCube::new(&wt, &grad, side, &word, &mut tables, &run).unwrap();
        assert_eq!(stat.vertices(), stat.stages[LIFTED].vertices + stat.stages[TRIVIAL].vertices);
        assert_eq!(cube.square_defects(), 0, "{side:?} {word:?}");
        if normalize {
            assert_eq!(cube.leading_defects(), 0, "{side:?} {word:?}");
        }
        lifted += stat.stages[LIFTED].vertices;
    }
    lifted
}

#[test]
fn blocks_of_type_a() {
    assert!(check('A', 5, 3, 9) > 100);
}

#[test]
fn blocks_of_type_d() {
    assert!(check('D', 4, 1, 6) > 20);
    assert!(check('D', 5, 5, 10) > 100);
}

#[test]
fn blocks_of_type_e() {
    assert!(check('E', 6, 1, 9) > 100);
}

/// The cone of a cup state with the components between the cubes by the triangular lifting;
/// returns the numbers of summands and of components between the cubes.  The first number is the
/// number of weights times `2^strands`.  The second number is recorded from a run: it depends on
/// the choices of the lifting, and may change with them.  The proper test is `Cone::check`.
fn lifted_cone(typ: char, rank: usize, k: usize, state: &str, by_need: bool) -> (usize, usize) {
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens).unwrap();
    let run = Run { lift_cone: true, by_need, ..Run::default() };
    let cone = Cone::new(&wt, &seq, usize::MAX, &run, |_| ()).unwrap();
    cone.check().unwrap();
    (cone.len(), cone.count().1)
}

#[test]
fn lifted_cones() {
    assert_eq!(lifted_cone('A', 2, 1, "W1 V1 V2 W2", false), (12, 12));
    assert_eq!(lifted_cone('A', 3, 2, "W2 V2 V1 V3 V2 W2", false), (96, 250));
    assert_eq!(lifted_cone('D', 4, 1, "W1 V1 V2 V4 V3 V2 V1 W1", false), (512, 2506));
    assert_eq!(lifted_cone('A', 4, 2, "W2 V2 V1 V3 V2 V4 V3 W3", false), (640, 3423));
}

#[test]
fn cones_lifted_by_need() {
    assert_eq!(lifted_cone('A', 2, 1, "W1 V1 V2 W2", true), (12, 12));
    assert_eq!(lifted_cone('A', 3, 2, "W2 V2 V1 V3 V2 W2", true), (96, 250));
    assert_eq!(lifted_cone('D', 4, 1, "W1 V1 V2 V4 V3 V2 V1 W1", true), (512, 2511));
    assert_eq!(lifted_cone('A', 4, 2, "W2 V2 V1 V3 V2 V4 V3 W3", true), (640, 3365));
}

/// The cone of a cup state by need: the numbers of components between the cubes and of unknowns
/// of all systems, which is taken from the lines of the log.  Both are recorded from a run.  The
/// second number changes when the rounds of the division ask for other words, when the search
/// for the words near those that are left is not made, or when the basis words come in much
/// smaller batches.  The two cones use only the first batch of the words without dots: the later
/// steps of the basis words and the return to the division are not tested here.
fn unknowns_by_need(typ: char, rank: usize, k: usize, state: &str) -> (usize, usize) {
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens).unwrap();
    let run = Run { lift_cone: true, by_need: true, ..Run::default() };
    let mut unknowns = 0;
    let count = |line: &str| {
        let words: Vec<&str> = line.split_whitespace().collect();
        let at = words.iter().position(|w| *w == "candidate").unwrap();
        unknowns += words[at - 1].parse::<usize>().unwrap();
    };
    let cone = Cone::new(&wt, &seq, usize::MAX, &run, count).unwrap();
    cone.check().unwrap();
    (cone.count().1, unknowns)
}

#[test]
fn unknowns_of_cones_by_need() {
    // 27 systems of the first cone are solved only with basis words that division does not give
    assert_eq!(unknowns_by_need('A', 5, 2, "W2 V2 V1 V3 V2 V4 V3 V5 V4 W4"), (35680, 52784));
    assert_eq!(unknowns_by_need('D', 5, 1, "W1 V1 V2 V3 V5 V4 V3 V2 V1 W1"), (19806, 26135));
}
