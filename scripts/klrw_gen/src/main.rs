//! Command line of the crate: the cubes of blocks and the cone of cubes (`cli.rs`), and the
//! differential tests of the core against the Python reference and its benchmarks, both on the
//! fixture files of `tests/make_fixtures.py`.

mod cli;

use klrw_gen::*;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fmt::Debug;
use std::hint::black_box;
use std::time::Instant;

/// How many mismatches of each test are printed in full.
const SHOWN: usize = 3;

type Terms = Vec<(Vec<u8>, i64)>;

#[derive(Deserialize)]
struct Fixture {
    case: String,
    weight: Option<WeightData>,
    #[serde(default)]
    algebra: Vec<AlgebraData>,
    #[serde(default)]
    solver: Vec<SolverData>,
}

#[derive(Deserialize)]
struct WeightData {
    typ: char,
    rank: usize,
    k: usize,
    top: Vec<i8>,
    bottom: Vec<i8>,
    dual: u8,
    weights: Vec<(Vec<i8>, u32)>,
    linear_extension: Vec<Vec<i8>>,
    chains: Vec<(Vec<i8>, Vec<u8>, Vec<u8>)>,
    cup: Vec<u8>,
    sequences: Vec<(Vec<i8>, Vec<u8>, Vec<u8>)>,
}

#[derive(Deserialize)]
struct AlgebraData {
    red_labels: Vec<u8>,
    nf: Vec<NfData>,
    mul: Vec<MulData>,
    grading: GradingData,
    hom_basis: Vec<HomData>,
}

#[derive(Deserialize)]
struct NfData {
    src: Vec<i16>,
    word: Vec<u8>,
    /// The length of the first factor of a product, `-1` for a random word.
    cut: i64,
    ans: Terms,
    python_us: f64,
}

#[derive(Deserialize)]
struct MulData {
    src: Vec<i16>,
    x: Terms,
    y: Terms,
    ans: Terms,
}

type PairData = (usize, usize, Vec<(usize, i16)>);

#[derive(Deserialize)]
struct GradingData {
    ops: Vec<(Vec<i16>, Vec<u8>, Vec<i16>)>,
    monomial: Vec<(Vec<i16>, bool)>,
    pair_tables: Vec<(Vec<i16>, Vec<PairData>)>,
}

#[derive(Deserialize)]
struct HomData {
    src: Vec<i16>,
    tgt: Vec<i16>,
    deg: Vec<i16>,
    ans: Vec<Vec<u8>>,
    python_us: f64,
}

#[derive(Deserialize)]
struct SolverData {
    columns: Vec<Sparse>,
    rhs: Sparse,
    solve: Option<Sparse>,
    kernel: Vec<Sparse>,
    reduced: Option<Sparse>,
}

fn state(v: &[i16]) -> State {
    let strand = |&x: &i16| match x {
        1.. => Strand::Black(x as u8),
        _ => Strand::Red((-1 - x) as u8),
    };
    v.iter().map(strand).collect()
}

fn word(v: &[u8]) -> Word {
    v.iter().map(|&x| Op::from_code(x)).collect()
}

/// The terms in the order of the fixture, which must be the sorted one.
fn terms(v: &Terms) -> Vec<(Word, i64)> {
    v.iter().map(|(w, c)| (word(w), *c)).collect()
}

/// The numbers of inputs and mismatches of each test.
#[derive(Default)]
struct Report(BTreeMap<String, (usize, usize)>);

impl Report {
    fn check<T: PartialEq + Debug>(
        &mut self,
        test: &str,
        input: impl FnOnce() -> String,
        got: T,
        expected: T,
    ) {
        let count = self.0.entry(test.to_string()).or_default();
        count.0 += 1;
        if got != expected {
            count.1 += 1;
            if count.1 <= SHOWN {
                let input = input();
                println!("MISMATCH {test}\n  input {input}\n  rust {got:?}\n  python {expected:?}");
            }
        }
    }
}

fn check_weight(rep: &mut Report, w: &WeightData) -> MinusculeWeight {
    let list = |v: &[i8]| v.to_vec();
    let name = || format!("{}{} w{}", w.typ, w.rank, w.k);
    let wt = MinusculeWeight::new(w.typ, w.rank, w.k).expect("a minuscule weight");
    rep.check(
        "1 top, bottom, dual",
        name,
        (list(&wt.top), list(&wt.bottom), wt.dual),
        (w.top.clone(), w.bottom.clone(), w.dual),
    );
    let weights = wt.weights.iter().map(|(mu, h)| (list(mu), *h)).collect::<Vec<_>>();
    rep.check("1 weights", name, weights, w.weights.clone());
    let order = wt.linear_extension().iter().map(|mu| list(mu)).collect::<Vec<_>>();
    rep.check("1 linear_extension", name, order, w.linear_extension.clone());
    for (mu, down, up) in &w.chains {
        let nu = Weight::from_slice(mu);
        let got = (wt.chain_down(&nu), wt.chain_up(&nu));
        rep.check("1 chain_down, chain_up", || format!("{mu:?}"), got, (down.clone(), up.clone()));
    }
    let mut tokens = vec![format!("W{}", w.k)];
    tokens.extend(w.cup.iter().map(|c| format!("V{c}")));
    tokens.push(format!("W{}", w.dual));
    let tokens: Vec<&str> = tokens.iter().map(|s| s.as_str()).collect();
    let cup = cup_data(w.typ, w.rank, Some(w.k), &tokens).map(|x| x.1);
    rep.check("1 cup_data", name, cup, Ok(w.cup.clone()));
    let seqs = sequences(&wt, &w.cup)
        .into_iter()
        .map(|s| (list(&s.weight), s.left, s.right))
        .collect::<Vec<_>>();
    rep.check("1 sequences", name, seqs, w.sequences.clone());
    wt
}

fn check_algebra(rep: &mut Report, wt: &MinusculeWeight, a: &AlgebraData) {
    let labels = &a.red_labels;
    let mut alg = Algebra::new(&wt.diagram, labels);
    for t in &a.nf {
        let (src, w) = (state(&t.src), word(&t.word));
        let test = if t.cut < 0 { "2a nf of random words" } else { "2b nf of products" };
        let got = alg.nf(&src, &w).into_terms();
        rep.check(test, || format!("labels {labels:?} {src:?} {w:?}"), got, terms(&t.ans));
        if t.cut >= 0 {
            let mid = &w[..t.cut as usize];
            let y = &w[t.cut as usize..];
            let y = Elt::from_terms(vec![(Word::from_slice(y), 1)]);
            let x = Elt::from_terms(vec![(Word::from_slice(mid), 1)]);
            let got = alg.mul(&src, &x, &y).into_terms();
            rep.check("2b the same as mul", || format!("{src:?} {x:?} {y:?}"), got, terms(&t.ans));
        }
    }
    for t in &a.mul {
        let src = state(&t.src);
        let (x, y) = (Elt::from_terms(terms(&t.x)), Elt::from_terms(terms(&t.y)));
        let input = || format!("labels {labels:?} {src:?} {x:?} {y:?}");
        let got = alg.mul(&src, &x, &y);
        // `mul_into`: x y - 2 x y + x y = 0, and the word-by-word sum
        let mut acc = got.clone();
        alg.mul_into(&src, &x, &y, &mut acc, -2);
        alg.mul_into(&src, &x, &y, &mut acc, 1);
        rep.check("3 mul_into", input, acc, Elt::new());
        let concat = x.iter().flat_map(|(v, c)| {
            y.iter().map(move |(w, d)| ([v.as_slice(), w.as_slice()].concat(), c * d))
        });
        let concat: Vec<(Vec<Op>, i64)> = concat.collect();
        let sum = alg.element(&src, concat.iter().map(|(w, c)| (w.as_slice(), *c)));
        rep.check("3 element", input, sum.into_terms(), terms(&t.ans));
        rep.check("3 mul", input, got.into_terms(), terms(&t.ans));
    }
    let grad = Multigrading::new(wt, labels);
    for (src, w, deg) in &a.grading.ops {
        let (src, w) = (state(src), word(w));
        let got = grad.ops(&src, &w).as_slice()[..grad.size()].to_vec();
        rep.check("4 ops", || format!("labels {labels:?} {src:?} {w:?}"), got, deg.clone());
    }
    for (deg, ans) in &a.grading.monomial {
        let got = grad.monomial_exists(&Deg::from_slice(deg));
        let test = if *ans { "4 monomial_exists (true)" } else { "4 monomial_exists (false)" };
        rep.check(test, || format!("labels {labels:?} {deg:?}"), got, *ans);
    }
    for (src, table) in &a.grading.pair_tables {
        let src = state(src);
        let got: Vec<PairData> =
            grad.pair_table(&src).into_iter().map(|(p, q, e)| (p, q, e.to_vec())).collect();
        rep.check("4 pair_table", || format!("labels {labels:?} {src:?}"), got, table.clone());
    }
    for t in &a.hom_basis {
        let (src, tgt) = (state(&t.src), state(&t.tgt));
        let deg = Deg::from_slice(&t.deg);
        let got = hom_basis(&grad, &src, &tgt, &deg);
        let test = if t.ans.is_empty() { "5 hom_basis (empty)" } else { "5 hom_basis (nonempty)" };
        rep.check(
            test,
            || format!("labels {labels:?} {src:?} {tgt:?} {deg:?}"),
            got,
            t.ans.iter().map(|w| word(w)).collect(),
        );
    }
}

fn check_solver(rep: &mut Report, tests: &[SolverData]) {
    for t in tests {
        let input = || format!("{:?} {:?}", t.columns, t.rhs);
        let solver = IntSolver::new(&t.columns);
        let solve = if t.solve.is_some() { "6 solve (solvable)" } else { "6 solve (unsolvable)" };
        rep.check(solve, input, solver.solve(&t.rhs), t.solve.clone());
        rep.check("6 kernel", input, solver.kernel(), t.kernel.clone());
        rep.check("6 solve_reduced", input, solve_reduced(&t.columns, &t.rhs), t.reduced.clone());
    }
}

fn read(path: &str) -> Result<Fixture, String> {
    let text = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    serde_json::from_slice(&text).map_err(|e| format!("{path}: {e}"))
}

/// Runs all tests of a fixture file; true if all pass.
fn selftest(path: &str) -> Result<bool, String> {
    let fix = read(path)?;
    let mut rep = Report::default();
    if let Some(w) = &fix.weight {
        let wt = check_weight(&mut rep, w);
        for a in &fix.algebra {
            check_algebra(&mut rep, &wt, a);
        }
    }
    check_solver(&mut rep, &fix.solver);
    let (all, bad) = rep.0.values().fold((0, 0), |s, c| (s.0 + c.0, s.1 + c.1));
    for (test, (count, bad)) in &rep.0 {
        let verdict = if *bad == 0 { "ok" } else { "FAILED" };
        println!("{:7} {test:28} {count:6} inputs {bad:6} mismatches  {verdict}", fix.case);
    }
    let verdict = if bad == 0 && all > 0 { "PASS" } else { "FAIL" };
    println!("{:7} {verdict}: {all} checks, {bad} mismatches", fix.case);
    Ok(bad == 0 && all > 0)
}

/// The nanoseconds of each of `n` calls of `f`: the first call, and the fastest of `more`
/// later rounds over all inputs.
fn time(n: usize, more: usize, mut f: impl FnMut(usize)) -> (Vec<f64>, Vec<f64>) {
    let mut round = || -> Vec<f64> {
        (0..n)
            .map(|i| {
                let start = Instant::now();
                f(i);
                start.elapsed().as_nanos() as f64
            })
            .collect()
    };
    let first = round();
    let mut best = vec![f64::INFINITY; n];
    for _ in 0..more {
        best.iter_mut().zip(round()).for_each(|(b, t)| *b = b.min(t));
    }
    (first, best)
}

/// One line of the table: means, the ratio of the means, and the median of the ratios.
fn line(case: &str, what: &str, python_us: &[f64], first: &[f64], best: &[f64]) {
    let n = python_us.len() as f64;
    let mean = |v: &[f64]| v.iter().sum::<f64>() / n;
    let mut ratios: Vec<f64> = python_us.iter().zip(first).map(|(p, r)| p * 1000.0 / r).collect();
    ratios.sort_by(f64::total_cmp);
    println!(
        "{case:7} {what:22} {n:6} {:12.0} {:12.0} {:12.1} {:9.0} {:9.0} {:9.0}",
        mean(first),
        mean(best),
        mean(python_us),
        mean(python_us) * 1000.0 / mean(first),
        ratios[ratios.len() / 2],
        ratios[ratios.len() / 10],
    );
}

fn bench(path: &str) -> Result<(), String> {
    let fix = read(path)?;
    if let Some(w) = &fix.weight {
        let wt = MinusculeWeight::new(w.typ, w.rank, w.k)?;
        for a in &fix.algebra {
            let tests: Vec<&NfData> = a.nf.iter().filter(|t| t.cut >= 0).collect();
            let inputs: Vec<(State, Word)> =
                tests.iter().map(|t| (state(&t.src), word(&t.word))).collect();
            let mut alg = Algebra::new(&wt.diagram, &a.red_labels);
            let (first, best) = time(inputs.len(), 5, |i| {
                black_box(alg.nf(&inputs[i].0, &inputs[i].1));
            });
            let python: Vec<f64> = tests.iter().map(|t| t.python_us).collect();
            line(&fix.case, &format!("nf {:?}", a.red_labels), &python, &first, &best);
            if a.hom_basis.is_empty() {
                continue;
            }
            let grad = Multigrading::new(&wt, &a.red_labels);
            let inputs: Vec<(State, State, Deg)> = a
                .hom_basis
                .iter()
                .map(|t| (state(&t.src), state(&t.tgt), Deg::from_slice(&t.deg)))
                .collect();
            let (first, best) = time(inputs.len(), 5, |i| {
                let (src, tgt, deg) = &inputs[i];
                black_box(hom_basis(&grad, src, tgt, deg));
            });
            let python: Vec<f64> = a.hom_basis.iter().map(|t| t.python_us).collect();
            line(&fix.case, &format!("hom_basis {:?}", a.red_labels), &python, &first, &best);
        }
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(|s| s.as_str()).collect();
    let ok = match args.as_slice() {
        ["selftest", files @ ..] if !files.is_empty() => {
            files.iter().try_fold(true, |ok, path| Ok(selftest(path)? && ok))
        }
        ["bench", files @ ..] if !files.is_empty() => {
            println!(
                "{:7} {:22} {:>6} {:>12} {:>12} {:>12} {:>9} {:>9} {:>9}",
                "case",
                "function",
                "calls",
                "first ns",
                "best ns",
                "python us",
                "speed-up",
                "median",
                "10%"
            );
            files.iter().try_for_each(|path| bench(path)).map(|()| true)
        }
        ["blocks", args @ ..] => cli::blocks(args).map(|()| true),
        ["cone", args @ ..] => cli::cone(args).map(|()| true),
        ["cube", args @ ..] => cli::cube(args).map(|()| true),
        _ => Err(format!(
            "usage:\nklrw_gen selftest FIXTURE.json ...\nklrw_gen bench FIXTURE.json ...\n{}",
            cli::USAGE
        )),
    };
    match ok {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(2);
        }
    }
}
