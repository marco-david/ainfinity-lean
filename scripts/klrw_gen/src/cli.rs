//! The subcommands `blocks`, `cone` and `cube`.

use klrw_gen::blockcube::{
    stage_text, BlockCube, BlockError, BlockStat, Method, Run, Side, Tables, LIFTED, TRIVIAL,
};
use klrw_gen::cone::Cone;
use klrw_gen::cube::ReflectedBlock;
use klrw_gen::export::{state_str, write_block_json, write_chunks, write_file, write_json};
use klrw_gen::*;
use std::collections::BTreeSet;
use std::str::FromStr;
use std::time::{Duration, Instant};

/// How to call the subcommands.
pub const USAGE: &str = "\
klrw_gen blocks TYPE RANK K [--max M] [--left WORD | --right WORD] [--all] [--dump FILE]
                [--check] [METHOD]
klrw_gen cone TYPE RANK K \"STATE\" [--out FILE] [--chunks DIR [--chunk-bits T]]
                [--max-level L] [--no-check] [--jobs N] [--progress N]
                [--time-limit SECONDS] [--lift]
  --chunks: the cone in several files, for scripts/klrw_cone_chunks.py: for each cube, the
          components from its summands of one homological degree in two files (inside the
          cube, to other cubes); with --chunk-bits T, from 2^T summands that follow each other
  --lift: the components between the cubes by the triangular lifting (for E6), not by the
          systems of scripts/klrw_cone.py
klrw_gen cube TYPE RANK K \"STATE\" --weight W --out PREFIX [--check] [METHOD]
METHOD: [--jobs N] [--progress N] [--time-limit SECONDS] [--steps N] [--matchings]
                [--keep-leading] [--frontier | --lift-only]
  default: swaps at the first set of targets, then the triangular lifting
  --frontier: all stages of scripts/klrw_block_cube.py, for comparison (up to 13 strands)
  --lift-only: the lifting for every vertex with a system, to test it
  --matchings: try all matchings before the lifting; --steps N: N sets of targets
  --keep-leading: the lifting may not use the leading word (a leaf can then fail)";

/// The options with a value that say how the tables of the blocks are computed.
const METHOD_VALUES: &[&str] = &["--jobs", "--progress", "--time-limit", "--steps"];

/// The options without a value that say how the tables of the blocks are computed.
const METHOD_FLAGS: &[&str] = &["--frontier", "--lift-only", "--matchings", "--keep-leading"];

/// The arguments: the positional ones, and the options with their values.
struct Args<'a> {
    positional: Vec<&'a str>,
    options: Vec<(&'a str, &'a str)>,
}

impl<'a> Args<'a> {
    fn parse(args: &[&'a str], values: &[&str], flags: &[&str]) -> Result<Args<'a>, String> {
        let mut out = Args { positional: Vec::new(), options: Vec::new() };
        let mut args = args.iter();
        while let Some(&arg) = args.next() {
            if flags.contains(&arg) {
                out.options.push((arg, ""));
            } else if values.contains(&arg) {
                let value = args.next().ok_or(format!("{arg} needs a value"))?;
                out.options.push((arg, value));
            } else if arg.starts_with("--") {
                return Err(format!("unknown option {arg}\n{USAGE}"));
            } else {
                out.positional.push(arg);
            }
        }
        Ok(out)
    }

    fn get(&self, name: &str) -> Option<&'a str> {
        self.options.iter().rev().find(|o| o.0 == name).map(|o| o.1)
    }

    fn number<T: FromStr>(&self, name: &str, default: T) -> Result<T, String> {
        self.get(name).map_or(Ok(default), |v| v.parse().map_err(|_| format!("{name}: {v}?")))
    }

    /// The type, the rank and the number of the minuscule weight.
    fn case(&self) -> Result<(char, usize, usize), String> {
        let bad = || format!("a type, a rank and a weight are needed\n{USAGE}");
        let [typ, rank, k, ..] = self.positional[..] else { return Err(bad()) };
        Ok((typ.parse().map_err(|_| bad())?, number(rank)?, number(k)?))
    }

    /// The options of `METHOD_VALUES` and `METHOD_FLAGS`.
    fn run(&self, start: Instant) -> Result<Run, String> {
        let limit = self.get("--time-limit").map(|_| self.number("--time-limit", 0.0));
        let method = match (self.get("--frontier"), self.get("--lift-only")) {
            (None, None) => Method::Lifting,
            (Some(_), None) => Method::Frontier,
            (None, Some(_)) => Method::LiftingOnly,
            _ => return Err("--frontier and --lift-only exclude each other".into()),
        };
        Ok(Run {
            method,
            steps: self.number("--steps", 0)?,
            swaps_only: self.get("--matchings").is_none(),
            normalize: self.get("--keep-leading").is_none(),
            lift_cone: false,
            progress: self.number("--progress", 0)?,
            deadline: limit.transpose()?.map(|s| start + Duration::from_secs_f64(s)),
        })
    }

    /// Runs `f` with the number of threads of the option `--jobs`.
    fn in_pool<T: Send>(&self, f: impl FnOnce() -> T + Send) -> Result<T, String> {
        let jobs = self.number("--jobs", 1)?;
        let pool = rayon::ThreadPoolBuilder::new().num_threads(jobs).build();
        Ok(pool.map_err(|e| e.to_string())?.install(f))
    }
}

fn number(text: &str) -> Result<usize, String> {
    text.parse().map_err(|_| format!("not a number: {text}"))
}

/// The words of the blocks of all weights, sorted as in Python: pairs of a left and a right word
/// of which one is empty.
fn all_blocks(typ: char, rank: usize, wt: &MinusculeWeight) -> Result<Vec<[Vec<u8>; 2]>, String> {
    let mut tokens = vec![format!("W{}", wt.k)];
    tokens.extend(wt.chain_down(&wt.top).iter().map(|c| format!("V{c}")));
    tokens.push(format!("W{}", wt.dual));
    let tokens: Vec<&str> = tokens.iter().map(|t| t.as_str()).collect();
    let (_, seq) = cup_data(typ, rank, Some(wt.k as usize), &tokens)?;
    let mut out = BTreeSet::new();
    for s in sequences(wt, &seq) {
        out.insert((s.left.len(), [s.left, vec![]]));
        out.insert((s.right.len(), [vec![], s.right]));
    }
    Ok(out.into_iter().filter(|b| b.0 > 0).map(|b| b.1).collect())
}

/// The table of the stages, for the statistics.
fn print_stages(stat: &BlockStat) {
    let names =
        ["swaps", "all matchings", "no dots", "one dot", "last stage", "lifting", "no system"];
    println!(
        "  {:14} {:>8} {:>10} {:>10} {:>10} {:>10} {:>10} {:>11} {:>8}",
        "stage",
        "vertices",
        "seconds",
        "ms/vertex",
        "candidates",
        "products",
        "solver",
        "columns",
        "largest"
    );
    for i in [TRIVIAL, 0, 1, 2, 3, 4, LIFTED] {
        let s = &stat.stages[i];
        if s.vertices > 0 {
            println!(
                "  {:14} {:8} {:10.2} {:10.3} {:9.2}s {:9.2}s {:9.2}s {:11} {:8}",
                names[i],
                s.vertices,
                s.times.total(),
                1000.0 * s.times.total() / s.vertices as f64,
                s.times.candidates,
                s.times.products,
                s.times.solver,
                s.columns,
                s.largest
            );
        }
    }
    if stat.late_steps > 0 {
        println!("  {} vertices solved after the first step of the frontier", stat.late_steps);
    }
    if stat.lifted.is_empty() {
        return;
    }
    let normalized: usize = stat.lifted.values().map(|s| s.normalized).sum();
    if normalized > 0 {
        println!("  {normalized} leading components normalized");
    }
    println!(
        "  lifting: k = number of bound strands after that of the level\n  {:>2} {:>8} {:>8} \
         {:>27} {:>14} {:>9} {:>9} {:>9} {:>8} {:>9} {:>9} {:>6} {:>6} {:>4}",
        "k",
        "vertices",
        "leaves",
        "by dots 0/1/2/all",
        "largest",
        "cand. s",
        "prod. s",
        "solver s",
        "slowest",
        "targets",
        "terms",
        "most",
        "coeff",
        "dots"
    );
    for (k, s) in &stat.lifted {
        let [a, b, c, d] = s.leaf_stages;
        println!(
            "  {k:2} {:8} {:8} {:>27} {:>14} {:9.2} {:9.2} {:9.2} {:8.2} {:9} {:9} {:6} {:6} {:4}",
            s.vertices,
            s.leaves,
            format!("{a}/{b}/{c}/{d}"),
            format!("{} x {}", s.largest.0, s.largest.1),
            s.times.candidates,
            s.times.products,
            s.times.solver,
            s.slowest,
            s.targets,
            s.terms,
            s.most_terms,
            s.coefficient,
            s.dots
        );
    }
}

/// `klrw_gen blocks`: the cubes of the blocks of a case, as `scripts/klrw_block_cube.py`.
pub fn blocks(args: &[&str]) -> Result<(), String> {
    let values = [&["--max", "--left", "--right", "--dump"], METHOD_VALUES].concat();
    let args = Args::parse(args, &values, &[&["--all", "--check"], METHOD_FLAGS].concat())?;
    let (typ, rank, k) = args.case()?;
    let wt = MinusculeWeight::new(typ, rank, k)?;
    let grad = Multigrading::new(&wt, &[wt.k, wt.dual]);
    let word = |name: &str| -> Result<Option<Vec<u8>>, String> {
        let digit = |c: char| {
            let c = c.to_digit(10).filter(|&c| c >= 1 && c as usize <= rank);
            c.map(|c| c as u8).ok_or(format!("{name}: not a word of colours"))
        };
        args.get(name).map(|w| w.chars().map(digit).collect()).transpose()
    };
    let (left, right) = (word("--left")?, word("--right")?);
    let mut list: Vec<[Vec<u8>; 2]> = Vec::new();
    list.extend(left.into_iter().map(|w| [w, vec![]]));
    list.extend(right.into_iter().map(|w| [vec![], w]));
    if list.is_empty() || args.get("--all").is_some() {
        list.extend(all_blocks(typ, rank, &wt)?);
    }
    let max = args.number("--max", 99)?;
    let start = Instant::now();
    let run = args.run(start)?;
    let mut tables = Tables::new();
    let mut sum = BlockStat::default();
    let mut defects = 0;
    args.in_pool(|| -> Result<(), String> {
        for [left, right] in &list {
            let (side, word) =
                if right.is_empty() { (Side::Left, left) } else { (Side::Right, right) };
            if word.len() > max {
                continue;
            }
            let t0 = Instant::now();
            let (cube, stat) = match BlockCube::new(&wt, &grad, side, word, &mut tables, &run) {
                Ok(x) => x,
                Err(e) => {
                    if let BlockError::Deadline(stat) = &e {
                        println!("{}", stage_text(stat));
                        print_stages(stat);
                    }
                    return Err(e.to_string());
                }
            };
            let seconds = t0.elapsed().as_secs_f64();
            sum.add(&stat);
            let name = |w: &[u8]| match w {
                [] => "-".to_string(),
                _ => w.iter().map(|c| c.to_string()).collect(),
            };
            let (all, other) = cube.count();
            let mut line = format!(
                "{} | {}: {} vertices, {all} components, {other} not edges, {} terms; {} \
                 ({seconds:.2} s)",
                name(left),
                name(right),
                cube.vertices(),
                cube.terms(),
                stage_text(&stat)
            );
            if args.get("--check").is_some() {
                let t0 = Instant::now();
                let bad = cube.square_defects();
                let seconds = t0.elapsed().as_secs_f64();
                line += &format!("; d^2: {bad} nonzero entries ({seconds:.2} s)");
                defects += bad;
            }
            let bad = cube.leading_defects();
            if bad > 0 {
                line += &format!("; {bad} leading components are not a diagram");
            }
            println!("{line}");
        }
        Ok(())
    })??;
    println!("total {:.2} s, {} tables", start.elapsed().as_secs_f64(), tables.len());
    print_stages(&sum);
    if defects > 0 {
        return Err(format!("d^2 has {defects} nonzero entries; no tables written"));
    }
    if let Some(path) = args.get("--dump") {
        write_file(path, |out| tables.dump(out))?;
    }
    Ok(())
}

/// `klrw_gen cone`: the cone of cubes of a cup state, as `scripts/klrw_cone.py --product`.
pub fn cone(args: &[&str]) -> Result<(), String> {
    let values = [
        "--out",
        "--chunks",
        "--chunk-bits",
        "--max-level",
        "--jobs",
        "--progress",
        "--time-limit",
    ];
    let args = Args::parse(args, &values, &["--no-check", "--lift"])?;
    let (typ, rank, k) = args.case()?;
    let [_, _, _, state] = args.positional[..] else {
        return Err(format!("a cup state is needed\n{USAGE}"));
    };
    let start = Instant::now();
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens)?;
    let run = Run { lift_cone: args.get("--lift").is_some(), ..args.run(start)? };
    let max_level = args.number("--max-level", usize::MAX)?;
    let case = format!("{typ}{rank}");
    args.in_pool(|| -> Result<(), String> {
        let cone = Cone::new(&wt, &seq, max_level, &run, |line| println!("{line}"))?;
        let seconds = start.elapsed().as_secs_f64();
        let checked = if args.get("--no-check").is_some() {
            "not checked".to_string()
        } else {
            let t0 = Instant::now();
            cone.check()?;
            let seconds = t0.elapsed().as_secs_f64();
            format!("squares to zero, lowers the position ({seconds:.2} s)")
        };
        let (all, between) = cone.count();
        println!(
            "{case} w{k}: {} cubes, {} summands, {all} components, {between} of them between the \
             cubes ({seconds:.2} s); {checked}",
            cone.cubes.len(),
            cone.len()
        );
        let stat: Vec<String> = cone.stat.iter().map(|(name, n)| format!("{name}: {n}")).collect();
        println!("  {}", stat.join(", "));
        println!("  blocks: {}", stage_text(&cone.blocks));
        if let Some(path) = args.get("--out") {
            write_json(path, &format!("{case}, w{k}, cone of cubes"), &wt, &cone)?;
            println!("wrote {path}");
        }
        if let Some(dir) = args.get("--chunks") {
            let bits = args.get("--chunk-bits").map(|_| args.number("--chunk-bits", 0u32));
            let bits = bits.transpose()?;
            let label = format!("{case}, w{k}, cone of cubes");
            let chunks = write_chunks(dir, &label, &wt, &cone, bits)?;
            let largest = chunks.iter().map(|c| c.terms).max().unwrap_or(0);
            println!("wrote {dir}: {} chunks, at most {largest} terms in a chunk", chunks.len());
        }
        println!("total {:.2} s", start.elapsed().as_secs_f64());
        Ok(())
    })?
}

/// `klrw_gen cube`: the reflected cubes of the two blocks of a weight, as
/// `scripts/klrw_cube.py --blocks`.
pub fn cube(args: &[&str]) -> Result<(), String> {
    let values = [&["--weight", "--out"], METHOD_VALUES].concat();
    let args = Args::parse(args, &values, &[&["--check"], METHOD_FLAGS].concat())?;
    let (typ, rank, k) = args.case()?;
    let ([_, _, _, state], Some(_), Some(out)) =
        (&args.positional[..], args.get("--weight"), args.get("--out"))
    else {
        return Err(format!("a cup state, --weight and --out are needed\n{USAGE}"));
    };
    let start = Instant::now();
    let run = args.run(start)?;
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens)?;
    let weight: usize = args.number("--weight", 0)?;
    let order = wt.linear_extension();
    let mu = order.get(weight).ok_or(format!("there is no weight {weight}"))?;
    let seqs = sequences(&wt, &seq);
    let s = seqs.iter().find(|s| s.weight == *mu).expect("a weight");
    let grad = Multigrading::new(&wt, &[wt.k, wt.dual]);
    args.in_pool(|| -> Result<(), String> {
        for (name, side, word) in [("last", Side::Left, &s.left), ("first", Side::Right, &s.right)]
        {
            // new tables for each block, as in Python
            let (cube, stat) = BlockCube::new(&wt, &grad, side, word, &mut Tables::new(), &run)
                .map_err(|e| e.to_string())?;
            let check = args.get("--check").is_some();
            let block = ReflectedBlock::new(&wt, &cube, side, &s.left, &s.right, check)?;
            let path = format!("{out}_{name}.json");
            let case = format!("{typ}{rank}_w{k} weight {weight}, reflected, {name} block");
            write_block_json(&path, &case, &wt, &block, weight)?;
            println!(
                "{path}: the cube of the {name} block of {}, {} summands, {} components; {}",
                state_str(&[wt.dual, wt.k], &block.states[0]),
                block.len(),
                block.components(),
                stage_text(&stat)
            );
            if run.progress > 0 {
                print_stages(&stat);
            }
        }
        println!("total {:.2} s", start.elapsed().as_secs_f64());
        Ok(())
    })?
}
