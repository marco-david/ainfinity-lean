//! The subcommands `blocks`, `cone`, `slices`, `cube` and `strands`.

use klrw_gen::blockcube::{
    check_length, stage_text, BlockCube, BlockError, BlockStat, LiftStat, Method, Run, Side,
    Tables, LIFTED, TRIVIAL,
};
use klrw_gen::cone::slices::{Case, Slices};
use klrw_gen::cone::Cone;
use klrw_gen::cube::ReflectedBlock;
use klrw_gen::export::{state_str, write_block_json, write_chunks, write_file, write_json};
use klrw_gen::strands::{json, Options, Resolution};
use klrw_gen::*;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;
use std::time::{Duration, Instant};

/// How to call the subcommands.
pub const USAGE: &str = "\
klrw_gen blocks TYPE RANK K [--max M] [--left WORD] [--right WORD] [--all] [--dump FILE]
                [--check] [METHOD]
  the blocks with the given colours; without a word all blocks, as with --all
  --dump: the tables as JSON; if the time limit stops the run, FILE is replaced all the same, by
          the tables finished so far (exit code 2)
klrw_gen cone TYPE RANK K \"STATE\" [--out FILE] [--chunks DIR [--chunk-bits T]]
                [--max-level L] [--no-check] [--jobs N] [--progress N]
                [--time-limit SECONDS] [--lift | --by-need]
  --chunks: the cone in several files, for scripts/klrw_cone_chunks.py: for each cube, the
          components from its summands of one homological degree in two files (inside the
          cube, to other cubes); with --chunk-bits T, from 2^T summands that follow each other
  --lift: the components between the cubes by the triangular lifting (for E6), not by the
          systems of scripts/klrw_cone.py
  --by-need: as --lift, with only the unknowns that the right sides need, and solutions that are
          made short in small subsystems; other components than --lift, usually with fewer
          terms; faster and with less memory on large cases
klrw_gen slices start TYPE RANK K \"STATE\" --dir DIR [--max-level L] [--jobs N]
                [--lift | --by-need]
klrw_gen slices attach --dir DIR --cube K --degree H [--check] [--jobs N] [--time-limit SECONDS]
klrw_gen slices chunks --dir DIR --cube K --out OUT [--chunk-bits T]
klrw_gen slices index --dir DIR --out OUT [--chunk-bits T]
  the cone of `cone --chunks OUT` in many runs, for a cluster: the cubes; the components between
  the cubes from the summands of the degree H of the cube K, which need those of the same cube and
  of the cubes of a lower level that start one degree lower in the cone; the chunks of one cube;
  the summands and the index of the chunks.  The method of `start` is kept in DIR/case.json, and
  `attach` uses it.  With the environment variable KLRW_TRACE=N, `cone` with --lift or --by-need
  and `slices attach` print measurements on standard error: a line for each linear system with at
  least N unknowns and one for each slice (see scripts/klrw_gen/benchmark.py)
klrw_gen cube TYPE RANK K \"STATE\" --weight W --out PREFIX [--check] [METHOD]
klrw_gen strands TYPE RANK K \"STATE\" [--out FILE] [--check] [--jobs N] [--max-steps N]
  the blocks of the standard modules, built one strand at a time, for
  KLRW/Certificate/Strand/Json.lean; without the components between the blocks
  --check: test all identities that Lean tests, modulo a prime
  --max-steps N: only the towers, with at most N strands, and no blocks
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
                let value = args.next().filter(|v| !v.starts_with("--"));
                let value = value.ok_or(format!("{arg} needs a value"))?;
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
            by_need: false,
            progress: self.number("--progress", 0)?,
            deadline: self.deadline(start)?,
        })
    }

    /// How the components between the cubes are found: whether by the triangular lifting, and
    /// whether with unknowns by need.
    fn lifting(&self) -> Result<(bool, bool), String> {
        match (self.get("--lift"), self.get("--by-need")) {
            (Some(_), Some(_)) => Err("--lift and --by-need exclude each other".into()),
            (lift, need) => Ok((lift.is_some() || need.is_some(), need.is_some())),
        }
    }

    /// The end of the time limit, if there is one.
    fn deadline(&self, start: Instant) -> Result<Option<Instant>, String> {
        if self.get("--time-limit").is_none() {
            return Ok(None);
        }
        let limit = Duration::try_from_secs_f64(self.number("--time-limit", 0.0)?).ok();
        let end = limit.and_then(|d| start.checked_add(d));
        Ok(Some(end.ok_or("--time-limit: not a number of seconds")?))
    }

    /// The value of `--chunk-bits`; an error if it is too large or there is no `--chunks`.
    fn chunk_bits(&self) -> Result<Option<u32>, String> {
        if self.get("--chunk-bits").is_none() {
            return Ok(None);
        }
        let bits = self.number("--chunk-bits", 0)?;
        if bits >= usize::BITS {
            return Err(format!("--chunk-bits: {bits} is too large"));
        }
        if self.get("--chunks").is_none() && self.get("--dir").is_none() {
            return Err("--chunk-bits needs --chunks".into());
        }
        Ok(Some(bits))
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

/// A word of colours, given by their digits.
fn colour_word(text: &str, rank: usize) -> Result<Vec<u8>, String> {
    let colour = |c: char| {
        let c = c.to_digit(10).filter(|&c| c >= 1 && c as usize <= rank);
        c.map(|c| c as u8).ok_or(format!("{text}: not a word of colours"))
    };
    text.chars().map(colour).collect()
}

/// The blocks that `klrw_gen blocks` computes, as in [`all_blocks`]: those of `--left` and
/// `--right`, then with `--all` or without a word the other ones, all with at most `--max` strands.
/// Python sorts them all if `--all` is given, so with `--all` and a word the tables can differ from
/// Python, see [`Tables`].
fn block_list(args: &Args, wt: &MinusculeWeight) -> Result<Vec<[Vec<u8>; 2]>, String> {
    let (typ, rank) = (wt.diagram.typ, wt.diagram.rank);
    let word = |name: &str| -> Result<Option<Vec<u8>>, String> {
        let word = args.get(name).map(|w| colour_word(w, rank)).transpose();
        word.map_err(|e| format!("{name}: {e}"))
    };
    let (left, right) = (word("--left")?, word("--right")?);
    let mut list: Vec<[Vec<u8>; 2]> = Vec::new();
    list.extend(left.map(|w| [w, vec![]]));
    list.extend(right.map(|w| [vec![], w]));
    if list.is_empty() || args.get("--all").is_some() {
        let mut all = all_blocks(typ, rank, wt)?;
        all.retain(|b| !list.contains(b));
        list.extend(all);
    }
    let max = args.number("--max", 99)?;
    list.retain(|[left, right]| left.len() + right.len() <= max);
    for word in list.iter().flatten() {
        check_length(word).map_err(|e| format!("{e}; --max leaves out longer blocks"))?;
    }
    Ok(list)
}

/// The name of a block, given by its left and its right word: `21 | -`.
fn block_name([left, right]: &[Vec<u8>; 2]) -> String {
    let name = |w: &[u8]| match w {
        [] => "-".to_string(),
        _ => w.iter().map(|c| c.to_string()).collect(),
    };
    format!("{} | {}", name(left), name(right))
}

/// What is printed for a block.
fn block_line(words: &[Vec<u8>; 2], cube: &BlockCube, stat: &BlockStat, seconds: f64) -> String {
    let (all, other) = cube.count();
    format!(
        "{}: {} vertices, {all} components, {other} not edges, {} terms; {} ({seconds:.2} s)",
        block_name(words),
        cube.vertices(),
        cube.terms(),
        stage_text(stat)
    )
}

/// The statistics of blocks as tables.
fn print_stages(stat: &BlockStat) {
    print_stage_table(stat);
    if !stat.lifted.is_empty() {
        print_lifting(&stat.lifted);
    }
}

/// The table of the ways in which the vertices were solved.
fn print_stage_table(stat: &BlockStat) {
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
}

/// The table of the vertices that were solved by the triangular lifting.
fn print_lifting(lifted: &BTreeMap<u32, LiftStat>) {
    let normalized: usize = lifted.values().map(|s| s.normalized).sum();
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
    for (k, s) in lifted {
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

/// `klrw_gen blocks`: the cubes of the blocks of a case, as `scripts/klrw_block_cube.py`.  If the
/// time limit is reached, the statistics and the tables so far are written before the error.
pub fn blocks(args: &[&str]) -> Result<(), String> {
    let values = [&["--max", "--left", "--right", "--dump"], METHOD_VALUES].concat();
    let args = Args::parse(args, &values, &[&["--all", "--check"], METHOD_FLAGS].concat())?;
    let (typ, rank, k) = args.case()?;
    if args.positional.len() > 3 {
        return Err(format!("not an argument of blocks: {}\n{USAGE}", args.positional[3]));
    }
    let wt = MinusculeWeight::new(typ, rank, k)?;
    let grad = Multigrading::new(&wt, &[wt.k, wt.dual]);
    let list = block_list(&args, &wt)?;
    let start = Instant::now();
    let run = args.run(start)?;
    let mut tables = Tables::new();
    let mut sum = BlockStat::default();
    let mut defects = 0;
    let mut stopped = None;
    args.in_pool(|| -> Result<(), String> {
        for words in &list {
            let [left, right] = words;
            let (side, word) =
                if right.is_empty() { (Side::Left, left) } else { (Side::Right, right) };
            let t0 = Instant::now();
            let (cube, stat) = match BlockCube::new(&wt, &grad, side, word, &mut tables, &run) {
                Ok(x) => x,
                Err(e) => {
                    let BlockError::Deadline(stat) = &e else { return Err(e.to_string()) };
                    println!("stopped in the block {}: {}", block_name(words), stage_text(stat));
                    sum.add(stat);
                    stopped = Some(e.to_string());
                    break;
                }
            };
            sum.add(&stat);
            let mut line = block_line(words, &cube, &stat, t0.elapsed().as_secs_f64());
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
        let note = format!("{path} was written with only the tables finished before");
        stopped = stopped.map(|e| format!("{e}; {note}"));
    }
    stopped.map_or(Ok(()), Err)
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
    let args = Args::parse(args, &values, &["--no-check", "--lift", "--by-need"])?;
    let bits = args.chunk_bits()?;
    let (typ, rank, k) = args.case()?;
    let [_, _, _, state] = args.positional[..] else {
        return Err(format!("a cup state is needed\n{USAGE}"));
    };
    let start = Instant::now();
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens)?;
    let (lift_cone, by_need) = args.lifting()?;
    let run = Run { lift_cone, by_need, ..args.run(start)? };
    let max_level = args.number("--max-level", usize::MAX)?;
    let case = format!("{typ}{rank}");
    let label = format!("{case}, w{k}, cone of cubes");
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
            write_json(path, &label, &wt, &cone)?;
            println!("wrote {path}");
        }
        if let Some(dir) = args.get("--chunks") {
            let chunks = write_chunks(dir, &label, &wt, &cone, bits)?;
            let largest = chunks.iter().map(|c| c.terms).max().unwrap_or(0);
            println!("wrote {dir}: {} chunks, at most {largest} terms in a chunk", chunks.len());
        }
        println!("total {:.2} s", start.elapsed().as_secs_f64());
        Ok(())
    })?
}

/// `klrw_gen strands`: the blocks that are built one strand at a time, see [`klrw_gen::strands`].
pub fn strands(args: &[&str]) -> Result<(), String> {
    let args = Args::parse(args, &["--out", "--jobs", "--max-steps"], &["--check"])?;
    let (typ, rank, k) = args.case()?;
    let [_, _, _, state] = args.positional[..] else {
        return Err(format!("a cup state is needed\n{USAGE}"));
    };
    let max_steps = args.number("--max-steps", 0)?;
    if max_steps != 0 && args.get("--out").is_some() {
        return Err("--max-steps computes no blocks, so there is no file for --out".into());
    }
    let options = Options { check: args.get("--check").is_some(), max_steps };
    let start = Instant::now();
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens)?;
    args.in_pool(|| -> Result<(), String> {
        let r = Resolution::new(&wt, &seq, options, &|line| println!("{line}"))?;
        let summands: usize = r.blocks.iter().map(|b| b.retract.small.len()).sum();
        let case = format!("{typ}{rank}, w{k}, blocks built one strand at a time");
        println!(
            "{case}: {} towers, {} blocks, {summands} summands ({:.2} s)",
            r.towers.len(),
            r.blocks.len(),
            start.elapsed().as_secs_f64()
        );
        if let Some(path) = args.get("--out") {
            write_file(path, |out| json::write(out, &case, &r))?;
            println!("wrote {path}");
        }
        Ok(())
    })?
}

/// `klrw_gen slices`: the cone of `klrw_gen cone` in many runs, see [`klrw_gen::cone::slices`].
pub fn slices(args: &[&str]) -> Result<(), String> {
    let [step, args @ ..] = args else { return Err(USAGE.into()) };
    let (values, flags): (&[&str], &[&str]) = match *step {
        "start" => (&["--dir", "--max-level", "--jobs"], &["--lift", "--by-need"]),
        "attach" => (&["--dir", "--cube", "--degree", "--jobs", "--time-limit"], &["--check"]),
        "chunks" => (&["--dir", "--cube", "--out", "--chunk-bits"], &[]),
        "index" => (&["--dir", "--out", "--chunk-bits"], &[]),
        _ => return Err(format!("not a step of slices: {step}\n{USAGE}")),
    };
    let args = Args::parse(args, values, flags)?;
    let needed = |name: &str| args.get(name).ok_or(format!("{name} is needed\n{USAGE}"));
    let index = |name: &str| number(needed(name)?);
    let (start, dir) = (Instant::now(), needed("--dir")?);
    if *step == "start" {
        let (typ, rank, weight) = args.case()?;
        let [_, _, _, state] = args.positional[..] else {
            return Err(format!("a cup state is needed\n{USAGE}"));
        };
        let max_level = args.get("--max-level").map(number).transpose()?;
        let (lift, by_need) = args.lifting()?;
        let state = state.to_string();
        let case = Case { typ, rank, weight, state, lift, by_need, max_level, cubes: Vec::new() };
        let (wt, seq) = case.data()?;
        let run = Run { lift_cone: lift, by_need, ..Run::default() };
        let case = args.in_pool(|| Slices::start(dir, case, (&wt, &seq), &run))??;
        println!("{} cubes ({:.2} s)", case.cubes.len(), start.elapsed().as_secs_f64());
        return Ok(());
    }
    if !args.positional.is_empty() {
        return Err(format!("not an argument of slices {step}: {}\n{USAGE}", args.positional[0]));
    }
    let case = Case::read(dir)?;
    let (wt, _) = case.data()?;
    let run = Run { deadline: args.deadline(start)?, ..Run::default() };
    let mut slices = Slices::open(dir, case, &wt, &run)?;
    match *step {
        "attach" => {
            let (cube, degree) = (index("--cube")?, index("--degree")?);
            let check = args.get("--check").is_some();
            let stat = args.in_pool(|| slices.attach(cube, degree, check))??;
            let sum = |f: &dyn Fn(usize) -> u64| (0..cube).map(f).sum::<u64>();
            println!(
                "cube {cube}, degree {degree}: {} summands, {} components to the cubes before, {} \
                 terms ({:.2} s, {:.2} s with the files)",
                stat.summands,
                sum(&|j| stat.between[j].components),
                sum(&|j| stat.between[j].terms),
                stat.seconds,
                start.elapsed().as_secs_f64()
            );
        }
        "chunks" => {
            let (cube, out) = (index("--cube")?, needed("--out")?);
            let count = slices.chunks(out, args.chunk_bits()?, cube)?;
            println!("cube {cube}: {count} chunks ({:.2} s)", start.elapsed().as_secs_f64());
        }
        _ => {
            let count = slices.index(needed("--out")?, args.chunk_bits()?)?;
            println!("{count} chunks ({:.2} s)", start.elapsed().as_secs_f64());
        }
    }
    Ok(())
}

/// `klrw_gen cube`: the reflected cubes of the two blocks of a weight, as
/// `scripts/klrw_cube.py --blocks`.  The square of the differential is computed only with
/// `--check`.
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
    check_length(&s.left).and(check_length(&s.right)).map_err(|e| e.to_string())?;
    let grad = Multigrading::new(&wt, &[wt.k, wt.dual]);
    let check = args.get("--check").is_some();
    let checked = if check { "squares to zero" } else { "not checked" };
    args.in_pool(|| -> Result<(), String> {
        for (name, side, word) in [("last", Side::Left, &s.left), ("first", Side::Right, &s.right)]
        {
            // new tables for each block, as in Python
            let (cube, stat) = BlockCube::new(&wt, &grad, side, word, &mut Tables::new(), &run)
                .map_err(|e| e.to_string())?;
            let block = ReflectedBlock::new(&wt, &cube, side, &s.left, &s.right, check)?;
            let path = format!("{out}_{name}.json");
            let case = format!("{typ}{rank}_w{k} weight {weight}, reflected, {name} block");
            write_block_json(&path, &case, &wt, &block, weight)?;
            println!(
                "{path}: the cube of the {name} block of {}, {} summands, {} components, \
                 {checked}; {}",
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

#[cfg(test)]
mod tests {
    use super::*;

    fn parse<'a>(args: &[&'a str]) -> Result<Args<'a>, String> {
        Args::parse(
            args,
            &["--left", "--right", "--max", "--time-limit", "--chunks", "--chunk-bits"],
            &["--all"],
        )
    }

    fn list(args: &[&str]) -> Result<Vec<[Vec<u8>; 2]>, String> {
        block_list(&parse(args)?, &MinusculeWeight::new('A', 3, 2).unwrap())
    }

    #[test]
    fn arguments() {
        let args = parse(&["A", "--max", "3", "3", "--all", "--max", "4", "2"]).unwrap();
        assert_eq!(args.case(), Ok(('A', 3, 2)));
        assert_eq!((args.get("--all"), args.get("--left")), (Some(""), None));
        assert_eq!(args.number("--max", 99), Ok(4));
        assert!(args.number::<usize>("--all", 0).is_err());
        assert!(parse(&["--unknown"]).is_err());
        assert!(parse(&["--max"]).is_err());
        // an option is not a value
        assert!(parse(&["--left", "--all"]).is_err());
    }

    #[test]
    fn methods_of_the_lifting() {
        let lifting = |args: &[&str]| Args::parse(args, &[], &["--lift", "--by-need"])?.lifting();
        assert_eq!(lifting(&[]), Ok((false, false)));
        assert_eq!(lifting(&["--lift"]), Ok((true, false)));
        assert_eq!(lifting(&["--by-need"]), Ok((true, true)));
        assert!(lifting(&["--lift", "--by-need"]).is_err());
    }

    #[test]
    fn time_limits() {
        let deadline = |s: &str| parse(&["--time-limit", s]).unwrap().deadline(Instant::now());
        assert!(deadline("1.5").unwrap().is_some());
        for bad in ["-1", "nan", "inf", "1e30", "x"] {
            assert!(deadline(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn bits_of_chunks() {
        let bits = |args: &[&str]| parse(args).unwrap().chunk_bits();
        assert_eq!(bits(&["--chunks", "d"]), Ok(None));
        assert_eq!(bits(&["--chunks", "d", "--chunk-bits", "4"]), Ok(Some(4)));
        assert!(bits(&["--chunks", "d", "--chunk-bits", "64"]).is_err());
        assert!(bits(&["--chunks", "d", "--chunk-bits", "1O"]).is_err());
        assert!(bits(&["--chunk-bits", "4"]).is_err());
    }

    #[test]
    fn lists_of_blocks() {
        let all = list(&[]).unwrap();
        assert!(!all.is_empty() && all.iter().all(|[l, r]| l.is_empty() != r.is_empty()));
        assert_eq!(list(&["--all"]).unwrap(), all);
        assert_eq!(list(&["--max", "1"]).unwrap(), [[vec![], vec![2]], [vec![2], vec![]]]);
        assert_eq!(list(&["--left", "21"]).unwrap(), [[vec![2, 1], vec![]]]);
        // a word is not repeated by `--all`
        let more = list(&["--left", "21", "--all"]).unwrap();
        assert_eq!((more.len(), &more[0]), (all.len(), &[vec![2, 1], vec![]]));
        assert!(list(&["--right", "24"]).is_err());
        assert!(list(&["--left", &"2".repeat(26)]).unwrap_err().contains("26 strands"));
        assert!(list(&["--left", &"2".repeat(26), "--max", "25"]).unwrap().is_empty());
    }
}
