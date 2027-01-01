//! Command line of the crate: the cubes of blocks and the cone of cubes (`cli.rs`), and the
//! differential tests of the core against the Python reference and its benchmarks
//! (`selftest.rs`).

mod cli;
mod selftest;

use selftest::{bench, selftest};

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
        ["slices", args @ ..] => cli::slices(args).map(|()| true),
        ["cube", args @ ..] => cli::cube(args).map(|()| true),
        ["strands", args @ ..] => cli::strands(args).map(|()| true),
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
