//! Measurements of the triangular lifting of the cone, printed on standard error if the
//! environment variable `KLRW_TRACE` is a number `N`: a line for each linear system with at least
//! `N` unknowns, and for each slice of the cone (the summands of one degree of a cube) the time of
//! its parts and the peak memory of the process.  Without the variable nothing is measured.
//!
//! The times are sums over all threads.  The parts do not cover all of the work: the right sides,
//! the rows of the systems and the files are in none of them.  `largest` is the most unknowns of a
//! system when it was solved; the statistics of a slice count the unknowns that are added after
//! that for the size reduction too.  A line is a list of `name=value`, for
//! `scripts/klrw_gen/benchmark.py`.

use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::OnceLock;
use std::time::Instant;

/// A part of the work on a slice.
#[derive(Clone, Copy)]
pub(crate) enum Part {
    /// The search for unknowns by division.
    Divide,
    /// The search for the words near those that are left of a right side.
    Search,
    /// The products that give the columns.
    Columns,
    /// The linear solver without the size reduction of [`Part::Shorten`].
    Solve,
    /// The size reduction in subsystems.
    Shorten,
    /// The products of a solution with the components to the later targets.
    Later,
}

/// The names of the parts in the order of [`Part`].
const PARTS: [&str; 6] = ["divide", "search", "columns", "solve", "shorten", "later"];

/// The nanoseconds of each part since the last [`slice()`].
static TIMES: [AtomicU64; PARTS.len()] = [const { AtomicU64::new(0) }; PARTS.len()];

/// The largest number of unknowns of a system since the last [`slice()`].
static LARGEST: AtomicU64 = AtomicU64::new(0);

/// The value of `KLRW_TRACE`: the least number of unknowns of a system that gets a line.
fn threshold() -> Option<usize> {
    static VALUE: OnceLock<Option<usize>> = OnceLock::new();
    *VALUE.get_or_init(|| std::env::var("KLRW_TRACE").ok()?.parse().ok())
}

/// The time now, if there are measurements.
pub(crate) fn start() -> Option<Instant> {
    threshold().map(|_| Instant::now())
}

/// Adds the time since `clock`, a value of [`start`], to a part.
pub(crate) fn stop(part: Part, clock: Option<Instant>) {
    if let Some(clock) = clock {
        TIMES[part as usize].fetch_add(clock.elapsed().as_nanos() as u64, Relaxed);
    }
}

/// A line of `/proc/self/status` in megabytes, 0 if there is none.
fn status_mb(name: &str) -> u64 {
    let text = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = text.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(':'));
    let value = line.and_then(|l| l.split_whitespace().next()?.parse::<u64>().ok());
    value.unwrap_or(0) >> 10
}

/// An attempt to solve a linear system of the lifting.
pub(crate) struct Attempt {
    /// The round of the division, or `wordsN` for the step `N` of all basis words.
    pub round: String,
    /// The numbers of unknowns, of rows and of entries of the columns.
    pub size: (usize, usize, usize),
    /// The number of terms of the solution, if there is one.
    pub terms: Option<usize>,
}

/// Prints the line of an attempt that began at `clock`, if the system is large enough.
pub(crate) fn attempt(clock: Option<Instant>, get: impl FnOnce() -> Attempt) {
    let (Some(clock), Some(least)) = (clock, threshold()) else { return };
    let seconds = clock.elapsed().as_secs_f64();
    let Attempt { round, size: (unknowns, rows, entries), terms } = get();
    LARGEST.fetch_max(unknowns as u64, Relaxed);
    if unknowns >= least {
        eprintln!(
            "TRACE system round={round} unknowns={unknowns} rows={rows} entries={entries} \
             seconds={seconds:.3} memory_mb={} solvable={} terms={}",
            status_mb("VmRSS"),
            terms.is_some(),
            terms.unwrap_or(0)
        );
    }
}

/// Prints a line for an event that is rare and may be slow, if anything is measured.
pub(crate) fn note(text: impl FnOnce() -> String) {
    if threshold().is_some() {
        eprintln!("TRACE note {}", text());
    }
}

/// Prints the line of the slice of the degree `h` of a cube that began at `clock`, and starts the
/// sums again.
pub(crate) fn slice(cube: usize, h: usize, clock: Option<Instant>) {
    let Some(clock) = clock else { return };
    let time =
        |(name, t): (&&str, &AtomicU64)| format!("{name}={:.2} ", t.swap(0, Relaxed) as f64 / 1e9);
    let times: String = PARTS.iter().zip(&TIMES).map(time).collect();
    eprintln!(
        "TRACE slice cube={cube} degree={h} seconds={:.2} {times}largest={} peak_mb={}",
        clock.elapsed().as_secs_f64(),
        LARGEST.swap(0, Relaxed),
        status_mb("VmHWM")
    );
}
