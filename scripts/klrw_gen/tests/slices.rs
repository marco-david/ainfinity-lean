//! The cone in slices (`cone/slices.rs`): its chunks are, byte for byte, the files that the cone
//! in one run gives, and a file that is missing or damaged is an error.

use klrw_gen::blockcube::Run;
use klrw_gen::cone::slices::{Case, Slices};
use klrw_gen::cone::Cone;
use klrw_gen::export::write_chunks;
use std::collections::BTreeMap;
use std::path::Path;

/// The files of a folder with their contents.
fn files(dir: &str) -> BTreeMap<String, Vec<u8>> {
    let entry = |e: std::io::Result<std::fs::DirEntry>| {
        let path = e.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap().to_string();
        (name, std::fs::read(&path).unwrap())
    };
    std::fs::read_dir(dir).unwrap().map(entry).collect()
}

/// An empty folder for the files of a test.
fn folder(name: &str) -> String {
    let dir = format!("{}/{name}", env!("CARGO_TARGET_TMPDIR"));
    if Path::new(&dir).exists() {
        std::fs::remove_dir_all(&dir).unwrap();
    }
    dir
}

/// Computes the cubes of a case and the slices of a degree of the cone below `end`.
fn compute(
    dir: &str,
    (typ, rank, weight): (char, usize, usize),
    state: &str,
    lift: bool,
    end: usize,
) {
    let (state, cubes) = (state.to_string(), Vec::new());
    let case = Case { typ, rank, weight, state, lift, max_level: None, cubes };
    let (wt, seq) = case.data().unwrap();
    let run = Run { lift_cone: lift, ..Run::default() };
    let case = Slices::start(dir, case, (&wt, &seq), &run).unwrap();
    for degree in 1..end {
        for (k, cube) in case.cubes.iter().enumerate().filter(|c| c.1.level > 0) {
            let strands = cube.size.trailing_zeros() as usize;
            if (cube.level..=cube.level + strands).contains(&degree) {
                attach(dir, k, degree - cube.level).unwrap();
            }
        }
    }
}

/// Computes one slice in a new `Slices`, as a run of the program does.
fn attach(dir: &str, k: usize, h: usize) -> Result<(), String> {
    let case = Case::read(dir)?;
    let (wt, _) = case.data()?;
    Slices::open(dir, case, &wt, &Run::default())?.attach(k, h, true).map(|_| ())
}

fn check(name: &str, case: (char, usize, usize), state: &str, lift: bool, bits: Option<u32>) {
    let (dir, new, old) =
        (folder(name), folder(&format!("{name}_new")), folder(&format!("{name}_old")));
    compute(&dir, case, state, lift, 40);
    let read = Case::read(&dir).unwrap();
    let (wt, seq) = read.data().unwrap();
    for k in 0..read.cubes.len() {
        let mut slices = Slices::open(&dir, read.clone(), &wt, &Run::default()).unwrap();
        slices.chunks(&new, bits, k).unwrap();
    }
    Slices::open(&dir, read, &wt, &Run::default()).unwrap().index(&new, bits).unwrap();
    let run = Run { lift_cone: lift, ..Run::default() };
    let cone = Cone::new(&wt, &seq, usize::MAX, &run, |_| ()).unwrap();
    let label = format!("{}{}, w{}, cone of cubes", case.0, case.1, case.2);
    write_chunks(&old, &label, &wt, &cone, bits).unwrap();
    // no `assert_eq!`, which would print the files
    assert!(files(&new) == files(&old), "{new} and {old} differ");
}

#[test]
fn same_files() {
    check("slices_a3", ('A', 3, 2), "W2 V2 V1 V3 V2 W2", false, None);
    check("slices_d4", ('D', 4, 1), "W1 V1 V2 V4 V3 V2 V1 W1", true, Some(3));
    check("slices_a4", ('A', 4, 2), "W2 V2 V1 V3 V2 V4 V3 W3", true, None);
}

#[test]
fn missing_and_damaged_files() {
    let dir = folder("slices_damaged");
    compute(&dir, ('A', 3, 2), "W2 V2 V1 V3 V2 W2", true, 3);
    // the degree 3 of the cone needs the degree 2
    let slice = format!("{dir}/slice_01_01.bin");
    let good = std::fs::read(&slice).unwrap();
    attach(&dir, 2, 1).unwrap();
    let mut bad = good.clone();
    let middle = bad.len() / 2;
    bad[middle] ^= 1;
    for text in [&bad[..], &good[..good.len() - 1], &[]] {
        std::fs::write(&slice, text).unwrap();
        assert!(attach(&dir, 2, 1).unwrap_err().contains("slice_01_01.bin"));
    }
    std::fs::remove_file(&slice).unwrap();
    assert!(attach(&dir, 2, 1).is_err());
    std::fs::write(&slice, &good).unwrap();
    attach(&dir, 2, 1).unwrap();
    // no slice of the first cube, none above the largest degree
    assert!(attach(&dir, 0, 1).is_err() && attach(&dir, 1, 5).is_err());
}
