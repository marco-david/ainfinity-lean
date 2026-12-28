//! The cones of two small cases against the files in `KLRW/Certificate/Cases/`
//! that `scripts/klrw_cone.py` wrote: they are equal as JSON values in all fields but `source`.

use klrw_gen::blockcube::Run;
use klrw_gen::cone::Cone;
use klrw_gen::cup_data;
use klrw_gen::export::write_json;
use serde_json::Value;

/// Reads a cone without its field `source`, which names the program.
fn read(path: &str) -> Value {
    let text = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut cone: Value = serde_json::from_slice(&text).unwrap();
    assert!(cone.as_object_mut().unwrap().remove("source").is_some(), "{path}");
    cone
}

fn check(typ: char, rank: usize, k: usize, state: &str, stored: &str) {
    let tokens: Vec<&str> = state.split_whitespace().collect();
    let (wt, seq) = cup_data(typ, rank, Some(k), &tokens).unwrap();
    let cone = Cone::new(&wt, &seq, usize::MAX, &Run::default(), |_| ()).unwrap();
    let path = format!("{}/{stored}.json", env!("CARGO_TARGET_TMPDIR"));
    write_json(&path, &format!("{typ}{rank}, w{k}, cone of cubes"), &wt, &cone).unwrap();
    let root = env!("CARGO_MANIFEST_DIR");
    let reference = read(&format!("{root}/../../KLRW/Certificate/Cases/{stored}/cone.json"));
    // no `assert_eq!`, which would print both files
    assert!(read(&path) == reference, "{path} differs from {stored}, see tests/compare.py");
}

#[test]
fn cone_of_type_a() {
    check('A', 3, 2, "W2 V2 V1 V3 V2 W2", "Sl4Omega2Cone");
}

#[test]
fn cone_of_type_d() {
    check('D', 4, 1, "W1 V1 V2 V4 V3 V2 V1 W1", "D4Omega1Cone");
}
