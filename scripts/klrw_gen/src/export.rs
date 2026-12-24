//! The cone, and the cube of a block, as JSON in the format of the exports; port of `export` of
//! `scripts/klrw_cone.py` and
//! `scripts/klrw_cube.py`, and of `state_str`, `term_json` and `write_json` of
//! `scripts/klrw_complex.py`.

use crate::algebra::end_state;
use crate::cone::Cone;
use crate::cube::ReflectedBlock;
use crate::dynkin::MinusculeWeight;
use crate::types::{Op, OpKind, Strand};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{BufWriter, Write};

/// `CONVENTIONS` in Python.
pub const CONVENTIONS: &str = "klrw: products first-then, dots at the source (left), element = \
     coeff * dots * braid; a component a -> b is right multiplication P_a -> P_b";

/// The field `source` of the export.
pub const SOURCE: &str = "scripts/klrw_gen (cubes of the standard modules as products of block \
     cubes, glued along the complex of standard modules)";

/// A state in the syntax of the exports, for the labels of the red strands; `state_str` in
/// Python.
pub fn state_str(reds: &[u8], st: &[Strand]) -> String {
    let name = |s: &Strand| match *s {
        Strand::Red(m) => format!("W{}", reds[m as usize]),
        Strand::Black(c) => format!("V{c}"),
    };
    st.iter().map(name).collect::<Vec<_>>().join(" ")
}

/// A term `coeff * word` from the state `src` as JSON; `term_json` in Python.  The dots must be
/// before the crossings.
fn write_term(
    out: &mut impl Write,
    reds: &[u8],
    src: &[Strand],
    word: &[Op],
    coeff: i64,
) -> std::io::Result<()> {
    // the names are sorted as strings
    let mut dots: BTreeMap<String, usize> = BTreeMap::new();
    let mut crossings: Vec<String> = Vec::new();
    for op in word {
        match op.kind() {
            OpKind::Dot(p) => {
                assert!(crossings.is_empty(), "a dot after a crossing");
                let Strand::Black(c) = src[p] else { panic!("a dot on a red strand") };
                let index = src[..=p].iter().filter(|&&s| s == src[p]).count();
                *dots.entry(format!("x_{c}_{index}")).or_default() += 1;
            }
            OpKind::Cross(k) => crossings.push((k + 1).to_string()),
        }
    }
    let dots: Vec<String> = dots.iter().map(|(x, e)| format!("\"{x}\":{e}")).collect();
    write!(
        out,
        "{{\"coeff\":\"{coeff}\",\"dots\":{{{}}},\"laurent\":{{}},\"right_state\":\"{}\",\
         \"word\":[{}]}}",
        dots.join(","),
        state_str(reds, &end_state(src, word)),
        crossings.join(",")
    )
}

fn write_cone(out: &mut impl Write, case: &str, reds: &[u8], cone: &Cone) -> std::io::Result<()> {
    let separator = |first: &mut bool| if std::mem::take(first) { "" } else { "," };
    write!(out, "{{\"blocks\":[")?;
    let mut first = true;
    for g in &cone.cubes {
        let state = state_str(reds, &g.cube.state(0));
        write!(
            out,
            "{}{{\"degree\":{},\"first\":{},\"size\":{},\"state\":\"{state}\"}}",
            separator(&mut first),
            g.level,
            g.first,
            g.cube.len()
        )?;
    }
    write!(out, "],\"case\":\"{case}\",\"conventions\":\"{CONVENTIONS}\",\"differential\":[")?;
    first = true;
    for a in 0..cone.len() {
        let st = cone.state(a);
        for (b, x, sign) in cone.outgoing(a) {
            write!(out, "{}{{\"element\":[", separator(&mut first))?;
            let mut first_term = true;
            for (word, c) in x.iter() {
                write!(out, "{}", separator(&mut first_term))?;
                write_term(out, reds, &st, word, sign * c)?;
            }
            write!(out, "],\"src\":{a},\"tgt\":{b}}}")?;
        }
    }
    write!(out, "],\"source\":\"{SOURCE}\",\"summands\":[")?;
    first = true;
    for a in 0..cone.len() {
        let (g, st, h) = (cone.locate(a).0, cone.state(a), cone.h(a));
        write!(out, "{}{{\"h\":{h},\"id\":{a},\"idempotent\":[", separator(&mut first))?;
        write_term(out, reds, &st, &[], 1)?;
        write!(
            out,
            "],\"offset\":{},\"state\":\"{}\",\"type\":{}}}",
            -(cone.shift(a)[0] as i64) - h as i64,
            state_str(reds, &st),
            g.tag
        )?;
    }
    writeln!(out, "]}}")
}

/// Writes a file through a temporary file next to it, as `write_json` in Python.
pub fn write_file(
    path: &str,
    write: impl FnOnce(&mut BufWriter<File>) -> std::io::Result<()>,
) -> Result<(), String> {
    let tmp = format!("{path}.tmp");
    let result = File::create(&tmp).and_then(|f| {
        let mut out = BufWriter::with_capacity(1 << 20, f);
        write(&mut out)?;
        out.flush()?;
        std::fs::rename(&tmp, path)
    });
    result.map_err(|e| {
        let _ = std::fs::remove_file(&tmp);
        format!("cannot write {path}: {e}")
    })
}

/// Writes the cone with the label `case`: sorted keys, no spaces, one newline at the end.
pub fn write_json(path: &str, case: &str, wt: &MinusculeWeight, cone: &Cone) -> Result<(), String> {
    write_file(path, |out| write_cone(out, case, &[wt.dual, wt.k], cone))
}

/// The field `source` of the export of the cube of a block.
pub const CUBE_SOURCE: &str = "scripts/klrw_gen (mirror image of the cube of a block, in the \
     order of the iterated cone)";

fn write_block(
    out: &mut impl Write,
    case: &str,
    reds: &[u8],
    cube: &ReflectedBlock,
    tag: usize,
) -> std::io::Result<()> {
    let separator = |first: &mut bool| if std::mem::take(first) { "" } else { "," };
    write!(out, "{{\"case\":\"{case}\",\"conventions\":\"{CONVENTIONS}\",\"differential\":[")?;
    let mut first = true;
    for (a, (row, st)) in cube.rows.iter().zip(&cube.states).enumerate() {
        for (b, x) in row.iter() {
            write!(out, "{}{{\"element\":[", separator(&mut first))?;
            let mut first_term = true;
            for (word, c) in x.iter() {
                write!(out, "{}", separator(&mut first_term))?;
                write_term(out, reds, st, word, c)?;
            }
            write!(out, "],\"src\":{a},\"tgt\":{b}}}")?;
        }
    }
    write!(out, "],\"source\":\"{CUBE_SOURCE}\",\"summands\":[")?;
    first = true;
    for (a, (st, shift)) in cube.states.iter().zip(&cube.shifts).enumerate() {
        // the degree is the number of bound strands
        let h = a.count_ones();
        write!(out, "{}{{\"h\":{h},\"id\":{a},\"idempotent\":[", separator(&mut first))?;
        write_term(out, reds, st, &[], 1)?;
        write!(
            out,
            "],\"offset\":{},\"state\":\"{}\",\"type\":{tag}}}",
            -(shift[0] as i64) - h as i64,
            state_str(reds, st)
        )?;
    }
    writeln!(out, "]}}")
}

/// Writes the cube of a block with the label `case`; `tag` is the number of the weight.
/// `export` of `scripts/klrw_cube.py`.
pub fn write_block_json(
    path: &str,
    case: &str,
    wt: &MinusculeWeight,
    cube: &ReflectedBlock,
    tag: usize,
) -> Result<(), String> {
    write_file(path, |out| write_block(out, case, &[wt.dual, wt.k], cube, tag))
}
