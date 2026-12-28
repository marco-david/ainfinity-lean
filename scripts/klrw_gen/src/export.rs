//! The JSON exports: a cone in one file or in chunks, and the cube of a block.  Port of `export` of
//! `scripts/klrw_cone.py` and `scripts/klrw_cube.py`, and of `state_str`, `term_json` and
//! `write_json` of `scripts/klrw_complex.py`.

use crate::algebra::end_state;
use crate::cone::Cone;
use crate::cube::ReflectedBlock;
use crate::dynkin::MinusculeWeight;
use crate::grading::Deg;
use crate::types::{Op, OpKind, RowElt, Strand};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::{BufWriter, ErrorKind, Write};

/// `CONVENTIONS` in Python.
const CONVENTIONS: &str = "klrw: products first-then, dots at the source (left), element = \
     coeff * dots * braid; a component a -> b is right multiplication P_a -> P_b";

/// The field `source` of the export of a cone.
const SOURCE: &str = "scripts/klrw_gen (cubes of the standard modules as products of block \
     cubes, glued along the complex of standard modules)";

/// The field `source` of the export of the cube of a block.
const CUBE_SOURCE: &str = "scripts/klrw_gen (mirror image of the cube of a block, in the \
     order of the iterated cone)";

/// The separator before the next item of a list: a comma, unless it is the `first` one.
fn separator(first: &mut bool) -> &'static str {
    if std::mem::take(first) {
        ""
    } else {
        ","
    }
}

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

/// Writes the component `sign * x` from the summand `a` with the state `st` to the summand `b`,
/// after a comma unless it is the first one.  Returns the number of its terms.
#[allow(clippy::too_many_arguments)]
fn write_component(
    out: &mut impl Write,
    first: &mut bool,
    reds: &[u8],
    st: &[Strand],
    (a, b): (usize, usize),
    x: RowElt<'_>,
    sign: i64,
) -> std::io::Result<usize> {
    write!(out, "{}{{\"element\":[", separator(first))?;
    let (mut terms, mut first_term) = (0, true);
    for (word, c) in x.iter() {
        write!(out, "{}", separator(&mut first_term))?;
        write_term(out, reds, st, word, sign * c)?;
        terms += 1;
    }
    write!(out, "],\"src\":{a},\"tgt\":{b}}}")?;
    Ok(terms)
}

/// Writes the summand `id` of homological degree `h` with the state `st` and the multidegree
/// `shift`; `tag` is the number of its weight.
fn write_summand(
    out: &mut impl Write,
    reds: &[u8],
    st: &[Strand],
    (id, h, tag): (usize, usize, usize),
    shift: Deg,
) -> std::io::Result<()> {
    write!(out, "{{\"h\":{h},\"id\":{id},\"idempotent\":[")?;
    write_term(out, reds, st, &[], 1)?;
    write!(
        out,
        "],\"offset\":{},\"state\":\"{}\",\"type\":{tag}}}",
        -(shift[0] as i64) - h as i64,
        state_str(reds, st)
    )
}

/// Writes the cone, or with `differential = false` its summands only (an export with an empty
/// differential).
fn write_cone(
    out: &mut impl Write,
    case: &str,
    reds: &[u8],
    cone: &Cone,
    differential: bool,
) -> std::io::Result<()> {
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
    let case = Value::from(case);
    write!(out, "],\"case\":{case},\"conventions\":\"{CONVENTIONS}\",\"differential\":[")?;
    first = true;
    for a in (0..cone.len()).filter(|_| differential) {
        let st = cone.state(a);
        for (b, x, sign) in cone.outgoing(a) {
            write_component(out, &mut first, reds, &st, (a, b), x, sign)?;
        }
    }
    write!(out, "],\"source\":\"{SOURCE}\",\"summands\":[")?;
    first = true;
    for a in 0..cone.len() {
        write!(out, "{}", separator(&mut first))?;
        let numbers = (a, cone.h(a), cone.locate(a).0.tag);
        write_summand(out, reds, &cone.state(a), numbers, cone.shift(a))?;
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
    write_file(path, |out| write_cone(out, case, &[wt.dual, wt.k], cone, true))
}

/// A chunk of the components of a cone: those from the summands of the cube `block` with the
/// label `label` to summands of the same cube (`inner`), or to other cubes.
#[derive(Serialize, Deserialize)]
pub struct Chunk {
    /// The number of the cube of the sources.
    pub block: usize,
    /// Whether the targets are in the cube of the sources.
    pub inner: bool,
    /// The label of the sources.
    pub label: usize,
    /// The number of components.
    pub components: usize,
    /// The number of terms of all components.
    pub terms: usize,
    /// The cubes and the labels of the targets.
    pub reach: BTreeSet<(usize, usize)>,
}

impl Chunk {
    /// The name of the file of the chunk, as `chunk_file` of `scripts/klrw_cone_chunks.py`.
    pub fn file(&self) -> String {
        let kind = if self.inner { "in" } else { "out" };
        format!("block{:02}_{kind}{:04}.json", self.block, self.label)
    }
}

/// Writes one chunk into the folder `dir`: the components that `rows` lists for each source,
/// as `(source, target, element, sign)` with the numbers in the cone.  `label` gives the labels
/// of the summands.  An empty chunk gets no file.
fn write_chunk<'a, I>(
    dir: &str,
    reds: &[u8],
    (cone, label): (&'a Cone, &dyn Fn(usize) -> usize),
    mut chunk: Chunk,
    sources: &[usize],
    rows: impl Fn(usize) -> I,
) -> Result<Option<Chunk>, String>
where
    I: Iterator<Item = (usize, RowElt<'a>, i64)>,
{
    let path = format!("{dir}/{}", chunk.file());
    write_file(&path, |out| {
        write!(out, "{{\"differential\":[")?;
        let mut first = true;
        for &a in sources {
            let st = cone.state(a);
            for (b, x, sign) in rows(a) {
                chunk.terms += write_component(out, &mut first, reds, &st, (a, b), x, sign)?;
                chunk.components += 1;
                chunk.reach.insert((cone.block(b), label(b)));
            }
        }
        writeln!(out, "]}}")
    })?;
    if chunk.components == 0 {
        std::fs::remove_file(&path).map_err(|e| format!("cannot remove {path}: {e}"))?;
        return Ok(None);
    }
    Ok(Some(chunk))
}

fn write_index(
    out: &mut impl Write,
    case: &str,
    reds: &[u8],
    (cone, label, bits): (&Cone, &dyn Fn(usize) -> usize, Option<u32>),
    chunks: &[Chunk],
) -> std::io::Result<()> {
    let list = |items: Vec<String>| items.join(",");
    let blocks = cone.cubes.iter().map(|g| {
        let labels = (g.first..g.first + g.cube.len()).map(|a| label(a).to_string());
        format!(
            "{{\"degree\":{},\"first\":{},\"labels\":[{}],\"size\":{},\"state\":\"{}\"}}",
            g.level,
            g.first,
            list(labels.collect()),
            g.cube.len(),
            state_str(reds, &g.cube.state(0))
        )
    });
    let entries = chunks.iter().map(|c| {
        let reach = c.reach.iter().map(|(l, h)| format!("[{l},{h}]"));
        format!(
            "{{\"block\":{},\"components\":{},\"file\":\"{}\",\"inner\":{},\"label\":{},\
             \"reach\":[{}],\"terms\":{}}}",
            c.block,
            c.components,
            c.file(),
            c.inner,
            c.label,
            list(reach.collect()),
            c.terms
        )
    });
    writeln!(
        out,
        "{{\"blocks\":[{}],\"case\":{},\"chunks\":[{}],\"label_bits\":{},\"summands\":{}}}",
        list(blocks.collect()),
        Value::from(case),
        list(entries.collect()),
        bits.map_or("null".to_string(), |t| t.to_string()),
        cone.len()
    )
}

/// Writes the cone with the label `case` in chunks into the folder `dir`, for
/// `scripts/klrw_cone_chunks.py`: `summands.json` (the cone without its differential), and for
/// each cube and each label of its summands a file with the components from these summands
/// inside the cube and one with their components to other cubes, and `index.json`, which lists
/// the chunks with their sizes and the labels of the summands.  The label of a summand is its
/// homological degree, or with `bits` its number in the cone without its last `bits` binary
/// digits.  The components of a file are sorted by their source.
///
/// `index.json` is written last, and an old one is removed first, so a folder with an index is
/// complete.  Other files that an earlier run left are not listed there.
pub fn write_chunks(
    dir: &str,
    case: &str,
    wt: &MinusculeWeight,
    cone: &Cone,
    bits: Option<u32>,
) -> Result<Vec<Chunk>, String> {
    std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {dir}: {e}"))?;
    let index = format!("{dir}/index.json");
    match std::fs::remove_file(&index) {
        Err(e) if e.kind() != ErrorKind::NotFound => {
            return Err(format!("cannot remove {index}: {e}"));
        }
        _ => {}
    }
    write_summands(dir, case, wt, cone)?;
    let mut chunks = Vec::new();
    for block in 0..cone.cubes.len() {
        chunks.extend(write_cube_chunks(dir, wt, cone, bits, block)?);
    }
    write_chunk_index(dir, case, wt, cone, bits, &chunks)?;
    Ok(chunks)
}

/// The label of the summand `a` of the cone, see [`write_chunks`].
fn chunk_label(cone: &Cone, bits: Option<u32>, a: usize) -> usize {
    bits.map_or_else(|| cone.h(a), |t| a.checked_shr(t).unwrap_or(0))
}

/// Writes the file `summands.json` of [`write_chunks`].
pub fn write_summands(
    dir: &str,
    case: &str,
    wt: &MinusculeWeight,
    cone: &Cone,
) -> Result<(), String> {
    let path = format!("{dir}/summands.json");
    write_file(&path, |out| write_cone(out, case, &[wt.dual, wt.k], cone, false))
}

/// Writes the file `index.json` of [`write_chunks`] for the chunks of all cubes, in the order of
/// the cubes.
pub fn write_chunk_index(
    dir: &str,
    case: &str,
    wt: &MinusculeWeight,
    cone: &Cone,
    bits: Option<u32>,
    chunks: &[Chunk],
) -> Result<(), String> {
    let label = |a: usize| chunk_label(cone, bits, a);
    let path = format!("{dir}/index.json");
    let reds = [wt.dual, wt.k];
    write_file(&path, |out| write_index(out, case, &reds, (cone, &label, bits), chunks))
}

/// Writes the files of [`write_chunks`] with the components from the summands of the cube `block`.
/// Of the components between the cubes only those of this cube are read.
pub fn write_cube_chunks(
    dir: &str,
    wt: &MinusculeWeight,
    cone: &Cone,
    bits: Option<u32>,
    block: usize,
) -> Result<Vec<Chunk>, String> {
    let (g, reds) = (&cone.cubes[block], [wt.dual, wt.k]);
    let label = |a: usize| chunk_label(cone, bits, a);
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for a in g.first..g.first + g.cube.len() {
        groups.entry(label(a)).or_default().push(a);
    }
    let mut chunks = Vec::new();
    for (label_here, sources) in groups {
        let new = |inner| Chunk {
            block,
            inner,
            label: label_here,
            components: 0,
            terms: 0,
            reach: BTreeSet::new(),
        };
        let inside =
            |a: usize| g.cube.outgoing(a - g.first).map(move |(b, x, sign)| (g.first + b, x, sign));
        chunks.extend(write_chunk(dir, &reds, (cone, &label), new(true), &sources, inside)?);
        let between = |a: usize| g.rows[a - g.first].iter().map(|(b, x)| (b as usize, x, 1));
        chunks.extend(write_chunk(dir, &reds, (cone, &label), new(false), &sources, between)?);
    }
    Ok(chunks)
}

fn write_block(
    out: &mut impl Write,
    case: &str,
    reds: &[u8],
    cube: &ReflectedBlock,
    tag: usize,
) -> std::io::Result<()> {
    let case = Value::from(case);
    write!(out, "{{\"case\":{case},\"conventions\":\"{CONVENTIONS}\",\"differential\":[")?;
    let mut first = true;
    for (a, (row, st)) in cube.rows.iter().zip(&cube.states).enumerate() {
        for (b, x) in row.iter() {
            write_component(out, &mut first, reds, st, (a, b as usize), x, 1)?;
        }
    }
    write!(out, "],\"source\":\"{CUBE_SOURCE}\",\"summands\":[")?;
    first = true;
    for (a, (st, shift)) in cube.states.iter().zip(&cube.shifts).enumerate() {
        // the degree is the number of bound strands
        let h = a.count_ones() as usize;
        write!(out, "{}", separator(&mut first))?;
        write_summand(out, reds, st, (a, h, tag), *shift)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::blockcube::{BlockCube, Run, Side, Tables};
    use crate::grading::Multigrading;
    use Strand::{Black as B, Red as R};

    fn term(src: &[Strand], word: &[Op], coeff: i64) -> String {
        let mut out = Vec::new();
        write_term(&mut out, &[6, 1], src, word, coeff).unwrap();
        String::from_utf8(out).unwrap()
    }

    #[test]
    fn terms() {
        let src = [R(0), B(2), B(3), B(2), R(1)];
        let word = [Op::dot(1), Op::dot(1), Op::dot(3), Op::cross(2), Op::cross(0)];
        assert_eq!(
            term(&src, &word, -3),
            "{\"coeff\":\"-3\",\"dots\":{\"x_2_1\":2,\"x_2_2\":1},\"laurent\":{},\
             \"right_state\":\"V2 W6 V2 V3 W1\",\"word\":[3,1]}"
        );
        assert_eq!(
            term(&src[..1], &[], 1),
            "{\"coeff\":\"1\",\"dots\":{},\"laurent\":{},\"right_state\":\"W6\",\"word\":[]}"
        );
    }

    #[test]
    fn dots_are_sorted_as_strings() {
        let text = term(&[B(1); 10], &[Op::dot(1), Op::dot(9)], 1);
        assert!(text.contains("\"dots\":{\"x_1_10\":1,\"x_1_2\":1}"), "{text}");
    }

    #[test]
    fn the_cube_of_one_strand() {
        let wt = MinusculeWeight::new('A', 1, 1).unwrap();
        let grad = Multigrading::new(&wt, &[1, 1]);
        let run = Run::default();
        let (cube, _) =
            BlockCube::new(&wt, &grad, Side::Right, &[1], &mut Tables::new(), &run).unwrap();
        let block = ReflectedBlock::new(&wt, &cube, Side::Right, &[], &[1], true).unwrap();
        let mut out = Vec::new();
        write_block(&mut out, "a \"label\"", &[1, 1], &block, 7).unwrap();
        let data: Value = serde_json::from_slice(&out).unwrap();
        assert_eq!(data["case"], "a \"label\"");
        let edge = &data["differential"][0];
        assert_eq!((&edge["src"], &edge["tgt"]), (&Value::from(1), &Value::from(0)));
        let summands = data["summands"].as_array().unwrap();
        assert_eq!(summands.len(), 2);
        for (id, summand) in summands.iter().enumerate() {
            assert_eq!(summand["id"], id);
            assert_eq!(summand["h"], id);
            assert_eq!(summand["type"], 7);
            assert_eq!(summand["idempotent"][0]["right_state"], summand["state"]);
        }
    }
}
