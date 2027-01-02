//! The file for Lean, in the format of `KLRW/Certificate/Strand/Json.lean`.

use super::block::Line;
use super::cancel::Retract;
use super::modular::fraction;
use super::{PairBlock, Resolution, Step};
use crate::types::{Elt, OpKind, Strand};
use std::io::{Error, ErrorKind, Write};

type Written = std::io::Result<()>;

/// Writes the items with commas between them.
fn list<T>(
    out: &mut dyn Write,
    items: impl IntoIterator<Item = T>,
    mut write: impl FnMut(&mut dyn Write, T) -> Written,
) -> Written {
    out.write_all(b"[")?;
    for (i, x) in items.into_iter().enumerate() {
        if i > 0 {
            out.write_all(b",")?;
        }
        write(out, x)?;
    }
    out.write_all(b"]")
}

/// The terms `[coefficient, generators]`: `k` is a crossing, `-(k + 1)` a dot, and the generator
/// that is applied last comes first.  A coefficient is an integer `n` or a fraction `[n, d]`.
fn element(out: &mut dyn Write, x: &Elt) -> Written {
    list(out, x, |out, (word, c)| {
        match fraction(*c) {
            Some((n, 1)) => write!(out, "[{n},")?,
            Some((n, d)) => write!(out, "[[{n},{d}],")?,
            None => {
                let text = "a coefficient is not a small fraction";
                return Err(Error::new(ErrorKind::InvalidData, text));
            }
        }
        list(out, word.iter().rev(), |out, op| match op.kind() {
            OpKind::Cross(k) => write!(out, "{k}"),
            OpKind::Dot(k) => write!(out, "-{}", k + 1),
        })?;
        out.write_all(b"]")
    })
}

fn matrix(out: &mut dyn Write, rows: &[Line]) -> Written {
    let entries = rows.iter().enumerate().flat_map(|(a, r)| r.iter().map(move |(b, x)| (a, b, x)));
    list(out, entries, |out, (a, b, x)| {
        write!(out, "[{a},{b},")?;
        element(out, x)?;
        out.write_all(b"]")
    })
}

/// A matrix with the one source 0, or with `column` with the one target 0.
fn vector(out: &mut dyn Write, line: &Line, column: bool) -> Written {
    list(out, line, |out, (a, x)| {
        write!(out, "{}", if column { format!("[{a},0,") } else { format!("[0,{a},") })?;
        element(out, x)?;
        out.write_all(b"]")
    })
}

/// A state; in a block with `one` red strand this is the strand 0.
fn state(out: &mut dyn Write, st: &[Strand], one: bool) -> Written {
    list(out, st, |out, s| match s {
        Strand::Red(m) => write!(out, "-{}", if one { 1 } else { m + 1 }),
        Strand::Black(c) => write!(out, "{}", c - 1),
    })
}

/// The fields of a retract, without braces.
fn retract(out: &mut dyn Write, r: &Retract, one: bool) -> Written {
    let m = &r.small;
    out.write_all(b"\"summands\":")?;
    list(out, 0..m.len(), |out, a| {
        write!(out, "[{},", m.summands[a].h)?;
        state(out, &m.object(a).state, one)?;
        out.write_all(b",")?;
        element(out, &m.object(a).idem)?;
        out.write_all(b"]")
    })?;
    out.write_all(b",\"components\":")?;
    matrix(out, &m.d)?;
    out.write_all(b",\"augmentation\":")?;
    vector(out, &m.u, true)?;
    out.write_all(b",\"lift\":")?;
    vector(out, &m.v, false)?;
    out.write_all(b",\"inclusion\":")?;
    matrix(out, &r.f)?;
    out.write_all(b",\"retraction\":")?;
    matrix(out, &r.g)?;
    out.write_all(b",\"homotopy\":")?;
    vector(out, &r.h, false)
}

fn step(out: &mut dyn Write, s: &Step) -> Written {
    write!(out, "{{\"letter\":{},\"map\":", s.letter - 1)?;
    matrix(out, &s.map)?;
    out.write_all(b",")?;
    retract(out, &s.retract, true)?;
    out.write_all(b"}\n")
}

fn block(out: &mut dyn Write, b: &PairBlock) -> Written {
    let [(s, m), (t, n)] = b.parts;
    write!(out, "{{\"fst\":[{s},{m}],\"snd\":[{t},{n}],")?;
    retract(out, &b.retract, false)?;
    out.write_all(b"}\n")
}

/// Writes the towers and blocks, without components between the blocks.  An error if a coefficient
/// is not a small fraction.  If all are integers, Lean can read the file over `ℤ`, and otherwise over
/// a ring such as `intAway 2`, the fractions whose denominators are powers of 2.
pub fn write(out: &mut dyn Write, case: &str, r: &Resolution) -> Written {
    write!(out, "{{\"source\":\"scripts/klrw_gen strands\",\"case\":{case:?},\"towers\":")?;
    list(out, &r.towers, |out, t| list(out, &t.steps, step))?;
    out.write_all(b",\"blocks\":")?;
    list(out, &r.blocks, block)?;
    out.write_all(b",\"maps\":[]}\n")
}

#[cfg(test)]
mod tests {
    use super::super::modular::{inverse, times};
    use super::*;
    use crate::types::Op;

    #[test]
    fn integers_and_fractions() {
        let half = Elt::from_terms(vec![
            (std::iter::once(Op::cross(1)).collect(), times(-3, inverse(2))),
            (std::iter::once(Op::dot(0)).collect(), -4),
        ]);
        let mut out = Vec::new();
        element(&mut out, &half).unwrap();
        let text = String::from_utf8(out).unwrap();
        assert!(["[[[-3,2],[1]],[-4,[-1]]]", "[[-4,[-1]],[[-3,2],[1]]]"].contains(&&text[..]));
    }
}
