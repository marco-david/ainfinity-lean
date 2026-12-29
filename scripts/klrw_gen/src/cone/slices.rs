//! The cone of cubes in many runs of the program, with files in between.
//!
//! The components between the cubes are computed one *slice* at a time: the slice `(k, h)` has
//! the components from the summands of the homological degree `h` of the cube `k` to the cubes of
//! a lower level.  Every component lowers the homological degree of the cone by one, so a slice in
//! the degree `d` of the cone (the level of the cube plus `h`) needs, besides the cubes, only
//! components that start in the degree `d - 1`: those of the slice `(k, h - 1)`, if `h > 0`, and
//! those of the cubes of a lower level.  Hence
//!
//! * the slices of one degree `d` do not need each other, and can be computed at the same time;
//! * a run holds the components that start in one degree, not the whole cone;
//! * a run that is stopped loses one slice.
//!
//! The components are those that [`Cone::new`] computes, and the chunks of the cone are the files
//! that [`write_chunks`](crate::export::write_chunks) writes, byte for byte.
//!
//! The folder of a cone has the files `cube_KK.bin` (a cube with its leading components) and
//! `case.json`, written by [`Slices::start`]; `slice_KK_HH.bin`, and `slice_KK_HH.json` with its
//! statistics, written by [`Slices::attach`]; and `chunks_KK.json`, the list of the chunks of a
//! cube, written by [`Slices::chunks`].  Every file is written under
//! another name first, so a file with its final name is complete.  A binary file starts with a hash
//! of the case and ends with a checksum, and is rejected if one of them is wrong.

use super::need::METHOD;
use super::{product_cubes, Cone, Found, Glued};
use crate::blockcube::Run;
use crate::cube::ProductCube;
use crate::dynkin::{cup_data, MinusculeWeight};
use crate::export::{
    state_str, write_chunk_index, write_cube_chunks, write_file, write_summands, Chunk,
};
use crate::grading::Deg;
use crate::trace;
use crate::types::Row;
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::fs::File;
use std::io::{BufReader, Error, ErrorKind, Read, Write};
use std::time::Instant;

/// The version of the files; a part of the hash of a case.  To be changed with their format, and
/// with every change of the generator that changes the components.
const VERSION: u32 = 1;

/// The first bytes of a binary file.
const MAGIC: &[u8; 8] = b"KLRWcone";

/// The hash FNV-1a of 64 bits.
#[derive(Clone, Copy)]
struct Hash(u64);

impl Hash {
    const START: Hash = Hash(0xcbf2_9ce4_8422_2325);

    fn add(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

/// A reader or a writer that hashes the bytes that pass through it.
struct Hashed<T> {
    inner: T,
    hash: Hash,
}

impl<T: Write> Write for Hashed<T> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let n = self.inner.write(bytes)?;
        self.hash.add(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.inner.flush()
    }
}

impl<T: Read> Read for Hashed<T> {
    fn read(&mut self, bytes: &mut [u8]) -> std::io::Result<usize> {
        let n = self.inner.read(bytes)?;
        self.hash.add(&bytes[..n]);
        Ok(n)
    }
}

/// Writes a binary file with the hash `case` at its start and a checksum at its end.
fn write_binary(
    path: &str,
    case: u64,
    write: impl FnOnce(&mut dyn Write) -> std::io::Result<()>,
) -> Result<(), String> {
    write_file(path, |out| {
        let mut out = Hashed { inner: out, hash: Hash::START };
        out.write_all(MAGIC)?;
        out.write_all(&case.to_le_bytes())?;
        write(&mut out)?;
        let sum = out.hash.0.to_le_bytes();
        out.inner.write_all(&sum)
    })
}

/// Reads a file of [`write_binary`]; an error if it belongs to another case or is damaged.
fn read_binary<T>(
    path: &str,
    case: u64,
    read: impl FnOnce(&mut dyn Read) -> std::io::Result<T>,
) -> Result<T, String> {
    let bad = |text: &str| Error::new(ErrorKind::InvalidData, text);
    let run = || -> std::io::Result<T> {
        let inner = BufReader::with_capacity(1 << 20, File::open(path)?);
        let mut inp = Hashed { inner, hash: Hash::START };
        let mut word = [0u8; 8];
        inp.read_exact(&mut word)?;
        if word != *MAGIC {
            return Err(bad("not a file of this program"));
        }
        inp.read_exact(&mut word)?;
        if u64::from_le_bytes(word) != case {
            return Err(bad("a file of another case or of another version"));
        }
        let out = read(&mut inp)?;
        let sum = inp.hash.0;
        inp.inner.read_exact(&mut word)?;
        if u64::from_le_bytes(word) != sum || inp.inner.read(&mut word)? != 0 {
            return Err(bad("the checksum is wrong"));
        }
        Ok(out)
    };
    run().map_err(|e| format!("cannot read {path}: {e}"))
}

/// A cube of a case, as `case.json` lists it.
#[derive(Clone, Serialize, Deserialize)]
pub struct CubeEntry {
    /// The homological degree of its first summand.
    pub level: usize,
    /// The number of its weight in the linear extension.
    pub tag: usize,
    /// The number of its first summand in the cone.
    pub first: usize,
    /// The number of its summands.
    pub size: usize,
    /// The state of its first summand.
    pub state: String,
}

/// The case of a folder: what determines the cone, and its cubes.
#[derive(Clone, Serialize, Deserialize)]
pub struct Case {
    /// The type of the diagram: `A`, `D` or `E`.
    pub typ: char,
    /// The rank.
    pub rank: usize,
    /// The number of the minuscule weight.
    pub weight: usize,
    /// The cup state.
    pub state: String,
    /// Whether the components between the cubes are found by the triangular lifting.
    pub lift: bool,
    /// Whether this lifting takes the unknowns by need, see [`Run::by_need`].
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub by_need: bool,
    /// The largest level of a cube, if there is a bound.
    pub max_level: Option<usize>,
    /// The cubes in their order.
    pub cubes: Vec<CubeEntry>,
}

impl Case {
    /// Reads `case.json` of the folder `dir`.
    pub fn read(dir: &str) -> Result<Case, String> {
        let path = format!("{dir}/case.json");
        let text = std::fs::read(&path).map_err(|e| format!("cannot read {path}: {e}"))?;
        serde_json::from_slice(&text).map_err(|e| format!("{path}: {e}"))
    }

    /// The minuscule weight and the colours of the cup state.
    pub fn data(&self) -> Result<(MinusculeWeight, Vec<u8>), String> {
        let tokens: Vec<&str> = self.state.split_whitespace().collect();
        cup_data(self.typ, self.rank, Some(self.weight), &tokens)
    }

    /// The title of the cone, as `klrw_gen cone` writes it.
    fn label(&self) -> String {
        format!("{}{}, w{}, cone of cubes", self.typ, self.rank, self.weight)
    }

    /// A hash of all fields but `cubes`, which follow from the others.
    fn hash(&self) -> u64 {
        let state: Vec<&str> = self.state.split_whitespace().collect();
        let mut text = format!(
            "{VERSION}|{}|{}|{}|{}|{}|{:?}",
            self.typ,
            self.rank,
            self.weight,
            state.join(" "),
            self.lift,
            self.max_level
        );
        if self.by_need {
            text += &format!("|by need {METHOD}");
        }
        let mut hash = Hash::START;
        hash.add(text.as_bytes());
        hash.0
    }
}

/// The components from one slice to one cube.
#[derive(Clone, Copy, Default, Serialize, Deserialize)]
pub struct PairStat {
    /// The number of components.
    pub components: u64,
    /// The number of their terms.
    pub terms: u64,
}

/// The statistics of a slice, the content of `slice_KK_HH.json`.
#[derive(Default, Serialize, Deserialize)]
pub struct SliceStat {
    /// The cube of the slice.
    pub cube: usize,
    /// The homological degree of its summands in the cube.
    pub degree: usize,
    /// The number of its summands.
    pub summands: usize,
    /// The time of the computation of the components in seconds, without reading and writing.
    pub seconds: f64,
    /// The number of threads.
    pub threads: usize,
    /// The components that stay inside the cube.
    pub inside: PairStat,
    /// The components to each of the cubes before.
    pub between: Vec<PairStat>,
    /// The number of paths of two components that start at the summands of the slice.
    pub paths: u64,
    /// The number of products of two terms along these paths: the work of the test of
    /// `d ∘ d = 0` for the rows of the slice.
    pub products: u64,
    /// The number of targets for which a system was solved.
    pub targets: u64,
    /// The most unknowns of a system, with those that `--by-need` adds after the solution for
    /// the size reduction.
    pub largest: u64,
    /// The largest absolute value of a coefficient of a solution.
    pub coefficient: u64,
    /// Whether the rows of the slice were tested (`d ∘ d = 0`).
    pub checked: bool,
}

/// The cone in the folder `dir`, with the components between the cubes that were read so far.
pub struct Slices<'a> {
    dir: String,
    case: Case,
    cone: Cone<'a>,
    /// For each cube the leading components from its first summand.
    leading: Vec<Row>,
}

impl<'a> Slices<'a> {
    /// Computes the cubes of a case and their leading components and writes them into the folder
    /// `dir`.  `wt` and `seq` are [`Case::data`]; the field `cubes` of `case` is not used.
    pub fn start(
        dir: &str,
        mut case: Case,
        (wt, seq): (&MinusculeWeight, &[u8]),
        run: &Run,
    ) -> Result<Case, String> {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {dir}: {e}"))?;
        let mut cone = Cone::empty(wt, run);
        let max_level = case.max_level.unwrap_or(usize::MAX);
        let hash = case.hash();
        case.cubes.clear();
        let mut first = 0;
        for (level, tag, cube) in product_cubes(wt, seq, max_level, run, &mut cone.blocks)? {
            let mut glued = Glued { first, level, tag, cube, shift: Deg::ZERO, rows: Vec::new() };
            let mut lead = Row::default();
            if level > 0 {
                (glued.shift, lead) = cone.leading(&glued.cube, level)?;
            }
            let k = case.cubes.len();
            write_binary(&format!("{dir}/cube_{k:02}.bin"), hash, |mut out| {
                glued.shift.as_slice().iter().try_for_each(|x| out.write_all(&x.to_le_bytes()))?;
                lead.write(&mut out)?;
                glued.cube.write(&mut out)
            })?;
            case.cubes.push(CubeEntry {
                level,
                tag,
                first,
                size: glued.cube.len(),
                state: state_str(&[wt.dual, wt.k], &glued.cube.state(0)),
            });
            first += glued.cube.len();
            cone.cubes.push(glued);
        }
        let text = serde_json::to_string_pretty(&case).map_err(|e| e.to_string())?;
        write_file(&format!("{dir}/case.json"), |out| writeln!(out, "{text}"))?;
        Ok(case)
    }

    /// Opens the folder `dir` and reads the cubes.  `wt` belongs to `case`, the content of
    /// `case.json`.
    pub fn open(
        dir: &str,
        case: Case,
        wt: &'a MinusculeWeight,
        run: &Run,
    ) -> Result<Slices<'a>, String> {
        let mut cone =
            Cone::empty(wt, &Run { lift_cone: case.lift, by_need: case.by_need, ..*run });
        let mut leading = Vec::new();
        for (k, entry) in case.cubes.iter().enumerate() {
            let path = format!("{dir}/cube_{k:02}.bin");
            let (shift, lead, cube) = read_binary(&path, case.hash(), |mut inp| {
                let mut shift = Deg::ZERO;
                for i in 0..shift.as_slice().len() {
                    let mut x = [0u8; 2];
                    inp.read_exact(&mut x)?;
                    shift[i] = i16::from_le_bytes(x);
                }
                Ok((shift, Row::read(&mut inp)?, ProductCube::read(&mut inp)?))
            })?;
            let CubeEntry { level, tag, first, size, .. } = *entry;
            if cube.len() != size || first != cone.len() {
                return Err(format!("{path}: not the cube that case.json describes"));
            }
            leading.push(lead);
            cone.sources.resize_with(first + size, Vec::new);
            let rows = vec![Row::default(); size];
            cone.cubes.push(Glued { first, level, tag, cube, shift, rows });
        }
        Ok(Slices { dir: dir.into(), case, cone, leading })
    }

    /// The largest homological degree of a summand of the cube `k`.
    fn top(&self, k: usize) -> usize {
        self.cone.cubes[k].cube.h(self.cone.cubes[k].cube.len() - 1) as usize
    }

    /// The summands of the degree `h` of the cube `k`, by their numbers in the cube.
    fn members(&self, k: usize, h: usize) -> Vec<usize> {
        let cube = &self.cone.cubes[k].cube;
        (0..cube.len()).filter(|&a| cube.h(a) as usize == h).collect()
    }

    /// Reads the slice `(k, h)`.  A cube of the level 0 has no components to other cubes and no
    /// slices.
    fn load(&mut self, k: usize, h: usize) -> Result<(), String> {
        if self.cone.cubes[k].level == 0 || h > self.top(k) {
            return Ok(());
        }
        let members = self.members(k, h);
        let rows = read_binary(&slice_file(&self.dir, k, h), self.case.hash(), |mut inp| {
            members.iter().map(|_| Row::read(&mut inp)).collect::<std::io::Result<Vec<Row>>>()
        })?;
        for (a, row) in members.into_iter().zip(rows) {
            self.cone.cubes[k].rows[a] = row;
        }
        Ok(())
    }

    /// Computes the slice `(k, h)` and writes it.  The slices of the cubes of a lower level in the
    /// degree of the cone before that of this slice, and the slice `(k, h - 1)` if `h > 0`, must be
    /// there.
    /// With `check`, tests that the rows of the slice satisfy `d ∘ d = 0`.
    pub fn attach(&mut self, k: usize, h: usize, check: bool) -> Result<SliceStat, String> {
        let level = self.cone.cubes.get(k).ok_or(format!("there is no cube {k}"))?.level;
        if level == 0 || h > self.top(k) {
            return Err(format!("there is no slice to compute in the degree {h} of the cube {k}"));
        }
        let before = level + h - 1;
        let levels: Vec<usize> = self.case.cubes[..k].iter().map(|c| c.level).collect();
        for (j, &lower) in levels.iter().enumerate().filter(|l| *l.1 < level) {
            self.load(j, before - lower)?;
            let glued = &self.cone.cubes[j];
            for (a, row) in glued.rows.iter().enumerate() {
                for (b, _) in row.iter() {
                    self.cone.sources[b as usize].push((glued.first + a) as u32);
                }
            }
        }
        // the summands of a cube are not sources for its own components
        match h {
            0 => self.cone.cubes[k].rows[0] = self.leading[k].clone(),
            _ => self.load(k, h - 1)?,
        }
        let part = self.members(k, h);
        let (clock, traced) = (Instant::now(), trace::start());
        let found = self.cone.components_of(&self.cone.cubes[k], &part);
        let found = found.into_iter().collect::<Result<Vec<Found>, String>>()?;
        trace::slice(k, h, traced);
        let mut stat = SliceStat {
            cube: k,
            degree: h,
            summands: part.len(),
            seconds: clock.elapsed().as_secs_f64(),
            threads: rayon::current_num_threads(),
            targets: found.iter().map(|f| f.leaves as u64).sum(),
            largest: found.iter().map(|f| f.largest as u64).max().unwrap_or(0),
            coefficient: found
                .iter()
                .flat_map(|f| f.coefficients.iter().copied())
                .max()
                .unwrap_or(0),
            checked: check,
            ..SliceStat::default()
        };
        for (&a, f) in part.iter().zip(found) {
            self.cone.cubes[k].rows[a] = f.row;
        }
        let first = self.cone.cubes[k].first;
        if check {
            let row = |alg: &mut _, &a: &usize| self.cone.check_row(alg, first + a);
            let init = || self.cone.algebra();
            part.par_iter().map_init(init, row).collect::<Result<(), String>>()?;
        }
        self.count(k, &part, &mut stat);
        let rows = &self.cone.cubes[k].rows;
        write_binary(&slice_file(&self.dir, k, h), self.case.hash(), |mut out| {
            part.iter().try_for_each(|&a| rows[a].write(&mut out))
        })?;
        let text = serde_json::to_string(&stat).map_err(|e| e.to_string())?;
        write_file(&format!("{}/slice_{k:02}_{h:02}.json", self.dir), |out| {
            writeln!(out, "{text}")
        })?;
        Ok(stat)
    }

    /// Counts the components and the products of the summands `part` of the cube `k`.
    fn count(&self, k: usize, part: &[usize], stat: &mut SliceStat) {
        let cone = &self.cone;
        stat.between = vec![PairStat::default(); k];
        // the numbers of components and of terms from a target
        let mut sizes: FxHashMap<usize, (u64, u64)> = FxHashMap::default();
        for &a in part {
            for (b, x, _) in cone.outgoing(cone.cubes[k].first + a) {
                let j = cone.block(b);
                let pair = if j == k { &mut stat.inside } else { &mut stat.between[j] };
                pair.components += 1;
                pair.terms += x.terms() as u64;
                let (paths, terms) = *sizes.entry(b).or_insert_with(|| {
                    cone.outgoing(b).fold((0, 0), |s, y| (s.0 + 1, s.1 + y.1.terms() as u64))
                });
                stat.paths += paths;
                stat.products += x.terms() as u64 * terms;
            }
        }
    }

    /// Writes the chunks of the cube `k` into the folder `out`, and their list into the folder of
    /// the cone.  All slices of the cube must be there.
    pub fn chunks(&mut self, out: &str, bits: Option<u32>, k: usize) -> Result<usize, String> {
        if k >= self.cone.cubes.len() {
            return Err(format!("there is no cube {k}"));
        }
        for h in 0..=self.top(k) {
            self.load(k, h)?;
        }
        std::fs::create_dir_all(out).map_err(|e| format!("cannot create {out}: {e}"))?;
        let chunks = write_cube_chunks(out, self.cone.wt, &self.cone, bits, k)?;
        let list = ChunkList { case: self.case.hash(), bits, chunks };
        let text = serde_json::to_string(&list).map_err(|e| e.to_string())?;
        write_file(&format!("{}/chunks_{k:02}.json", self.dir), |out| writeln!(out, "{text}"))?;
        Ok(list.chunks.len())
    }

    /// Writes `summands.json` and `index.json` into the folder `out`, which has the chunks of all
    /// cubes.
    pub fn index(&self, out: &str, bits: Option<u32>) -> Result<usize, String> {
        let mut chunks = Vec::new();
        for k in 0..self.cone.cubes.len() {
            let path = format!("{}/chunks_{k:02}.json", self.dir);
            let text = std::fs::read(&path).map_err(|e| format!("cannot read {path}: {e}"))?;
            let list: ChunkList =
                serde_json::from_slice(&text).map_err(|e| format!("{path}: {e}"))?;
            if list.case != self.case.hash() {
                let hint = "run `slices chunks` for this cube again";
                return Err(format!("{path}: the list is of another case or method; {hint}"));
            }
            if list.bits != bits {
                return Err(format!("{path}: the chunks have other labels"));
            }
            chunks.extend(list.chunks);
        }
        let (label, wt) = (self.case.label(), self.cone.wt);
        write_summands(out, &label, wt, &self.cone)?;
        write_chunk_index(out, &label, wt, &self.cone, bits, &chunks)?;
        Ok(chunks.len())
    }
}

/// The content of `chunks_KK.json`: the hash of the case, the value of `--chunk-bits` and the
/// chunks of a cube.  A list without the hash, of an older version, is not accepted.
#[derive(Serialize, Deserialize)]
struct ChunkList {
    #[serde(default)]
    case: u64,
    bits: Option<u32>,
    chunks: Vec<Chunk>,
}

/// The file of the slice `(k, h)`.
fn slice_file(dir: &str, k: usize, h: usize) -> String {
    format!("{dir}/slice_{k:02}_{h:02}.bin")
}
