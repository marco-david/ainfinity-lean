//! Generator of KLRW certificates.  The arithmetic core: weights of minuscule representations,
//! the KLRW algebra at the parameters `r = t = u = 1`, its multigrading, bases of the graded
//! pieces, and sparse linear algebra over the integers.
//!
//! On top of it: the cubes of blocks ([`blockcube`]), their mirror images and products
//! ([`cube`]), the cone of cubes ([`cone`]) and its export ([`export`]).  The systems of the
//! lifting by need grow round after round ([`growing`]).
//!
//! On a second way: blocks that are built one strand at a time ([`strands`]), which have no cube.
//!
//! This is a port of parts of `scripts/klrw_weights.py`, `scripts/klrw_projectives.py` (both
//! imported by `scripts/klrw_brane.py`), `scripts/klrw_reference_check.py`,
//! `scripts/klrw_homotopy.py`, `scripts/klrw_block_cube.py`, `scripts/klrw_cube.py`,
//! `scripts/klrw_cone.py` and `scripts/klrw_lift.py`.  The functions of the core return
//! exactly what the Python functions named in their documentation return
//! (`tests/make_fixtures.py` and `klrw_gen selftest` compare them).  The cubes and the cone,
//! compared by `tests/compare.py`, can differ from Python where the triangular lifting is
//! used, see [`blockcube`].  Nothing here is trusted: Lean checks the certificates.
//!
//! `cargo test` does not run these comparisons with Python; it only compares two small cones with
//! those that Python wrote and that are stored in the repository.  The full differential test, from
//! the root of the repository, with `klrw_gen` for `scripts/klrw_gen/target/release/klrw_gen`:
//!
//! ```text
//! python3 scripts/klrw_gen/tests/make_fixtures.py DIR && klrw_gen selftest DIR/*.json
//! python3 scripts/klrw_cone.py ... --product --out REF.json && klrw_gen cone ... --out OUT.json
//! python3 scripts/klrw_gen/tests/compare.py REF.json OUT.json
//! ```
//!
//! Conventions: a word is in time order (the first operation is applied first), positions are
//! 0-based and relative to the current state, colours are 1-based (Bourbaki labels).

#![warn(missing_docs)]

pub mod algebra;
pub mod basis;
pub mod blockcube;
pub mod cone;
pub mod cube;
pub mod dynkin;
pub mod export;
pub mod grading;
pub mod growing;
mod normal_form;
pub mod solver;
pub mod strands;
pub mod system;
mod trace;
pub mod types;

pub use algebra::{end_state, Algebra, FirstFactor};
pub use basis::{hom_basis, reduced_word, HomSpace};
pub use dynkin::{
    cup_data, sequences, Diagram, MinusculeWeight, Weight, WeightSequences, MAX_RANK,
};
pub use grading::{Deg, Multigrading, PairEntry};
pub use solver::{solve, solve_reduced, IntSolver, Sparse};
pub use system::System;
pub use types::{Elt, Op, OpKind, Row, RowElt, State, Strand, Word, MAX_STRANDS};
