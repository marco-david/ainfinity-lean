//! Arithmetic core of the generator of KLRW certificates: weights of minuscule representations,
//! the KLRW algebra at the parameters `r = t = u = 1`, its multigrading, bases of the graded
//! pieces, and sparse linear algebra over the integers.
//!
//! This is a port of parts of `scripts/klrw_brane.py`, `scripts/klrw_reference_check.py`,
//! `scripts/klrw_homotopy.py` and `scripts/study/local_cone.py`.  Every function returns
//! exactly what the Python function named in its documentation returns
//! (`tests/make_fixtures.py` and `klrw_gen selftest` compare them).  Nothing here is trusted:
//! Lean checks the certificates.
//!
//! Conventions: a word is in time order (the first operation is applied first), positions are
//! 0-based and relative to the current state, colours are 1-based (Bourbaki labels).

#![warn(missing_docs)]

pub mod algebra;
pub mod basis;
pub mod dynkin;
pub mod grading;
pub mod solver;
pub mod types;

pub use algebra::{end_state, Algebra};
pub use basis::{hom_basis, permutations_between, reduced_word, HomSpace};
pub use dynkin::{cup_data, sequences, Diagram, MinusculeWeight, Weight, WeightSequences};
pub use grading::{Deg, Multigrading, PairEntry};
pub use solver::{solve_reduced, IntSolver, Sparse};
pub use types::{Elt, Op, OpKind, State, Strand, Word, MAX_STRANDS};
