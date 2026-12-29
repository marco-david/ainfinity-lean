//! The options of the computations.

use std::time::Instant;

/// How the components of the vertices with a linear system are found; see the module documentation
/// of [`crate::blockcube`] for when the methods agree.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Method {
    /// The first stages of the frontier method (the swaps; with `Run::swaps_only` off also the
    /// matchings), then the triangular lifting.
    #[default]
    Lifting,
    /// All stages of the frontier method, as in Python.
    Frontier,
    /// Only the triangular lifting, to test it.
    LiftingOnly,
}

/// How to run the computation of the tables, and of the cone for which they are computed.
#[derive(Clone, Copy, Debug)]
pub struct Run {
    /// How the components are found.
    pub method: Method,
    /// The largest number of steps of the frontier method; 0 for the number of the method: 4
    /// for `Method::Frontier`, as in Python, and 1 before a lifting.
    pub steps: usize,
    /// Leave out the matchings: the vertices that the swaps do not solve are lifted.
    pub swaps_only: bool,
    /// Let the lifting use the word of the uncorrected component, and then change the lifted
    /// components by a boundary so that the leading component is a single diagram.  Without
    /// this a leaf of the lifting can have no solution.
    pub normalize: bool,
    /// Only for the cone ([`crate::cone::Cone`]), not used for the blocks: find the components
    /// between the cubes by the triangular lifting, not by the method of Python (systems over
    /// growing sets of targets).
    pub lift_cone: bool,
    /// With [`Run::lift_cone`]: ask only for the unknowns that the right side needs, and reduce the
    /// solutions in small subsystems.  This is faster and finds other, shorter components.
    pub by_need: bool,
    /// Report on stderr after this many vertices of a block (0: never).  The vertices are solved
    /// in parallel in batches of this size, so a small number is slow.
    pub progress: usize,
    /// Give up when a vertex would start after this time.
    pub deadline: Option<Instant>,
}

impl Default for Run {
    fn default() -> Run {
        let method = Method::default();
        Run {
            method,
            steps: 0,
            swaps_only: true,
            normalize: true,
            lift_cone: false,
            by_need: false,
            progress: 0,
            deadline: None,
        }
    }
}

impl Run {
    /// The largest number of steps of the frontier method in this run.
    pub(super) fn frontier_steps(&self) -> usize {
        match (self.steps, self.method) {
            (0, Method::Frontier) => 4,
            (0, _) => 1,
            (steps, _) => steps,
        }
    }
}
