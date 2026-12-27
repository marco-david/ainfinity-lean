/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Basic

/-! # The default grading shift of a state

`KLRW.Certificate.stateOffset` is the grading shift that a summand of a certificate has if its
export does not give one (`KLRW/Certificate/Export.lean`). It is `0` for a state in which no two
adjacent strands are equal. `KLRW/Certificate/GradedResolution.lean` states the linearity of a
resolution with these shifts.
-/

@[expose] public section

namespace KLRW.Certificate

/- The vertex type lives in `Type`, as for the readers of `KLRW/Certificate/Export.lean`. -/
variable {V : Type} [DecidableEq V] {numRed : ℕ}

/-- The grading shift of a summand at a state, if the export does not give one: the sum, over
the maximal runs of `k` equal adjacent strands, of `k (k - 1) / 2`. Only black strands form runs
of more than one strand. -/
def stateOffset (state : List (StrandData V numRed)) : ℕ :=
  ((state.splitBy (· == ·)).map fun run => run.length * (run.length - 1) / 2).sum

end KLRW.Certificate
