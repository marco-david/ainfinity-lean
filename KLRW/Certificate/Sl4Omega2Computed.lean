/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeA

/-! # The cup module for `sl₄`, `ω₂`: a projective resolution computed in this repository

The KLRW algebra `A` of type `A₃` (the Dynkin diagram `SimpleGraph.pathGraph 3`, with the vertices
`0, 1, 2` for the colours `1, 2, 3` of the data), with black strands `α₁ + 2α₂ + α₃` and two red
strands, both labeled by the fundamental weight `ω₂`, over `ℤ` with all parameters equal to `1`.
Let `X` be the state `cupState` and `f` the violated idempotent. The theorem
`exists_projectiveResolution` of this file says: there is a projective resolution of the left module
`A e_X / A f A e_X` whose complex is the complex of projective left modules of the certificate
`cert`. The theorem `exists_projectiveResolution_baseChange` says the same over every commutative
ring.

This is the statement of `KLRW.Certificate.Sl4Omega2.exists_projectiveResolution`
(`KLRW/Certificate/Sl4Omega2/Resolution.lean`) for another complex: there the complex is the
export of `klrw_project`, here it is computed from the type and the state alone, by the commands
of `KLRW/Certificate/Command.lean`, and no file of `klrw_project` is used. The colour `2` occurs
twice, so the summands are not all of the form `A e_Y`.

* `klrw_complex` computes the complex, the file `Sl4Omega2Computed/complex.json`, if it is missing
  (`scripts/klrw_complex.py`: 100 summands, `1, 6, 10, 24, 18, 24, 10, 6, 1` in the degrees `0` to
  `8`, and 435 components of the differential). 60 summands are `A e_Y`; the other 40 are `A g`
  for the idempotent `g` "a dot, then the crossing" at two neighbouring strands of colour `2`.
  The export of `klrw_project` has the same numbers of summands of both kinds in every degree.
* `klrw_certificate` reads this file and checks that it is a complex of projective modules.
* `klrw_resolve` reads the other files of `Sl4Omega2Computed/` and proves the theorems. These
  files are written by the solver `scripts/klrw_homotopy.py` if they are missing (a few minutes):
  witnesses of exactness at 28 base states, reductions of the other 152 of the 180 states to
  these, and the factorization in degree `0` of the one component from a summand of degree `1` at
  a state that is not violated.

The contracting homotopies are stored modulo the dots: only the terms without dots of their
images and boundaries, which the check lifts to contracting homotopies
(`KLRW/Certificate/HomotopyModDots.lean`). This is the form in which `klrw_resolve` has this
solver write them; `with reductions` chooses this solver, in place of the solver of family
witnesses (`KLRW/Certificate/Family.lean`).

The definitions of the structure and of the state are the ones that `klrw_case?`
(`KLRW/Certificate/CaseCommand.lean`) suggests for the complex. Neither script is trusted: all
theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): `cert_summands_length`, `check_cert`,
`complex`, `isExactAt_cert`, `projectiveResolution`, `exists_projectiveResolution` and their
versions over other rings depend on the axioms that `native_decide` adds for these evaluations, that
is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`complex.json`, `states_000.json`, `states_001.json`,
`factorizations.json`, `reductions.json`):
`58d05bd670ece090853ef88adbd33c142b87fc3718b2c3e000276bf5210fa8fd`
`72a73bdf7e39f140b9febdcd8cb2b5cf5e26d7d6ff548d3c158703f680bf5f71`
`9bb6116cdcd7e883ee1ddd5ef057f333d46c57ffa04ad84ad02227ca221bffd3`
`f620d512654b52b26ba9924acd842a0fd9cb53bf64535730cc8adb88754e3f02`
`8cb587a8e4dcf4572f0b9e19a0aa7d31161006b03ed4bc2b0d5f4117ab349c74`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Computed

open KLRW

klrw_complex "Sl4Omega2Computed/complex.json" for "A3_w2" at "W2 V2 V1 V3 V2 W2"

/-- The KLRW structure of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands
labeled `ω₂`. -/
def structureA3 : KLRWStructure (SimpleGraph.pathGraph 3) 2 where
  blackStrands := simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2
  redStrands := ![fundamentalWeight _ 1, fundamentalWeight _ 1]

klrw_certificate "Sl4Omega2Computed/complex.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state of the first summand of the complex: the black strands `2, 1, 3, 2` between the
two red strands. -/
def cupState : List (StrandData (Fin 3) 2) :=
  [.red 0, .black 1, .black 0, .black 2, .black 1, .red 1]

klrw_resolve for check_cert at cupState in "Sl4Omega2Computed"
  from "Sl4Omega2Computed/complex.json" with reductions

end KLRW.Certificate.Sl4Omega2Computed
