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

/-! # The cup module for `sl₅`, `ω₁`: a projective resolution computed in this repository

The KLRW algebra `A` of type `A₄` (the Dynkin diagram `SimpleGraph.pathGraph 4`, with the vertices
`0, 1, 2, 3` for the colours `1, 2, 3, 4` of the data), with black strands `α₁ + α₂ + α₃ + α₄` and
two red strands, labeled by the fundamental weight `ω₁` and its dual `ω₄`, over `ℤ` with all
parameters equal to `1`. Let `X` be the state `cupState` and `f` the violated idempotent. The
theorem `exists_projectiveResolution` of this file says: there is a projective resolution of the
left module `A e_X / A f A e_X` whose complex is the complex of projective left modules of the
certificate `cert`. The theorem `exists_projectiveResolution_baseChange` says the same over every
commutative ring.

Everything is done by the commands of `KLRW/Certificate/Command.lean`, from the type and the state
alone; no file of `klrw_project` is used.

* `klrw_complex` computes the complex, the file `Sl5Omega1/complex.json`, if it is missing
  (`scripts/klrw_complex.py`: the linear strand, 80 summands, `1, 5, 11, 15, 16, 15, 11, 5, 1` in
  the degrees `0` to `8`, and 320 components of the differential).
* `klrw_certificate` reads this file and checks that it is a complex of projective modules.
* `klrw_resolve` reads the other files of `Sl5Omega1/` and proves the theorems. These files are
  written by the solver `scripts/klrw_homotopy.py` if they are missing: witnesses of exactness at 31
  base states, reductions of the other 329 of the 360 states to these, and the factorizations in
  degree `0` (none is needed here: every summand of degree `1` sits at a violated state).

The contracting homotopies are stored modulo the dots: only the terms without dots of their
images and boundaries, which the check lifts to contracting homotopies
(`KLRW/Certificate/HomotopyModDots.lean`). This is the form in which `klrw_resolve` has this
solver write them; `with reductions` chooses this solver, in place of the solver of family
witnesses (`KLRW/Certificate/Family.lean`).

The definitions of the structure and of the state are the ones that `klrw_case?`
(`KLRW/Certificate/CaseCommand.lean`) suggests for the complex. Neither script is trusted: all
theorems are about the data that Lean read and checked. That the complex is the linear strand is a
property of the script, which Lean does not check.

**The checks are compiled evaluations** (`native_decide`): `cert_summands_length`, `check_cert`,
`complex`, `isExactAt_cert`, `projectiveResolution`, `exists_projectiveResolution` and their
versions over other rings depend on the axioms that `native_decide` adds for these evaluations, that
is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`complex.json`, `states_000.json`, `states_001.json`,
`states_002.json`, `factorizations.json`, `reductions.json`):
`4c3fa47df421c962b7962d957ae72f106a4f82dd08b9f78406fc439adf6e24af`
`0ca5205511afe8708308ab4613a3a074c121f58797c6012dee2870787885980b`
`5750bf98b88cc3a48d5eae4ad7e32e2daae7b0fe0964fec3752f5bb567719f96`
`7d3b35d464600c5411bd703d65ba46274458894a196774d72c75e2446de2a4a0`
`6091b07628291050b6df0089e2f00d23fdcbb796076343e6be578858ea57a5de`
`832eb2bc9553221edb79b7d788407d4e51039eac2136bd40972a327cf8174ebf`
-/

@[expose] public section

namespace KLRW.Certificate.Sl5Omega1

open KLRW

klrw_complex "Sl5Omega1/complex.json" for "A4_w1" at "W1 V1 V2 V3 V4 W4"

/-- The KLRW structure of type `A₄` with black strands `α₁ + α₂ + α₃ + α₄` and two red strands
labeled `ω₁` and `ω₄`. -/
def structureA4 : KLRWStructure (SimpleGraph.pathGraph 4) 2 where
  blackStrands := simpleRoot _ 0 + simpleRoot _ 1 + simpleRoot _ 2 + simpleRoot _ 3
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 3]

klrw_certificate "Sl5Omega1/complex.json" for structureA4
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 4)

/-- The state of the first summand of the complex: the black strands `1, 2, 3, 4` between the two
red strands. -/
def cupState : List (StrandData (Fin 4) 2) :=
  [.red 0, .black 0, .black 1, .black 2, .black 3, .red 1]

klrw_resolve for check_cert at cupState in "Sl5Omega1" from "Sl5Omega1/complex.json"
  with reductions

end KLRW.Certificate.Sl5Omega1
