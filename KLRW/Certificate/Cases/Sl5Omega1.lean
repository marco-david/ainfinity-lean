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

/-! # The cup module for `sl₅`, `ω₁`: a projective resolution

The KLRW algebra `A` of type `A₄` (the vertices `0, 1, 2, 3` of `SimpleGraph.pathGraph 4` are the
colours `1, 2, 3, 4` of the data), with black strands `α₁ + α₂ + α₃ + α₄` and red strands labeled
`ω₁` and `ω₄`, over `ℤ` with all parameters equal to `1`. Let `X` be the state `cupState` and `f`
the violated idempotent. `exists_projectiveResolution`: the complex of projective left modules of
the certificate `cert` is a projective resolution of `A e_X / A f A e_X`.
`klrw_resolve` also states this over other rings and for all parameters that are units, and that the
resolution is linear and minimal (see `klrw_resolution` in `KLRW/Certificate/Command.lean`).

* The complex (`scripts/klrw_complex.py`, the linear strand) has 80 summands,
  `1, 5, 11, 15, 16, 15, 11, 5, 1` in the degrees `0` to `8`, and 320 components of the
  differential.
* The witnesses (`scripts/klrw_homotopy.py`) are given at 31 of the 360 states; the other 329
  are reduced to these.

The scripts are not trusted: the theorems are about the data that Lean read and checked. That the
complex is the linear strand is a property of the script, which Lean does not check.

**The checks are compiled evaluations** (`native_decide`): `complex`, `projectiveResolution` and
every theorem that the commands of this file state, except `isValid_cupState`, depend on the
axioms that `native_decide` adds, that is, on the correctness of the Lean compiler.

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
