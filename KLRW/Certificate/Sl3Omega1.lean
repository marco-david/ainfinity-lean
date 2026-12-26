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

/-! # The cup module for `sl₃`, `ω₁`: a projective resolution

The KLRW algebra `A` of type `A₂` (the vertices `0, 1` of `SimpleGraph.pathGraph 2` are the
colours `1, 2` of the data), with black strands `α₁ + α₂` and red strands labeled `ω₁` and `ω₂`,
over `ℤ` with all parameters equal to `1`. Let `X` be the state `cupState` and `f` the violated
idempotent. `exists_projectiveResolution`: the complex of projective left modules of the
certificate `cert` is a projective resolution of `A e_X / A f A e_X`.
`klrw_resolve` also states this over other rings and for all parameters that are units, and that the
resolution is linear and minimal (see `klrw_resolution` in `KLRW/Certificate/Command.lean`).

* The complex (`scripts/klrw_complex.py`, the linear strand) has 12 summands, `1, 3, 4, 3, 1` in
  the degrees `0` to `4`, and 24 components of the differential.
* The witnesses (`scripts/klrw_homotopy.py`) are given at 7 of the 12 states; the other 5 are
  reduced to these.
* No colour is repeated, and every summand has offset `0` (`offset_eq_zero`), so `P_n` is
  generated in degree `n` (`isGradedComplex_deg`).
* The cup state is the only non-acyclic state, and its summands are in the degrees `0`, `2`,
  `4`, so no component of the differential joins two of them: the resolution is minimal
  (`comp_leftDRestrict_eq_zero`).

The scripts are not trusted: the theorems are about the data that Lean read and checked. That the
complex is the linear strand is a property of the script, which Lean does not check.

**The checks are compiled evaluations** (`native_decide`): `complex`, `projectiveResolution` and
every theorem that the commands of this file state, except `isValid_cupState`, depend on the
axioms that `native_decide` adds, that is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`complex.json`, `states_000.json`, `factorizations.json`,
`reductions.json`):
`de1fc0e8c9937fa3653a4ad08cd9a66f4cc8fdd007d2a0ed0a4695e36e16f0cc`
`10b11a9e0544f907f33c60e9e05e79977fb0578d73a2bd0c16b19e7963da8fcc`
`6091b07628291050b6df0089e2f00d23fdcbb796076343e6be578858ea57a5de`
`53da11606a41ed46cbbd75b8593bed89d7c70e99a8ceffaa06f66695d3e64b83`
-/

@[expose] public section

namespace KLRW.Certificate.Sl3Omega1

open KLRW

klrw_complex "Sl3Omega1/complex.json" for "A2_w1" at "W1 V1 V2 W2"

/-- The KLRW structure of type `A₂` with black strands `α₁ + α₂` and two red strands
labeled `ω₁` and `ω₂`. -/
def structureA2 : KLRWStructure (SimpleGraph.pathGraph 2) 2 where
  blackStrands := simpleRoot _ 0 + simpleRoot _ 1
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 1]

klrw_certificate "Sl3Omega1/complex.json" for structureA2
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 2)

/-- The state of the first summand of the complex: the black strands `1, 2` between the two
red strands. -/
def cupState : List (StrandData (Fin 2) 2) :=
  [.red 0, .black 0, .black 1, .red 1]

klrw_resolve for check_cert at cupState in "Sl3Omega1" from "Sl3Omega1/complex.json"
  with reductions

/-! ## The statement that `klrw_resolve` proves -/

open CategoryTheory in
/-- The result of this file, written out: the complex of the certificate is the complex of a
projective resolution of the cup module `A e_X / A f A e_X`. The other cases of this folder that
use `klrw_resolve` have the same statement for their structure. -/
example :
    let θ := KLRWParams.one ℤ (SimpleGraph.pathGraph 2)
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ structureA2)
        (Submodule.span (KLRWAlg θ structureA2)
          {(Submodule.Quotient.mk (idemMorph θ cupObject) : KLRWAlg θ structureA2 ⧸
            (TwoSidedIdeal.span {violatedIdem θ structureA2}).asIdeal)})),
      R.complex = leftChainComplex
        (cert.toIdempotentSumComplexOfCheck θ structureA2 check_cert) :=
  exists_projectiveResolution

end KLRW.Certificate.Sl3Omega1
