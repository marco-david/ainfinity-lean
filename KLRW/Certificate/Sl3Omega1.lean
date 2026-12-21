/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.GradedResolution
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeA

/-! # The cup module for `sl₃`, `ω₁`: a projective resolution computed in this repository

The KLRW algebra `A` of type `A₂` (the Dynkin diagram `SimpleGraph.pathGraph 2`, with the vertices
`0, 1` for the colours `1, 2` of the data), with black strands `α₁ + α₂` and two red strands,
labeled by the fundamental weight `ω₁` and its dual `ω₂`, over `ℤ` with all parameters equal to `1`.
Let `X` be the state `cupState` and `f` the violated idempotent. The theorem
`exists_projectiveResolution` of this file says: there is a projective resolution of the left module
`A e_X / A f A e_X` whose complex is the complex of projective left modules of the certificate
`cert`. The theorem `exists_projectiveResolution_baseChange` says the same over every commutative
ring.

Everything is done by the commands of `KLRW/Certificate/Command.lean`, from the type and the state
alone; no file of `klrw_project` is used.

* `klrw_complex` computes the complex, the file `Sl3Omega1/complex.json`, if it is missing
  (`scripts/klrw_complex.py`: the linear strand, 12 summands, `1, 3, 4, 3, 1` in the degrees `0` to
  `4`, and 24 components of the differential).
* `klrw_certificate` reads this file and checks that it is a complex of projective modules.
* `klrw_resolve` reads the other files of `Sl3Omega1/` and proves the theorems. These files are
  written by the solver `scripts/klrw_homotopy.py` if they are missing: witnesses of exactness at 7
  base states, reductions of the other 5 of the 12 states to these, and the factorizations in degree
  `0` (none is needed here: every summand of degree `1` sits at a violated state).

The contracting homotopies are stored modulo the dots: only the terms without dots of their
images and boundaries, which the check lifts to contracting homotopies
(`KLRW/Certificate/HomotopyModDots.lean`). This is the form in which `klrw_resolve` has this
solver write them; `with reductions` chooses this solver, in place of the solver of family
witnesses (`KLRW/Certificate/Family.lean`).

The definitions of the structure and of the state are the ones that `klrw_case?`
(`KLRW/Certificate/CaseCommand.lean`) suggests for the complex. Neither script is trusted: all
theorems are about the data that Lean read and checked. That the complex is the linear strand is a
property of the script, which Lean does not check.

**The resolution is graded and linear** (`KLRW/Certificate/GradedResolution.lean`). No colour is
repeated, and every summand has offset `0` (`offset_eq_zero`). So the projective left module
`P_n` of the complex is a graded module over the graded KLRW algebra, generated in degree `n`,
and the differential has degree `0` (`isGradedComplex_deg`); the augmentation of
`projectiveResolution` to the graded module `A e_X / A f A e_X` has degree `0`
(`projectiveResolution_π_f_zero_mem_grading`).

**The checks are compiled evaluations** (`native_decide`): `cert_summands_length`, `check_cert`,
`complex`, `isExactAt_cert`, `projectiveResolution`, `exists_projectiveResolution` and their
versions over other rings, `offset_eq_zero`, `isGradedComplex_deg` and
`projectiveResolution_π_f_zero_mem_grading` depend on the axioms that `native_decide` adds for
these evaluations, that is, on the correctness of the Lean compiler.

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

/-! ## The resolution is graded and linear -/

open Submodule KLRWAlg

/-- The KLRW parameters of this file. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 2)

/-- The complex of the certificate, as finite data. -/
local notation "𝕋" => RawCertificate.toIdempotentSumComplexOfCheck θ₁ structureA2 cert check_cert

/-- The module `L = A e_X / A f A e_X` that the complex resolves, for the cup state `X`. -/
local notation "𝕃" => span (KLRWAlg θ₁ structureA2) {(Submodule.Quotient.mk
  (idemMorph θ₁ cupObject) : KLRWAlg θ₁ structureA2 ⧸
    TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {violatedIdem θ₁ structureA2}))}

/-- Every summand of the certificate has offset `0`: no colour is repeated. This is a compiled
evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem offset_eq_zero : ∀ a : Fin cert.summands.length, cert.summands[a.1].offset = 0 := by
  native_decide

/-- **The resolution is linear.** The complex of the certificate is graded with the generator of
every summand in its homological degree: the projective left module `P_n` is a graded module
over the KLRW algebra generated in degree `n`, and the differential has degree `0`. This depends
on the `native_decide` axioms of `check_cert` and `offset_eq_zero`. -/
theorem isGradedComplex_deg : IsGradedComplex (𝕋) fun a => ((𝕋).deg a : ℤ) :=
  cert.isGradedComplex_deg check_cert offset_eq_zero

/-- **The augmentation of the resolution has degree `0`.** It maps the elements of degree `j` of
`P_0` to elements of degree `j` of the graded module `A e_X / A f A e_X`. This depends on the
`native_decide` axioms of `projectiveResolution` and of `offset_eq_zero`. -/
theorem projectiveResolution_π_f_zero_mem_grading {j : ℤ} {x : leftModule (𝕋) 0}
    (hx : x ∈ leftGrading (𝕋) cert.shift 0 j) :
    (show 𝕃 from (projectiveResolution.π.f 0).hom x) ∈
      (𝕃).inducedGrading
        ((TwoSidedIdeal.span {violatedIdem θ₁ structureA2}).asIdeal.quotientGrading
          (grading θ₁ structureA2)) j :=
  cert.projectiveResolutionAt_π_f_zero_mem_grading_of_offset_eq_zero check_cert
    checkDegreeZero_cert isExactAt_cert cupObject_toList
    (offset_eq_zero ⟨0, length_pos_of_checkDegreeZero checkDegreeZero_cert⟩) hx

end KLRW.Certificate.Sl3Omega1
