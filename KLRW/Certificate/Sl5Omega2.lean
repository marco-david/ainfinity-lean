/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.TypeA
public import KLRW.Certificate.Export
meta import KLRW.BaseChange
meta import KLRW.Certificate.Basic
meta import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Export

/-! # A certificate for `sl₅`, weight `ω₂`

The KLRW algebra of type `A₄` (the Dynkin diagram `SimpleGraph.pathGraph 4`, whose vertices
`0, 1, 2, 3` are the colours `1, 2, 3, 4` of the data) with black strands
`α₁ + 2α₂ + 2α₃ + α₄` and two red strands, labeled by the fundamental weight `ω₂` and its dual `ω₃`,
over `ℤ` with all parameters equal to `1`.

The certificate `cert` is read from the export `data/kosz26_A4_w2.json` of `klrw_project`
(`KLRW.Certificate.certificateOfExport`). It is a complex of 692 summands with 4847 components
of the differential. It is too large for the kernel, so the theorems below
evaluate `KLRW.Certificate.RawCertificate.check` in compiled code (`native_decide`): **each of
them depends on an axiom that `native_decide` adds for it**, that is, on the correctness of the
Lean compiler. So do the chain complex `complex` over `ℤ` and `complexOver S` over every
commutative ring `S`.

That the complex is a resolution (of the cup module) is not proved here.
-/

@[expose] public section

namespace KLRW.Certificate.Sl5Omega2

open KLRW KLRW.Straightening SimpleGraph CategoryTheory

/-- The KLRW structure of type `A₄` with black strands `α₁ + 2α₂ + 2α₃ + α₄` and two red strands
labeled `ω₂` and `ω₃`. -/
def structureA4 : KLRWStructure (pathGraph 4) 2 where
  blackStrands := simpleRoot _ 0 + 2 • simpleRoot _ 1 + 2 • simpleRoot _ 2 + simpleRoot _ 3
  redStrands := ![fundamentalWeight _ 1, fundamentalWeight _ 2]

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (pathGraph 4)

/-- The certificate, with coefficients in `ℤ`, read from the export of `klrw_project`. -/
def cert : RawCertificate ℤ (Fin 4) 2 :=
  certificateOfExport (finOfNat? 4) (include_str "../../data/kosz26_A4_w2.json")

/-- The fuel for each straightening. -/
def fuel : ℕ := 100000

/-- The certificate has 692 summands (compiled evaluation, `native_decide`). -/
theorem cert_summands_length : cert.summands.length = 692 := by native_decide

/-- Every summand is valid (compiled evaluation, `native_decide`). -/
theorem checkSummands_cert : checkSummands θ₁ structureA4 fuel cert = true := by
  native_decide

/-- Every component is a homogeneous morphism between its summands (compiled evaluation,
`native_decide`). -/
theorem checkComponents_cert : checkComponents θ₁ structureA4 fuel cert = true := by
  native_decide

/-- All rows of `d ≫ d = 0` (compiled evaluation, `native_decide`). -/
theorem checkRows_cert : checkRows θ₁ structureA4 fuel cert 0 692 = true := by
  native_decide

/-- The certificate passes the check. This depends on the `native_decide` axioms of the
four theorems above. -/
theorem check_cert : cert.check θ₁ structureA4 fuel = true := by
  rw [RawCertificate.check, checkSummands_cert, checkComponents_cert, cert_summands_length,
    checkRows_cert, Bool.and_self, Bool.and_self]

/-! ## The complex -/

/-- The complex of the certificate as a chain complex of formal direct summands of the KLRW
category over `ℤ`. It depends on the `native_decide` axioms of `check_cert`. -/
noncomputable def complex :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat θ₁ structureA4))) ℕ :=
  cert.toChainComplexOfCheck θ₁ structureA4 fuel check_cert

/-- The complex of the certificate over an arbitrary commutative ring `S`, with all parameters
equal to `1` (`KLRWParams.one_map`): the base change of the complex over `ℤ`. It depends on the
`native_decide` axioms of `check_cert`. -/
noncomputable def complexOver (S : Type*) [CommRing S] :
    ChainComplex (Idempotents.Karoubi
      (Mat_ (KLRWCat ((θ₁).map (Int.castRingHom S)) structureA4))) ℕ :=
  cert.toChainComplexOver θ₁ structureA4 fuel (Int.castRingHom S) check_cert

end KLRW.Certificate.Sl5Omega2
