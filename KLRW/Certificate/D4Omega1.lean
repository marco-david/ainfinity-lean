/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Soundness
public import KLRW.Certificate.TypeD
public import KLRW.Certificate.D4Omega1Data
meta import KLRW.Certificate.Basic
meta import KLRW.Certificate.TypeD
meta import KLRW.Certificate.D4Omega1Data

/-! # A certificate for `D₄`, weight `ω₁`

The KLRW algebra of type `D₄` (the Dynkin diagram `KLRW.Certificate.dynkinD 4`, whose vertices
`0, 1, 2, 3` are the colours `1, 2, 3, 4` of the data, `1` being the central node) with black
strands `2α₁ + 2α₂ + α₃ + α₄` and two red strands, both labeled by the fundamental weight `ω₁`
(which is self-dual), over `ℚ` with all parameters equal to `1`. The coefficients of the
complex are not all integers (some are `±1/2`), so it is not defined over `ℤ`.

The certificate `cert` (from `KLRW.Certificate.D4Omega1Data`, where the coefficients are stored
as integers with the common denominator `coeffDenominator`) is a complex of 554 summands with
3888 components of the differential. It is too large for the kernel, so the theorems below
evaluate `KLRW.Certificate.RawCertificate.check` in compiled code (`native_decide`): **each of
them depends on an axiom that `native_decide` adds for it**, that is, on the correctness of the
Lean compiler. So does the chain complex `complex` over `ℚ`.

That the complex is a resolution (of the cup module) is not proved here.
-/

@[expose] public section

namespace KLRW.Certificate.D4Omega1

open KLRW KLRW.Straightening SimpleGraph CategoryTheory

/-- The KLRW structure of type `D₄` with black strands `2α₁ + 2α₂ + α₃ + α₄` (the vertices
`0, 1, 2, 3`) and two red strands labeled `ω₁`. -/
def structureD4 : KLRWStructure (dynkinD 4) 2 where
  blackStrands :=
    2 • simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2 + simpleRoot _ 3
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 0]

/-- All parameters equal to `1`, over `ℚ`. -/
def paramsOne : KLRWParams ℚ (dynkinD 4) where
  r _ := 1
  t _ := 1
  u _ := 1

/-- The certificate, with coefficients in `ℚ`: the stored integers divided by
`coeffDenominator`. -/
def cert : RawCertificate ℚ (Fin 4) 2 :=
  RawCertificate.ofCompact (fun z : ℤ => (z : ℚ) / coeffDenominator) summandData componentData

/-- The fuel for each straightening. -/
def fuel : ℕ := 100000

/-- The certificate has 554 summands (compiled evaluation, `native_decide`). -/
theorem cert_summands_length : cert.summands.length = 554 := by native_decide

/-- Every summand is valid (compiled evaluation, `native_decide`). -/
theorem checkSummands_cert : checkSummands paramsOne structureD4 fuel cert = true := by
  native_decide

/-- Every component is a homogeneous morphism between its summands (compiled evaluation,
`native_decide`). -/
theorem checkComponents_cert : checkComponents paramsOne structureD4 fuel cert = true := by
  native_decide

/-- All rows of `d ≫ d = 0` (compiled evaluation, `native_decide`). -/
theorem checkRows_cert : checkRows paramsOne structureD4 fuel cert 0 554 = true := by
  native_decide

/-- The certificate passes the check. This depends on the `native_decide` axioms of the
theorems above. -/
theorem check_cert : cert.check paramsOne structureD4 fuel = true := by
  rw [RawCertificate.check, checkSummands_cert, checkComponents_cert, cert_summands_length,
    checkRows_cert, Bool.and_self, Bool.and_self]

/-! ## The complex -/

/-- The complex of the certificate as a chain complex of formal direct summands of the KLRW
category of type `D₄` over `ℚ`. It depends on the `native_decide` axioms of `check_cert`. -/
noncomputable def complex :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat paramsOne structureD4))) ℕ :=
  cert.toChainComplexOfCheck paramsOne structureD4 fuel check_cert

end KLRW.Certificate.D4Omega1
