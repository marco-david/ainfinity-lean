/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.TypeA
public import KLRW.Certificate.Sl5Omega2Data
meta import KLRW.Certificate.Basic
meta import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Sl5Omega2Data

/-! # A certificate for `sl₅`, weight `ω₂`

The KLRW algebra of type `A₄` (the Dynkin diagram `SimpleGraph.pathGraph 4`, whose vertices
`0, 1, 2, 3` are the colours `1, 2, 3, 4` of the data) with black strands
`α₁ + 2α₂ + 2α₃ + α₄` and two red strands, labeled by the fundamental weight `ω₂` and its dual `ω₃`,
over `ℤ` with all parameters equal to `1`.

The certificate `cert` (from `KLRW.Certificate.Sl5Omega2Data`) is a complex of 692 summands with
4847 components of the differential. It is too large for the kernel, so the theorems below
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
def paramsOne : KLRWParams ℤ (pathGraph 4) where
  r _ := 1
  t _ := 1
  u _ := 1

/-- The certificate, with coefficients in `ℤ`. -/
def cert : RawCertificate ℤ (Fin 4) 2 :=
  RawCertificate.ofCompact id summandData componentData

/-- The fuel for each straightening. -/
def fuel : ℕ := 100000

/-- The certificate has 692 summands. -/
theorem cert_summands_length : cert.summands.length = 692 := by native_decide

/-- Every summand is valid (compiled evaluation). -/
theorem checkSummands_cert : checkSummands paramsOne structureA4 fuel cert = true := by
  native_decide

/-- Every component is a homogeneous morphism between its summands (compiled evaluation). -/
theorem checkComponents_cert : checkComponents paramsOne structureA4 fuel cert = true := by
  native_decide

/-- All rows of `d ≫ d = 0` (compiled evaluation). -/
theorem checkRows_cert : checkRows paramsOne structureA4 fuel cert 0 692 = true := by
  native_decide

/-- The certificate passes the check (compiled evaluation). -/
theorem check_cert : cert.check paramsOne structureA4 fuel = true := by
  rw [RawCertificate.check, checkSummands_cert, checkComponents_cert, cert_summands_length,
    checkRows_cert, Bool.and_self, Bool.and_self]

/-! ## The complex -/

/-- The complex of the certificate as a chain complex of formal direct summands of the KLRW
category over `ℤ`. It depends on the `native_decide` axioms of `check_cert`. -/
noncomputable def complex :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat paramsOne structureA4))) ℕ :=
  cert.toChainComplexOfCheck paramsOne structureA4 fuel check_cert

/-- The image of `paramsOne` in any commutative ring: all parameters are `1`. -/
lemma paramsOne_map (S : Type*) [CommRing S] :
    paramsOne.map (Int.castRingHom S) = ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩ := by
  ext <;> simp [paramsOne]

/-- The complex of the certificate over an arbitrary commutative ring `S`, with all parameters
equal to `1` (`paramsOne_map`): the base change of the complex over `ℤ`. It depends on the
`native_decide` axioms of `check_cert`. -/
noncomputable def complexOver (S : Type*) [CommRing S] :
    ChainComplex (Idempotents.Karoubi
      (Mat_ (KLRWCat (paramsOne.map (Int.castRingHom S)) structureA4))) ℕ :=
  ((cert.toIdempotentSumComplexOfCheck paramsOne structureA4 fuel check_cert).map
    (KLRWCat.baseChange (Int.castRingHom S) paramsOne)).toChainComplex

end KLRW.Certificate.Sl5Omega2
