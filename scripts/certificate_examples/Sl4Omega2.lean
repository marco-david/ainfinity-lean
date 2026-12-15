/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.TypeA
public import KLRW.Certificate.Sl4Omega2Data

/-! # A certificate for `sl₄`, weight `ω₂`

The KLRW algebra of type `A₃` (the Dynkin diagram `SimpleGraph.pathGraph 3`, whose vertices
`0, 1, 2` are the colours `1, 2, 3` of the data) with black strands `α₁ + 2α₂ + α₃` and two red
strands, both labeled by the fundamental weight `ω₂`, over `ℤ` with all parameters equal to `1`.

The certificate `cert` (from `KLRW.Certificate.Sl4Omega2Data`) is a complex of 100 summands with
432 components of the differential. The theorems below check it with
`KLRW.Certificate.RawCertificate.check`, evaluated by the Lean kernel (`decide +kernel`), so they
depend on no axiom beyond the three standard ones. The result is the chain complex `complex` of
formal direct summands of the KLRW category over `ℤ`, and `complexOver S` over every commutative
ring `S`.

`certDoubled` doubles one component; it is not a complex, and `checkRow` fails on it.

That the complex is a resolution (of the cup module) is not proved here.
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2

open KLRW KLRW.Straightening SimpleGraph CategoryTheory

/-- The KLRW structure of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands
labeled `ω₂`. -/
def structureA3 : KLRWStructure (pathGraph 3) 2 where
  blackStrands := simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2
  redStrands _ := fundamentalWeight _ 1

/-- All parameters equal to `1`, over `ℤ`. -/
def paramsOne : KLRWParams ℤ (pathGraph 3) where
  r _ := 1
  t _ := 1
  u _ := 1

/-- The certificate, with coefficients in `ℤ`. -/
def cert : RawCertificate ℤ (Fin 3) 2 :=
  RawCertificate.ofCompact id summandData componentData

/-- The fuel for each straightening (far more than needed: the longest straightening of `d ≫ d`
here takes 180 steps). -/
def fuel : ℕ := 100000

/-! ## The certificate passes the check

Each theorem is a separate kernel evaluation (`decide +kernel`), so that no single evaluation
needs much memory. -/

/-- The certificate has 100 summands. -/
theorem cert_summands_length : cert.summands.length = 100 := by decide +kernel

/-- Every summand is valid: its state is an object and its idempotent is idempotent. -/
theorem checkSummands_cert : checkSummands paramsOne structureA3 fuel cert = true := by
  decide +kernel

/-- Every component is a homogeneous morphism between its summands, in the right degrees. -/
theorem checkComponents_cert : checkComponents paramsOne structureA3 fuel cert = true := by
  decide +kernel

/-- Rows `0` to `4` of `d ≫ d = 0`. -/
theorem checkRows_cert_0 : checkRows paramsOne structureA3 fuel cert 0 5 = true := by
  decide +kernel

/-- Rows `5` to `9` of `d ≫ d = 0`. -/
theorem checkRows_cert_5 : checkRows paramsOne structureA3 fuel cert 5 5 = true := by
  decide +kernel

/-- Rows `10` to `14` of `d ≫ d = 0`. -/
theorem checkRows_cert_10 : checkRows paramsOne structureA3 fuel cert 10 5 = true := by
  decide +kernel

/-- Rows `15` to `19` of `d ≫ d = 0`. -/
theorem checkRows_cert_15 : checkRows paramsOne structureA3 fuel cert 15 5 = true := by
  decide +kernel

/-- Rows `20` to `24` of `d ≫ d = 0`. -/
theorem checkRows_cert_20 : checkRows paramsOne structureA3 fuel cert 20 5 = true := by
  decide +kernel

/-- Rows `25` to `29` of `d ≫ d = 0`. -/
theorem checkRows_cert_25 : checkRows paramsOne structureA3 fuel cert 25 5 = true := by
  decide +kernel

/-- Rows `30` to `34` of `d ≫ d = 0`. -/
theorem checkRows_cert_30 : checkRows paramsOne structureA3 fuel cert 30 5 = true := by
  decide +kernel

/-- Rows `35` to `39` of `d ≫ d = 0`. -/
theorem checkRows_cert_35 : checkRows paramsOne structureA3 fuel cert 35 5 = true := by
  decide +kernel

/-- Rows `40` to `44` of `d ≫ d = 0`. -/
theorem checkRows_cert_40 : checkRows paramsOne structureA3 fuel cert 40 5 = true := by
  decide +kernel

/-- Rows `45` to `49` of `d ≫ d = 0`. -/
theorem checkRows_cert_45 : checkRows paramsOne structureA3 fuel cert 45 5 = true := by
  decide +kernel

/-- Rows `50` to `54` of `d ≫ d = 0`. -/
theorem checkRows_cert_50 : checkRows paramsOne structureA3 fuel cert 50 5 = true := by
  decide +kernel

/-- Rows `55` to `59` of `d ≫ d = 0`. -/
theorem checkRows_cert_55 : checkRows paramsOne structureA3 fuel cert 55 5 = true := by
  decide +kernel

/-- Rows `60` to `64` of `d ≫ d = 0`. -/
theorem checkRows_cert_60 : checkRows paramsOne structureA3 fuel cert 60 5 = true := by
  decide +kernel

/-- Rows `65` to `69` of `d ≫ d = 0`. -/
theorem checkRows_cert_65 : checkRows paramsOne structureA3 fuel cert 65 5 = true := by
  decide +kernel

/-- Rows `70` to `74` of `d ≫ d = 0`. -/
theorem checkRows_cert_70 : checkRows paramsOne structureA3 fuel cert 70 5 = true := by
  decide +kernel

/-- Rows `75` to `79` of `d ≫ d = 0`. -/
theorem checkRows_cert_75 : checkRows paramsOne structureA3 fuel cert 75 5 = true := by
  decide +kernel

/-- Rows `80` to `84` of `d ≫ d = 0`. -/
theorem checkRows_cert_80 : checkRows paramsOne structureA3 fuel cert 80 5 = true := by
  decide +kernel

/-- Rows `85` to `89` of `d ≫ d = 0`. -/
theorem checkRows_cert_85 : checkRows paramsOne structureA3 fuel cert 85 5 = true := by
  decide +kernel

/-- Rows `90` to `94` of `d ≫ d = 0`. -/
theorem checkRows_cert_90 : checkRows paramsOne structureA3 fuel cert 90 5 = true := by
  decide +kernel

/-- Rows `95` to `99` of `d ≫ d = 0`. -/
theorem checkRows_cert_95 : checkRows paramsOne structureA3 fuel cert 95 5 = true := by
  decide +kernel

/-- All rows of `d ≫ d = 0`. -/
theorem checkRows_cert : checkRows paramsOne structureA3 fuel cert 0 100 = true := by
  simp only [show (100 : ℕ) = 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 + 5 +
    5 + 5 + 5 from rfl, checkRows_add]
  simp only [Nat.reduceAdd, checkRows_cert_0, checkRows_cert_5, checkRows_cert_10,
    checkRows_cert_15, checkRows_cert_20, checkRows_cert_25, checkRows_cert_30, checkRows_cert_35,
    checkRows_cert_40, checkRows_cert_45, checkRows_cert_50, checkRows_cert_55, checkRows_cert_60,
    checkRows_cert_65, checkRows_cert_70, checkRows_cert_75, checkRows_cert_80, checkRows_cert_85,
    checkRows_cert_90, checkRows_cert_95, Bool.and_self]

/-- The certificate passes the check. -/
theorem check_cert : cert.check paramsOne structureA3 fuel = true := by
  rw [RawCertificate.check, checkSummands_cert, checkComponents_cert, cert_summands_length,
    checkRows_cert, Bool.and_self, Bool.and_self]

/-! ## The complex -/

/-- The complex of the certificate as a chain complex of formal direct summands of the KLRW
category over `ℤ`. -/
noncomputable def complex :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat paramsOne structureA3))) ℕ :=
  cert.toChainComplexOfCheck paramsOne structureA3 fuel check_cert

/-- The image of `paramsOne` in any commutative ring: all parameters are `1`. -/
lemma paramsOne_map (S : Type*) [CommRing S] :
    paramsOne.map (Int.castRingHom S) = ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩ := by
  ext <;> simp [paramsOne]

/-- The complex of the certificate over an arbitrary commutative ring `S`, with all parameters
equal to `1` (`paramsOne_map`): the base change of the complex over `ℤ`. -/
noncomputable def complexOver (S : Type*) [CommRing S] :
    ChainComplex (Idempotents.Karoubi
      (Mat_ (KLRWCat (paramsOne.map (Int.castRingHom S)) structureA3))) ℕ :=
  ((cert.toIdempotentSumComplexOfCheck paramsOne structureA3 fuel check_cert).map
    (KLRWCat.baseChange (Int.castRingHom S) paramsOne)).toChainComplex

/-! ## Negative control -/

/-- The certificate with the component from summand `46` to summand `30` doubled. It is not a
complex: `d ≫ d` is not zero on the rows `46`, `65`, `68`, `70`, `71` and `79`. -/
def certDoubled : RawCertificate ℤ (Fin 3) 2 :=
  { cert with
    components := cert.components.map fun x =>
      if x.src = 46 ∧ x.tgt = 30 then { x with elt := x.elt.smul 2 } else x }

/-- The check of row `46` fails on `certDoubled`. -/
theorem checkRow_certDoubled : checkRow paramsOne structureA3 fuel certDoubled 46 = false := by
  decide +kernel

end KLRW.Certificate.Sl4Omega2
