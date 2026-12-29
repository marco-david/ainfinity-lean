/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ConeSoundness
public import KLRW.Certificate.Deformation
public import KLRW.Certificate.GradedResolution
public import KLRW.Deformation.NamedCone

/-! # Deformations of a certified cone around unit parameters

Let a raw certificate pass `RawCertificate.check` and `checkCone` for the named states `Ys`, at
parameters `θ₀` that are units, and let the state `Ys[k₀]` be minuscule. Then the complex of the
certificate is an iterated cone that resolves the cup module of `Ys[k₀]`. The complex of a
certificate is graded, so `KLRW/Deformation/NamedCone.lean` applies if the shifts pass the test
`checkConeShift`: no summand of homological degree `1` or `2` has the shift of the first summand of
the block of `k₀`.

It follows that the differential of the certificate deforms in an essentially unique way to every
choice of parameters `θ` in a polynomial ring with the value `θ₀` at the origin. In contrast to
`KLRW/Certificate/Deformation.lean`, no witness of the rigidity is needed.

## Main definitions

* `checkConeShift cert a₀`: the test of the shifts.

## Main statements

* `isRigid_of_checkCone`, `isUnobstructed_of_checkCone`.
* `exists_deformation_of_checkCone`, `exists_gauge_of_checkCone`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRWAlg KLRW.Straightening MvPolynomial

/-- The test that no summand of homological degree `1` or `2` has the same shift as the summand
`a₀`. -/
def checkConeShift {S V : Type*} {numRed : ℕ} (cert : RawCertificate S V numRed)
    (a₀ : Fin cert.summands.length) : Bool :=
  (List.finRange cert.summands.length).all fun a =>
    decide (cert.summands[a.1].hdeg = 1 ∨ cert.summands[a.1].hdeg = 2 →
      cert.shift a ≠ cert.shift a₀)

lemma shift_ne_of_checkConeShift {S V : Type*} {numRed : ℕ} {cert : RawCertificate S V numRed}
    {a₀ : Fin cert.summands.length} (h : checkConeShift cert a₀ = true)
    (a : Fin cert.summands.length)
    (ha : cert.summands[a.1].hdeg = 1 ∨ cert.summands[a.1].hdeg = 2) :
    cert.shift a ≠ cert.shift a₀ :=
  of_decide_eq_true (List.all_eq_true.1 h a (List.mem_finRange a)) ha

variable {V : Type*} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S : Type*} [CommRing S] [DecidableEq S] {θ₀ : KLRWParams S Γ}
variable {P : KLRWStructure Γ 2} {cert : RawCertificate S V 2} {Ys : List (KLRWObject P)}
variable (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ₀.r i)) (ht : ∀ d, IsUnit (θ₀.t d)) (hu : ∀ i, IsUnit (θ₀.u i))
variable (hcert : cert.check θ₀ P = true) (h : checkCone θ₀ P cert Ys = true)
variable {k₀ : Fin Ys.length} (hk₀ : (Ys.get k₀).lastBlockLength = 0)
  (hX : (Ys.get k₀).IsMinuscule)
variable (hs : checkConeShift cert (coneFirst (checkCone_iff.1 h).2.1 k₀) = true)

include hw hr ht hu hk₀ hX hs

/-- **A certified cone is rigid at unit parameters.** -/
theorem isRigid_of_checkCone :
    IsRigid (grading θ₀ P) (fun a => ((cert.toIdempotentSumComplexOfCheck θ₀ P hcert).idem a).val)
      (cert.toIdempotentSumComplexOfCheck θ₀ P hcert).deg cert.shift
      (dMatrix (cert.toIdempotentSumComplexOfCheck θ₀ P hcert)) :=
  (isNamedCone_of_checkCone hr ht hu hcert h).isRigid_dMatrix hw hr ht hu
    (fun _ hl => eq_of_lastBlockLength_getElem_eq_zero_of_checkNamedStates
      (checkCone_iff.1 h).1 hl hk₀) hk₀ hX (cert.isGradedComplex hcert)
    fun a ha => shift_ne_of_checkConeShift hs a (.inl ha)

/-- **A certified cone is unobstructed at unit parameters.** -/
theorem isUnobstructed_of_checkCone :
    IsUnobstructed (grading θ₀ P)
      (fun a => ((cert.toIdempotentSumComplexOfCheck θ₀ P hcert).idem a).val)
      (cert.toIdempotentSumComplexOfCheck θ₀ P hcert).deg cert.shift
      (dMatrix (cert.toIdempotentSumComplexOfCheck θ₀ P hcert)) :=
  (isNamedCone_of_checkCone hr ht hu hcert h).isUnobstructed_dMatrix hw hr ht hu
    (fun _ hl => eq_of_lastBlockLength_getElem_eq_zero_of_checkNamedStates
      (checkCone_iff.1 h).1 hl hk₀) hk₀ hX (cert.isGradedComplex hcert)
    fun a ha => shift_ne_of_checkConeShift hs a (.inr ha)

variable {σ : Type*} {θ : KLRWParams (MvPolynomial σ S) Γ} (hθ : θ.map constantCoeff = θ₀)
include hcert hθ

/-- **The existence of deformations of a certified cone around unit parameters**, to every order in
the variables: for every `N` there is a graded matrix `D` over the parameters `θ` with the value of
the certificate at the origin whose square lies in the `N`-th power of the ideal of the
variables. -/
theorem exists_deformation_of_checkCone (N : ℕ) :
    ∃ D ∈ gradedEnd (grading θ P) (cert.stateIdem θ P) (fun a => cert.summands[a.1].hdeg)
        cert.shift 1,
      (∀ b a, baseChange constantCoeff θ (D b a) =
        RawElt.interp (θ.map constantCoeff) P (cert.dElt a b)) ∧
      ∀ b a, (D * D) b a ∈
        idealOfVars σ S ^ N • (⊤ : Submodule (MvPolynomial σ S) (KLRWAlg θ P)) := by
  subst hθ
  have hid := (Bool.and_eq_true_iff.1 (checkCone_iff.1 h).2.1).2
  choose X hg using cert.exists_stateIdem_eq_idemMorph (θ := θ) hcert
  obtain ⟨D, hD, hD₀, hDD⟩ := exists_mul_self_mem_of_isUnobstructed (θ := θ)
    (g := cert.stateIdem θ P) (fun a => hg a ▸ isIdempotentElem_idemMorph _)
    (fun a => hg a ▸ idemMorph_mem_grading θ _)
    (by rw [funext (cert.baseChange_stateIdem hcert hid)]
        exact (cert.isGradedComplex hcert).dMatrix_mem_gradedEnd) (dMatrix_mul_dMatrix _)
    (by rw [funext (cert.baseChange_stateIdem hcert hid)]
        exact isUnobstructed_of_checkCone hw hr ht hu hcert h hk₀ hX hs) N
  exact ⟨D, hD, fun b a => congrFun (congrFun hD₀ b) a, hDD⟩

/-- **The uniqueness of the deformations of a certified cone around unit parameters**: two
deformations of the differential over the parameters `θ` are conjugate by some `1 + H`, with `H = 0`
at the origin, to every order in the variables. -/
theorem exists_gauge_of_checkCone
    {D D' : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P)}
    (hD : cert.IsDeformation θ P D) (hD' : cert.IsDeformation θ P D') (N : ℕ) :
    ∃ H ∈ gradedEnd (grading θ P) (cert.stateIdem θ P) (fun a => cert.summands[a.1].hdeg)
        cert.shift 0,
      H.map (baseChange constantCoeff θ) = 0 ∧
      ∀ b a, (D' * (1 + H) - (1 + H) * D) b a ∈
        idealOfVars σ S ^ N • (⊤ : Submodule (MvPolynomial σ S) (KLRWAlg θ P)) := by
  subst hθ
  have hid := (Bool.and_eq_true_iff.1 (checkCone_iff.1 h).2.1).2
  choose X hg using cert.exists_stateIdem_eq_idemMorph (θ := θ) hcert
  refine exists_gauge_of_isRigid (fun a => hg a ▸ isIdempotentElem_idemMorph _)
    (fun a => hg a ▸ idemMorph_mem_grading θ _) hD.mem_gradedEnd hD'.mem_gradedEnd hD.mul_self
    hD'.mul_self ((hD'.map_baseChange hcert).trans (hD.map_baseChange hcert).symm) ?_ N
  rw [hD.map_baseChange hcert, funext (cert.baseChange_stateIdem hcert hid)]
  exact isRigid_of_checkCone hw hr ht hu hcert h hk₀ hX hs

end KLRW.Certificate
