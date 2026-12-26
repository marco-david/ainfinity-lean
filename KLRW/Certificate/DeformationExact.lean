/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Deformation
public import KLRW.Deformation.Exact

/-! # Exact uniqueness of the corrected differential of a certificate complex

`KLRW/Certificate/Deformation.lean` shows that two deformations `D`, `D'` of the differential of a
certificate with a checked witness of rigidity are gauge equivalent modulo every power of the
ideal of the variables. This file shows that they are gauge equivalent exactly, if they are also
homogeneous for a total degree in which the variables have positive degrees
(`KLRW/Grading/TotalGrading.lean`, `KLRW/Deformation/Exact.lean`): `D' * (1 + H) = (1 + H) * D`
for a graded endomorphism `H` that vanishes at the origin, with `1 + H` invertible.

The statement is about uniqueness only: it does not say that a deformation exists. That `D` and
`D'` are homogeneous for the total degree, with the same shifts `s'`, is a hypothesis on them. The
certificate does not check it.

## Main statements

* `RawCertificate.exists_gauge_eq_of_checkRigidity`: the statement for homogeneous parameters in a
  polynomial ring.
* `RawCertificate.exists_gauge_eq_univParams`: the statement for the universal parameters.
-/

public section

namespace KLRW.Certificate

open KLRWAlg MvPolynomial

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {P : KLRWStructure Γ numRed} {k : Type*} [CommRing k] [IsDomain k] [DecidableEq k]
  {cert : RawCertificate k V numRed} {w : GeneratorWeights V}
  {s' : Fin cert.summands.length → ℤ}

attribute [local instance] weightedGradedAlgebra

/-- **Uniqueness of the corrected differential of a certificate complex, exactly.** Let a raw
certificate over a domain `k`, checked at the parameters `θ₀`, have a witness of rigidity that
passes `checkRigidity`. Let `θ` be parameters in a polynomial ring over `k` that specialize to
`θ₀` at the origin and are homogeneous for weights `w` of the generators, where the variables have
positive degrees `v i`. Let `D`, `D'` be deformations of the differential of the certificate over
`θ` that are homogeneous for the total degree, with shifts `s'` of the summands. Then there is a
graded endomorphism `H` of homological degree `0`, homogeneous of total degree `0`, that vanishes
at the origin, such that `1 + H` is invertible and `D' * (1 + H) = (1 + H) * D`. -/
theorem RawCertificate.exists_gauge_eq_of_checkRigidity {σ : Type*}
    {θ : KLRWParams (MvPolynomial σ k) Γ} {θ₀ : KLRWParams k Γ} (hθ₀ : θ.map constantCoeff = θ₀)
    {v : σ → ℤ} (hv : ∀ i, 0 < v i) (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (hc : cert.check θ₀ P = true)
    (wit : RawRigidityWitness k V numRed) (hwit : checkRigidity θ₀ P cert wit = true)
    {D D' : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P)}
    (hD : cert.IsDeformation θ P D) (hD' : cert.IsDeformation θ P D')
    (hDt : ∀ b a, D b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b))
    (hDt' : ∀ b a, D' b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b)) :
    ∃ H ∈ gradedEnd (grading θ P) (cert.stateIdem θ P) (fun a => cert.summands[a.1].hdeg)
        cert.shift 0,
      (∀ b a, H b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b)) ∧
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧ IsUnit (1 + H) ∧
      D' * (1 + H) = (1 + H) * D := by
  subst hθ₀
  have hg (a) := cert.stateIdem_eq_idemMorph θ
    (cert.toIdempotentSumComplexOfCheck_obj_toList (θ.map constantCoeff) P hc a)
  refine exists_gauge_eq_of_isRigid hv hθ (fun a => hg a ▸ isIdempotentElem_idemMorph _)
    (fun a => hg a ▸ idemMorph_mem_grading θ _) (fun a => hg a ▸ idemMorph_mem_totalGrading _)
    hD.mem_gradedEnd hD'.mem_gradedEnd hDt hDt' hD.mul_self hD'.mul_self
    ((hD'.map_baseChange hc).trans (hD.map_baseChange hc).symm) ?_
  rw [hD.map_baseChange hc,
    funext (cert.baseChange_stateIdem hc (all_checkIdemEqOne_of_checkRigidity hwit))]
  exact cert.isRigid_of_checkRigidity hc wit hwit

/-- The case of the universal parameters `r i`, `t (i, j)`, `u i`, for a certificate at the
parameters `0`: two deformations of its differential that are homogeneous for a total degree in
which all parameters have positive degrees, for instance the one of `GeneratorWeights.unit`, are
conjugate by some `1 + H`, where `H` vanishes at the origin. -/
theorem RawCertificate.exists_gauge_eq_univParams
    (hw : ∀ x : ParamIndex Γ, 0 < w.paramDegree x)
    (hc : cert.check (KLRWParams.zero k Γ) P = true)
    (wit : RawRigidityWitness k V numRed)
    (hwit : checkRigidity (KLRWParams.zero k Γ) P cert wit = true)
    {D D' : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlgUniv k P)}
    (hD : cert.IsDeformation (univParams k Γ) P D) (hD' : cert.IsDeformation (univParams k Γ) P D')
    (hDt : ∀ b a, D b a ∈ totalGrading (weightedHomogeneousSubmodule k w.paramDegree) w
      (univParams k Γ) P (s' a - s' b))
    (hDt' : ∀ b a, D' b a ∈ totalGrading (weightedHomogeneousSubmodule k w.paramDegree) w
      (univParams k Γ) P (s' a - s' b)) :
    ∃ H ∈ gradedEnd (grading (univParams k Γ) P) (cert.stateIdem (univParams k Γ) P)
        (fun a => cert.summands[a.1].hdeg) cert.shift 0,
      (∀ b a, H b a ∈ totalGrading (weightedHomogeneousSubmodule k w.paramDegree) w
        (univParams k Γ) P (s' a - s' b)) ∧
      H.map (KLRWAlg.baseChange constantCoeff (univParams k Γ)) = 0 ∧ IsUnit (1 + H) ∧
      D' * (1 + H) = (1 + H) * D :=
  exists_gauge_eq_of_checkRigidity (univParams_map_constantCoeff k) hw
    (univParams_isHomogeneous w) hc wit hwit hD hD' hDt hDt'

end KLRW.Certificate
