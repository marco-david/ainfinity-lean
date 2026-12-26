/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.MatrixProj
public import KLRW.Deformation.Polynomial
public import KLRW.ForMathlib.SMulTopFiltration
public import KLRW.Grading.TotalGradingBasis

/-! # Uniqueness of the corrected differential, exactly

`KLRW/Deformation/Polynomial.lean` shows that two graded differentials `D`, `D'` over a polynomial
ring `k[x_i]` of parameters that agree at the origin are gauge equivalent modulo every power of the
ideal of the variables, if the summands are rigid at the origin. The gauge transformation depends
on the power. This file shows that `D' * (1 + H) = (1 + H) * D` holds *exactly* for one `H`, if the
parameters and the differentials are also homogeneous for a second grading in which the variables
have positive degrees (`KLRW/Grading/TotalGrading.lean`), for some shifts `s'` of the summands.
Then `1 + H` is invertible, so `D'` and `D` are conjugate (`KLRW.isConj_of_isRigid`). Its inverse
is of the form `1 + H'` with `H'` graded (`KLRW.exists_mem_gradedEnd_one_add_mul_eq_one`), so
`1 + H` is an isomorphism of graded complexes.

For the universal parameters there are such gradings (`KLRW.univParams_isHomogeneous`): for the
weights `GeneratorWeights.unit` all variables have degree `1`.

## Proof

Take the induction on the order of `KLRW/Deformation/Polynomial.lean`. If the error `x` of a step
is homogeneous for the total degree, the correction `c` with `x + D * c - c * D ∈ I ^ (n + 1)` can
be replaced by its homogeneous component of the right degree: as `D` is homogeneous, taking
components commutes with the products with `D`, and it preserves `I ^ (n + 1)`. So for every `N`
there is a homogeneous `H` whose error lies in `I ^ N`. The error is homogeneous for both gradings,
hence zero if `N` is large: finitely many normal diagrams have a given `q`-degree, and the
variables have positive degrees (`KLRW.exists_forall_eq_zero_of_mem_pow`). In the same way the
power `H ^ N ∈ I ^ N` is zero for a large `N`, so `1 + H` is invertible.

## Main statements

* `KLRW.exists_gauge_eq_of_isRigid`: uniqueness of the differential up to gauge equivalence.
* `KLRW.isConj_of_isRigid`: the two differentials are conjugate.
* `KLRW.isNilpotent_of_mem_gradedEnd`: a homogeneous `H` that vanishes at the origin is nilpotent.
-/

public section

namespace KLRW

/-! ## The main theorem -/

open MvPolynomial KLRWAlg

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {P : KLRWStructure Γ numRed} {ι : Type*} [Fintype ι] {k σ : Type*} [CommRing k]
  {θ : KLRWParams (MvPolynomial σ k) Γ} {v : σ → ℤ} {w : GeneratorWeights V}
  {g : ι → KLRWAlg θ P} {deg : ι → ℕ} {s s' : ι → ℤ}

attribute [local instance] weightedGradedAlgebra

-- The total grading, for the degrees `v` of the variables and the weights `w` of the generators.
local notation "𝒯" => totalGrading (weightedHomogeneousSubmodule k v) w θ P

/-- A graded endomorphism for the `q`-grading and for the total degree is zero if it lies in a
large power of the ideal of the variables. -/
lemma exists_forall_gradedEnd_eq_zero (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w) (g : ι → KLRWAlg θ P) (deg : ι → ℕ)
    (s s' : ι → ℤ) (l : ℕ) :
    ∃ N : ℕ, ∀ x ∈ gradedEnd (grading θ P) g deg s l ⊓ gradedEnd 𝒯 g deg s' l,
      x ∈ idealOfVars σ k ^ N •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) → x = 0 := by
  choose N hN using fun b a : ι =>
    exists_forall_eq_zero_of_mem_pow (P := P) hv hθ (s a - s b) (s' a - s' b)
  refine ⟨Finset.univ.sup fun q : ι × ι => N q.1 q.2, fun x hx hxN => Matrix.ext fun b a => ?_⟩
  refine hN b a _ (hx.1 b a).2.2.2 (hx.2 b a).2.2.2
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right ?_)
      (Submodule.mem_smul_top_matrix_iff.1 hxN b a))
  exact Finset.le_sup (f := fun q : ι × ι => N q.1 q.2) (Finset.mem_univ (b, a))

/-- **The inductive step, for homogeneous endomorphisms.** If the summands are rigid at the origin,
the correction of `IsRigid.exists_add_sub_mem_smul_top` can be chosen homogeneous for the total
degree. -/
lemma IsRigid.exists_mem_inf_add_sub_mem_smul_top
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ grading θ P 0) (hg0' : ∀ a, g a ∈ 𝒯 0)
    {D : Matrix ι ι (KLRWAlg θ P)} (hD : D ∈ gradedEnd 𝒯 g deg s' 1)
    (hrig : IsRigid (grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) {n : ℕ} {x : Matrix ι ι (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd 𝒯 g deg s' 1)
    (hxn : x ∈ idealOfVars σ k ^ n •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))))
    (hDx : D * x + x * D ∈ idealOfVars σ k ^ (n + 1) •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P)))) :
    ∃ c ∈ gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd 𝒯 g deg s' 0,
      c ∈ idealOfVars σ k ^ n •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) ∧
      x + D * c - c * D ∈ idealOfVars σ k ^ (n + 1) •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) := by
  let := totalGradedRing P hθ
  obtain ⟨c, hc, hcn, hcD⟩ := hrig.exists_add_sub_mem_smul_top hgi hg0 hx.1 hxn hDx
  rw [Submodule.mem_smul_top_matrix_iff] at hcn hcD
  refine ⟨matrixProj 𝒯 s' c,
    matrixProj_mem hg0' (fun _ m _ hy => proj_totalGrading_mem_grading hy m) hc,
    Submodule.mem_smul_top_matrix_iff.2 fun b a => proj_totalGrading_mem_smul_top (hcn b a) _, ?_⟩
  rw [← matrixProj_mul_of_left_mem hD, ← matrixProj_mul_of_right_mem hD,
    ← matrixProj_eq_self hx.2, ← map_add, ← map_sub]
  exact Submodule.mem_smul_top_matrix_iff.2 fun b a => proj_totalGrading_mem_smul_top (hcD b a) _

/-- For every `N` there is a gauge transformation `1 + H` from `D` to `D'` modulo `I ^ N`, as in
`exists_gauge_of_isRigid`, with `H` homogeneous for the total degree. -/
lemma exists_mem_inf_gauge_of_isRigid [DecidableEq ι]
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hg0' : ∀ a, g a ∈ 𝒯 0) {D D' : Matrix ι ι (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd 𝒯 g deg s' 1)
    (hD' : D' ∈ gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd 𝒯 g deg s' 1)
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D'.map (KLRWAlg.baseChange constantCoeff θ) =
      D.map (KLRWAlg.baseChange constantCoeff θ))
    (hrig : IsRigid (grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) (N : ℕ) :
    ∃ H ∈ gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd 𝒯 g deg s' 0,
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧
      D' * (1 + H) - (1 + H) * D ∈ idealOfVars σ k ^ N •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) := by
  have h1 : (D' - D).map (KLRWAlg.baseChange constantCoeff θ) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), h0, sub_self]
  obtain ⟨H, hH, hH1, hHN⟩ := TwoSidedIdeal.exists_mul_one_add_sub_mem_smul_top
    (E₀ := gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd 𝒯 g deg s' 0)
    (E₁ := gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd 𝒯 g deg s' 1)
    (fun _ _ hx hy => mul_mem_gradedEnd_inf hx hy rfl)
    (fun _ _ hx hy => mul_mem_gradedEnd_inf hx hy rfl)
    (fun _ _ hx hy => mul_mem_gradedEnd_inf hx hy rfl) hD hD' hDD hDD'
    (map_baseChange_constantCoeff_eq_zero_iff.1 h1)
    (fun _ _ hx hxn hDx =>
      hrig.exists_mem_inf_add_sub_mem_smul_top hθ hgi hg0 hg0' hD.2 hx hxn hDx) N
  exact ⟨H, hH, map_baseChange_constantCoeff_eq_zero_iff.2 hH1, hHN⟩

/-- A graded endomorphism `H` for the two gradings that vanishes at the origin is nilpotent, if the
variables have positive degrees: its powers have bounded order. -/
lemma isNilpotent_of_mem_gradedEnd [DecidableEq ι] (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    {H : Matrix ι ι (KLRWAlg θ P)}
    (hH : H ∈ gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd 𝒯 g deg s' 0)
    (h0 : H.map (KLRWAlg.baseChange constantCoeff θ) = 0) : IsNilpotent H := by
  obtain ⟨N, hN⟩ := exists_forall_gradedEnd_eq_zero hv hθ g deg s s' 0
  have hp := AddSubgroup.mem_inf.2 ⟨pow_succ_mem_gradedEnd hH.1 N, pow_succ_mem_gradedEnd hH.2 N⟩
  rw [map_baseChange_constantCoeff_eq_zero_iff] at h0
  refine ⟨N + 1, hN _ hp (Submodule.smul_mono_left (Ideal.pow_le_pow_right N.le_succ) ?_)⟩
  exact TwoSidedIdeal.pow_mem_pow_smul_top h0 N.succ_pos

/-- **Uniqueness of the corrected differential, exactly.** Let `D` and `D'` be graded differentials
on the same graded projective right module `⊕ₐ g_a A` over the KLRW algebra `A` with coefficients in
a polynomial ring `R = k[x_i]`. Suppose that the variables have positive degrees `v i`, that the
parameters `θ` are homogeneous for weights `w` of the generators, and that `D` and `D'` are also
homogeneous for the total degree, with some shifts `s'` of the summands. If `D` and `D'` agree at
the origin `x = 0`, and the summands are rigid for their common value there, then there is a graded
endomorphism `H` of homological degree `0`, homogeneous of total degree `0`, that vanishes at the
origin, such that `1 + H` is invertible and `D' * (1 + H) = (1 + H) * D`. -/
theorem exists_gauge_eq_of_isRigid [DecidableEq ι] (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hg0' : ∀ a, g a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P 0)
    {D D' : Matrix ι ι (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (grading θ P) g deg s 1) (hD' : D' ∈ gradedEnd (grading θ P) g deg s 1)
    (hDt : ∀ b a, D b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b))
    (hDt' : ∀ b a, D' b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b))
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D'.map (KLRWAlg.baseChange constantCoeff θ) =
      D.map (KLRWAlg.baseChange constantCoeff θ))
    (hrig : IsRigid (grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) :
    ∃ H ∈ gradedEnd (grading θ P) g deg s 0,
      (∀ b a, H b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b)) ∧
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧ IsUnit (1 + H) ∧
      D' * (1 + H) = (1 + H) * D := by
  replace hD := mem_gradedEnd_inf hD hDt
  replace hD' := mem_gradedEnd_inf hD' hDt'
  obtain ⟨N, hN⟩ := exists_forall_gradedEnd_eq_zero hv hθ g deg s s' 1
  obtain ⟨H, hH, hH1, hHN⟩ :=
    exists_mem_inf_gauge_of_isRigid hθ hgi hg0 hg0' hD hD' hDD hDD' h0 hrig N
  refine ⟨H, hH.1, fun b a => (hH.2 b a).2.2.2, hH1,
    (isNilpotent_of_mem_gradedEnd hv hθ hH hH1).isUnit_one_add, sub_eq_zero.1 (hN _ ?_ hHN)⟩
  rw [mul_add, add_mul, mul_one, one_mul, add_sub_add_comm]
  exact add_mem (sub_mem hD' hD)
    (sub_mem (mul_mem_gradedEnd_inf hD' hH rfl) (mul_mem_gradedEnd_inf hH hD rfl))

/-- Under the hypotheses of `exists_gauge_eq_of_isRigid`, the two differentials are conjugate in the
ring of matrices over the KLRW algebra. -/
theorem isConj_of_isRigid [DecidableEq ι] (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hg0' : ∀ a, g a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P 0)
    {D D' : Matrix ι ι (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (grading θ P) g deg s 1) (hD' : D' ∈ gradedEnd (grading θ P) g deg s 1)
    (hDt : ∀ b a, D b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b))
    (hDt' : ∀ b a, D' b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b))
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D'.map (KLRWAlg.baseChange constantCoeff θ) =
      D.map (KLRWAlg.baseChange constantCoeff θ))
    (hrig : IsRigid (grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) :
    IsConj D D' := by
  obtain ⟨H, -, -, -, hu, h⟩ :=
    exists_gauge_eq_of_isRigid hv hθ hgi hg0 hg0' hD hD' hDt hDt' hDD hDD' h0 hrig
  exact ⟨hu.unit, h.symm⟩

end KLRW
