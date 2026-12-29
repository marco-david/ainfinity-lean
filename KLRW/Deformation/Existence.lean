/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.Exact
public import KLRW.Deformation.Unobstructed
public import KLRW.ForMathlib.FilteredObstruction

/-! # Existence of the corrected differential over a polynomial ring

Let `k` be a commutative ring, let `A` be the KLRW algebra with coefficients in a polynomial ring
`R = k[x_i]` and any parameters `θ` in `R`, and let `A₀` be the KLRW algebra over `k` with the
parameters at the origin. `KLRW/Deformation/Polynomial.lean` and `KLRW/Deformation/Exact.lean` show
that a differential over `A` with a given value at the origin is unique up to gauge equivalence if
the summands are rigid there. This file shows that such a differential exists if the summands are
unobstructed at the origin (`KLRW.IsUnobstructed`), that is, if the second cohomology group of the
graded endomorphisms vanishes.

* To every order: a graded differential `D₀` over `A₀` on the summands `⊕ₐ g_a A₀` lifts, for every
  `N`, to a graded endomorphism `D` over `A` with `D * D ≡ 0` modulo `I ^ N`, where `I` is the
  ideal of the variables (`KLRW.exists_mul_self_mem_of_isUnobstructed`).
* Exactly: let the variables have positive degrees and the parameters be homogeneous for the total
  degree (`KLRW/Grading/TotalGrading.lean`). If `D₁` is a graded endomorphism over `A` that is
  homogeneous for the total degree and squares to zero at the origin, there is a graded and
  homogeneous `D` with the same value at the origin and `D * D = 0`
  (`KLRW.exists_mul_self_eq_zero_of_isUnobstructed`).

## Proof

The induction on the order is `TwoSidedIdeal.exists_sub_mem_mul_self_mem_smul_top`, applied to the
ring `E` of matrices over `A`. The algebra `A` is a deformation of `A₀`, too, but this needs no
separate treatment: all computations are in `E`, and its only relation to `A₀` that the proof uses
is that `I ^ n • E / I ^ (n + 1) • E` is a sum of copies of the matrices over `A₀`, one for each
monomial of degree `n`. This holds because `A` is free over `R`, with a basis that base change
carries to a basis. The idempotents `g_a` are given over `A`, so the summands need not be deformed.
The first obstruction comes from the square of a lift of `D₀`, which contains the products in `A`
that differ from those in `A₀`.

In the homogeneous case the corrections are replaced by their components of the right total degree,
as in `KLRW/Deformation/Exact.lean`. The square of `D` is then homogeneous for both gradings, so it
is zero if it lies in a large power of `I`.
-/

public section

namespace KLRW

open MvPolynomial KLRWAlg

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {P : KLRWStructure Γ numRed} {ι : Type*} [Fintype ι] {k σ : Type*} [CommRing k]
  {θ : KLRWParams (MvPolynomial σ k) Γ} {g : ι → KLRWAlg θ P} {deg : ι → ℕ} {s : ι → ℤ}
  {D : Matrix ι ι (KLRWAlg θ P)}

/-- All matrices over the KLRW algebra, as a module over the polynomial ring. -/
local notation "𝓜" => (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P)))

/-! ## Existence to every order -/

/-- The case `n = 0` of the inductive step: if the summands are unobstructed at the origin, a graded
endomorphism `z` of homological degree `-2` that commutes with `D` modulo `I` is of the form
`D * h + h * D` modulo `I`. -/
lemma IsUnobstructed.exists_sub_mem_smul_top (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hun : IsUnobstructed (grading (θ.map constantCoeff) P)
      (fun a => baseChange constantCoeff θ (g a)) deg s
      (D.map (baseChange constantCoeff θ))) {z : Matrix ι ι (KLRWAlg θ P)}
    (hz : z ∈ gradedEnd (grading θ P) g deg s 2)
    (hDz : D * z - z * D ∈ idealOfVars σ k • 𝓜) :
    ∃ h ∈ gradedEnd (grading θ P) g deg s 1, z - (D * h + h * D) ∈ idealOfVars σ k • 𝓜 := by
  rw [← map_baseChange_constantCoeff_eq_zero_iff, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
    Matrix.map_mul] at hDz
  obtain ⟨h₀, hh₀, hzh⟩ := hun _ (map_baseChange_mem_gradedEnd hz) hDz
  obtain ⟨h, hh, rfl⟩ := exists_mem_gradedEnd_map_baseChange_eq
    (fun c => ⟨C c, constantCoeff_C σ c⟩) hgi hg0 hh₀
  refine ⟨h, hh, map_baseChange_constantCoeff_eq_zero_iff.1 ?_⟩
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
    hzh, sub_self]

/-- **The inductive step.** If the summands are unobstructed at the origin, a graded endomorphism
`y` of homological degree `-2` in `I ^ n • Matrix` that commutes with `D` modulo `I ^ (n + 1)` is of
the form `D * c + c * D` modulo `I ^ (n + 1)`. -/
lemma IsUnobstructed.exists_sub_mem_pow_smul_top (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hun : IsUnobstructed (grading (θ.map constantCoeff) P)
      (fun a => baseChange constantCoeff θ (g a)) deg s
      (D.map (baseChange constantCoeff θ))) {n : ℕ} {y : Matrix ι ι (KLRWAlg θ P)}
    (hy : y ∈ gradedEnd (grading θ P) g deg s 2) (hyn : y ∈ idealOfVars σ k ^ n • 𝓜)
    (hDy : D * y - y * D ∈ idealOfVars σ k ^ (n + 1) • 𝓜) :
    ∃ c ∈ gradedEnd (grading θ P) g deg s 1, c ∈ idealOfVars σ k ^ n • 𝓜 ∧
      y - (D * c + c * D) ∈ idealOfVars σ k ^ (n + 1) • 𝓜 := by
  obtain ⟨t, z, hz, rfl⟩ := exists_eq_sum_monomial_smul_gradedEnd hgi hg0 hy hyn
  have hmon (m : {m : σ →₀ ℕ // m.degree = n}) : monomial m.1 (1 : k) ∈ idealOfVars σ k ^ n :=
    pow_idealOfVars_eq_span (σ := σ) (R := k) n ▸ Ideal.subset_span ⟨m.1, m.2, rfl⟩
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub] at hDy
  have hDz (m) (hm : m ∈ t) :=
    ((algBasis θ).matrix ι ι).mem_smul_top_of_sum_monomial_smul_mem hDy hm
  choose! h hh hzh using fun m hm => hun.exists_sub_mem_smul_top hgi hg0 (hz m) (hDz m hm)
  refine ⟨∑ m ∈ t, monomial m.1 (1 : k) • h m, ?_, ?_, ?_⟩
  · exact sum_mem fun m hm => smul_mem_gradedEnd _ (hh m hm)
  · exact sum_mem fun m _ => Submodule.smul_mem_smul (hmon m) trivial
  · have hs := sum_mem fun m hm => Submodule.smul_mem_smul (hmon m) (hzh m hm)
    rw [← Submodule.mul_smul, ← pow_succ] at hs
    convert hs using 1
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Existence of the corrected differential, to every order in the parameters.** Let `D₀` be a
graded differential on the graded projective right module `⊕ₐ g_a A₀` over the KLRW algebra `A₀` at
the origin of a polynomial ring `R = k[x_i]` of parameters. If the summands are unobstructed for
`D₀`, then for every `N` there is a graded endomorphism `D` of homological degree `-1` of `⊕ₐ g_a A`
over the KLRW algebra `A` with coefficients in `R`, whose value at the origin is `D₀` and whose
square has all entries in `I ^ N • A`, where `I` is the ideal of the variables. -/
theorem exists_mul_self_mem_of_isUnobstructed
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ grading θ P 0)
    {D₀ : Matrix ι ι (KLRWAlg (θ.map constantCoeff) P)}
    (hD₀ : D₀ ∈ gradedEnd (grading (θ.map constantCoeff) P)
      (fun a => baseChange constantCoeff θ (g a)) deg s 1)
    (hDD : D₀ * D₀ = 0)
    (hun : IsUnobstructed (grading (θ.map constantCoeff) P)
      (fun a => baseChange constantCoeff θ (g a)) deg s D₀) (N : ℕ) :
    ∃ D ∈ gradedEnd (grading θ P) g deg s 1, D.map (baseChange constantCoeff θ) = D₀ ∧
      ∀ b a, (D * D) b a ∈
        idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  classical
  obtain ⟨D₁, hD₁, rfl⟩ := exists_mem_gradedEnd_map_baseChange_eq
    (fun c => ⟨C c, constantCoeff_C σ c⟩) hgi hg0 hD₀
  rw [← Matrix.map_mul, map_baseChange_constantCoeff_eq_zero_iff] at hDD
  obtain ⟨D, hD, h1, hN⟩ := TwoSidedIdeal.exists_sub_mem_mul_self_mem_smul_top
    (E₁ := gradedEnd (grading θ P) g deg s 1) (E₂ := gradedEnd (grading θ P) g deg s 2)
    (fun _ _ => mul_mem_gradedEnd) hD₁ hDD
    (fun _ _ hy hyn hDy => hun.exists_sub_mem_pow_smul_top hgi hg0 hy hyn hDy) N
  rw [← map_baseChange_constantCoeff_eq_zero_iff, Matrix.map_sub _ (map_sub _), sub_eq_zero] at h1
  exact ⟨D, hD, h1, Submodule.mem_smul_top_matrix_iff.1 hN⟩

/-! ## Existence for homogeneous parameters -/

variable {v : σ → ℤ} {w : GeneratorWeights V} {s' : ι → ℤ}

attribute [local instance] weightedGradedAlgebra

-- The total grading, for the degrees `v` of the variables and the weights `w` of the generators.
local notation "𝒯" => totalGrading (weightedHomogeneousSubmodule k v) w θ P

/-- **The inductive step, for homogeneous endomorphisms.** If the summands are unobstructed at the
origin, the correction of `IsUnobstructed.exists_sub_mem_pow_smul_top` can be chosen homogeneous for
the total degree. -/
lemma IsUnobstructed.exists_mem_inf_sub_mem_pow_smul_top
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ grading θ P 0) (hg0' : ∀ a, g a ∈ 𝒯 0) (hD : D ∈ gradedEnd 𝒯 g deg s' 1)
    (hun : IsUnobstructed (grading (θ.map constantCoeff) P)
      (fun a => baseChange constantCoeff θ (g a)) deg s
      (D.map (baseChange constantCoeff θ))) {n : ℕ} {y : Matrix ι ι (KLRWAlg θ P)}
    (hy : y ∈ gradedEnd (grading θ P) g deg s 2 ⊓ gradedEnd 𝒯 g deg s' 2)
    (hyn : y ∈ idealOfVars σ k ^ n • 𝓜)
    (hDy : D * y - y * D ∈ idealOfVars σ k ^ (n + 1) • 𝓜) :
    ∃ c ∈ gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd 𝒯 g deg s' 1,
      c ∈ idealOfVars σ k ^ n • 𝓜 ∧
      y - (D * c + c * D) ∈ idealOfVars σ k ^ (n + 1) • 𝓜 := by
  let := totalGradedRing P hθ
  obtain ⟨c, hc, hcn, hcD⟩ := hun.exists_sub_mem_pow_smul_top hgi hg0 hy.1 hyn hDy
  rw [Submodule.mem_smul_top_matrix_iff] at hcn hcD
  refine ⟨matrixProj 𝒯 s' c,
    matrixProj_mem hg0' (fun _ m _ hy => proj_totalGrading_mem_grading hy m) hc,
    Submodule.mem_smul_top_matrix_iff.2 fun b a => proj_totalGrading_mem_smul_top (hcn b a) _, ?_⟩
  rw [← matrixProj_mul_of_left_mem hD, ← matrixProj_mul_of_right_mem hD,
    ← matrixProj_eq_self hy.2, ← map_add, ← map_sub]
  exact Submodule.mem_smul_top_matrix_iff.2 fun b a => proj_totalGrading_mem_smul_top (hcD b a) _

/-- **Existence of the corrected differential, exactly.** Suppose that the variables have positive
degrees `v i`, and that the parameters `θ` are homogeneous for weights `w` of the generators. Let
`D₁` be a graded endomorphism of homological degree `-1` of the right module `⊕ₐ g_a A` that is
homogeneous for the total degree, with some shifts `s'` of the summands, and that squares to zero at
the origin. If the summands are unobstructed for the value of `D₁` at the origin, then there is a
graded differential `D`, homogeneous for the total degree with the same shifts, that has the same
value at the origin as `D₁`. -/
theorem exists_mul_self_eq_zero_of_isUnobstructed (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hg0' : ∀ a, g a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P 0)
    {D₁ : Matrix ι ι (KLRWAlg θ P)} (hD₁ : D₁ ∈ gradedEnd (grading θ P) g deg s 1)
    (hD₁t : ∀ b a, D₁ b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b))
    (hDD : D₁.map (baseChange constantCoeff θ) * D₁.map (baseChange constantCoeff θ) = 0)
    (hun : IsUnobstructed (grading (θ.map constantCoeff) P)
      (fun a => baseChange constantCoeff θ (g a)) deg s (D₁.map (baseChange constantCoeff θ))) :
    ∃ D ∈ gradedEnd (grading θ P) g deg s 1,
      (∀ b a, D b a ∈ totalGrading (weightedHomogeneousSubmodule k v) w θ P (s' a - s' b)) ∧
      D.map (baseChange constantCoeff θ) = D₁.map (baseChange constantCoeff θ) ∧ D * D = 0 := by
  classical
  replace hD₁ := mem_gradedEnd_inf hD₁ hD₁t
  rw [← Matrix.map_mul, map_baseChange_constantCoeff_eq_zero_iff] at hDD
  obtain ⟨N, hN⟩ := exists_forall_gradedEnd_eq_zero hv hθ g deg s s' 2
  obtain ⟨D, hD, h1, hDN⟩ := TwoSidedIdeal.exists_sub_mem_mul_self_mem_smul_top
    (E₁ := gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd 𝒯 g deg s' 1)
    (E₂ := gradedEnd (grading θ P) g deg s 2 ⊓ gradedEnd 𝒯 g deg s' 2)
    (fun _ _ hx hy => mul_mem_gradedEnd_inf hx hy rfl) hD₁ hDD
    (fun _ _ hy hyn hDy =>
      hun.exists_mem_inf_sub_mem_pow_smul_top hθ hgi hg0 hg0' hD₁.2 hy hyn hDy) N
  rw [← map_baseChange_constantCoeff_eq_zero_iff, Matrix.map_sub _ (map_sub _), sub_eq_zero] at h1
  exact ⟨D, hD.1, fun b a => (hD.2 b a).2.2.2, h1, hN _ (mul_mem_gradedEnd_inf hD hD rfl) hDN⟩

end KLRW
