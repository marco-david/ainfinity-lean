/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.Polynomial
public import KLRW.Grading.TotalGradingBasis

/-! # Uniqueness of the corrected differential, exactly

`KLRW/Deformation/Polynomial.lean` shows that two graded differentials `D`, `D'` over a polynomial
ring `k[x_i]` of parameters that agree at the origin are gauge equivalent modulo every power of the
ideal of the variables, if the summands are rigid at the origin. The gauge transformation depends
on the power. This file shows that `D' * (1 + H) = (1 + H) * D` holds *exactly* for one `H`, if the
parameters and the differentials are also homogeneous for a second grading in which the variables
have positive degrees (`KLRW/Grading/TotalGrading.lean`), for some shifts `s'` of the summands.
Then `1 + H` is invertible, so `D'` and `D` are conjugate.

For the universal parameters there are such gradings (`KLRW.univParams_isHomogeneous`): for the
weights `GeneratorWeights.unit` all variables have degree `1`.

## Proof

Take the induction on the order of `KLRW/Deformation/Polynomial.lean`. If the error `x` of a step
is homogeneous for the total degree, the correction `c` with `x + D * c - c * D ∈ I ^ (n + 1)` can
be replaced by its homogeneous component of the right degree: as `D` is homogeneous, taking
components commutes with the products with `D`, and it preserves `I ^ (n + 1)`. So for every `N`
there is a homogeneous `H` whose error lies in `I ^ N`. The error is homogeneous for both gradings,
hence zero if `N` is large (`KLRW.exists_forall_eq_zero_of_mem_pow`). In the same way the power
`H ^ N ∈ I ^ N` is zero for a large `N`, so `1 + H` is invertible.

## Main definitions

* `KLRW.matrixProj 𝒜 s`: the component of a matrix whose entry at `(b, a)` has degree `s a - s b`.

## Main statements

* `KLRW.exists_gauge_eq_of_isRigid`: uniqueness of the differential up to gauge equivalence.
* `KLRW.isNilpotent_of_mem_gradedEnd`: a homogeneous `H` that vanishes at the origin is nilpotent.
-/

@[expose] public section

namespace KLRW

/-! ## Homogeneous components of matrices -/

section MatrixProj

variable {ι A τ : Type*} [Ring A] [SetLike τ A] [AddSubgroupClass τ A] (𝒜 : ℤ → τ) [GradedRing 𝒜]
  (s : ι → ℤ)

/-- The homogeneous component of a matrix, as an endomorphism of a sum of modules with the
grading shifts `s a`: the entry at `(b, a)` is replaced by its component of degree
`s a - s b`. -/
def matrixProj : Matrix ι ι A →+ Matrix ι ι A where
  toFun x := .of fun b a => GradedRing.proj 𝒜 (s a - s b) (x b a)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable {𝒜 s} {g : ι → A} {deg : ι → ℕ} {l : ℕ}

@[simp] lemma matrixProj_apply (x : Matrix ι ι A) (b a : ι) :
    matrixProj 𝒜 s x b a = GradedRing.proj 𝒜 (s a - s b) (x b a) := rfl

lemma matrixProj_eq_self {x : Matrix ι ι A} (hx : x ∈ gradedEnd 𝒜 g deg s l) :
    matrixProj 𝒜 s x = x := by
  ext b a
  rw [matrixProj_apply, GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ (hx b a).2.2.2]

/-- Taking components commutes with multiplication by a homogeneous matrix on the left. -/
lemma matrixProj_mul_of_left_mem [Fintype ι] {x : Matrix ι ι A}
    (hx : x ∈ gradedEnd 𝒜 g deg s l) (y : Matrix ι ι A) :
    matrixProj 𝒜 s (x * y) = x * matrixProj 𝒜 s y := by
  ext c a
  rw [matrixProj_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [GradedRing.proj_apply, ← sub_add_sub_cancel' (s b) (s c) (s a),
    DirectSum.coe_decompose_mul_add_of_left_mem _ (hx c b).2.2.2]
  rfl

/-- Taking components commutes with multiplication by a homogeneous matrix on the right. -/
lemma matrixProj_mul_of_right_mem [Fintype ι] {y : Matrix ι ι A}
    (hy : y ∈ gradedEnd 𝒜 g deg s l) (x : Matrix ι ι A) :
    matrixProj 𝒜 s (x * y) = matrixProj 𝒜 s x * y := by
  ext c a
  rw [matrixProj_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [GradedRing.proj_apply, ← sub_add_sub_cancel' (s b) (s c) (s a),
    DirectSum.coe_decompose_mul_add_of_right_mem _ (hy b a).2.2.2]
  rfl

/-- The component of a graded endomorphism for a grading `ℬ` is a graded endomorphism for a second
grading `𝒜` whose components preserve the degrees of `ℬ`, and for `ℬ`. -/
lemma matrixProj_mem {τ' : Type*} [SetLike τ' A] [AddSubgroupClass τ' A] {ℬ : ℤ → τ'} {s₀ : ι → ℤ}
    (hg : ∀ a, g a ∈ 𝒜 0) (hℬ : ∀ (n m : ℤ) (y : A), y ∈ ℬ n → GradedRing.proj 𝒜 m y ∈ ℬ n)
    {x : Matrix ι ι A} (hx : x ∈ gradedEnd ℬ g deg s₀ l) :
    matrixProj 𝒜 s x ∈ gradedEnd ℬ g deg s₀ l ⊓ gradedEnd 𝒜 g deg s l := by
  have h (b a) : (deg a ≠ deg b + l → matrixProj 𝒜 s x b a = 0) ∧
      g b * matrixProj 𝒜 s x b a = matrixProj 𝒜 s x b a ∧
      matrixProj 𝒜 s x b a * g a = matrixProj 𝒜 s x b a := by
    obtain ⟨h0, hb, ha, -⟩ := hx b a
    refine ⟨fun h => ?_, ?_, ?_⟩
    · rw [matrixProj_apply, h0 h, map_zero]
    · rw [matrixProj_apply, GradedRing.proj_apply,
        ← DirectSum.coe_decompose_mul_of_left_mem_zero _ (hg b), hb]
    · rw [matrixProj_apply, GradedRing.proj_apply,
        ← DirectSum.coe_decompose_mul_of_right_mem_zero _ (hg a), ha]
  exact ⟨fun b a => ⟨(h b a).1, (h b a).2.1, (h b a).2.2, hℬ _ _ _ (hx b a).2.2.2⟩,
    fun b a => ⟨(h b a).1, (h b a).2.1, (h b a).2.2, SetLike.coe_mem _⟩⟩

/-- Products of graded endomorphisms for two gradings are graded endomorphisms for both. The sum of
the homological degrees is given by an equation, which is faster to elaborate. -/
lemma mul_mem_gradedEnd_inf [Fintype ι] {τ' : Type*} [SetLike τ' A] [AddSubgroupClass τ' A]
    {ℬ : ℤ → τ'} [SetLike.GradedMul ℬ] {s₀ : ι → ℤ} {m n : ℕ} {x y : Matrix ι ι A}
    (hx : x ∈ gradedEnd ℬ g deg s₀ l ⊓ gradedEnd 𝒜 g deg s l)
    (hy : y ∈ gradedEnd ℬ g deg s₀ m ⊓ gradedEnd 𝒜 g deg s m)
    (h : l + m = n) : x * y ∈ gradedEnd ℬ g deg s₀ n ⊓ gradedEnd 𝒜 g deg s n :=
  h ▸ ⟨mul_mem_gradedEnd hx.1 hy.1, mul_mem_gradedEnd hx.2 hy.2⟩

omit [GradedRing 𝒜] in
/-- A graded endomorphism for a grading `ℬ` whose entries are homogeneous for `𝒜` is a graded
endomorphism for both. -/
lemma mem_gradedEnd_inf {τ' : Type*} [SetLike τ' A] [AddSubgroupClass τ' A] {ℬ : ℤ → τ'}
    {s₀ : ι → ℤ} {x : Matrix ι ι A} (hx : x ∈ gradedEnd ℬ g deg s₀ l)
    (h : ∀ b a, x b a ∈ 𝒜 (s a - s b)) : x ∈ gradedEnd ℬ g deg s₀ l ⊓ gradedEnd 𝒜 g deg s l :=
  ⟨hx, fun b a => ⟨(hx b a).1, (hx b a).2.1, (hx b a).2.2.1, h b a⟩⟩

end MatrixProj

/-! ## The main theorem -/

open MvPolynomial KLRWAlg

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {P : KLRWStructure Γ numRed} {ι : Type*} [Fintype ι] {k σ : Type*} [CommRing k]
  {θ : KLRWParams (MvPolynomial σ k) Γ} {v : σ → ℤ} {w : GeneratorWeights V}
  {g : ι → KLRWAlg θ P} {deg : ι → ℕ} {s s' : ι → ℤ}

/-- The filtration of an algebra by the powers of an ideal of scalars is multiplicative. -/
lemma mul_mem_smulTop_pow {R E : Type*} [CommRing R] [Ring E] [Algebra R E] (J : Ideal R)
    ⦃i j : ℕ⦄ ⦃x y : E⦄ (hx : x ∈ TwoSidedIdeal.smulTop E (J ^ i))
    (hy : y ∈ TwoSidedIdeal.smulTop E (J ^ j)) :
    x * y ∈ TwoSidedIdeal.smulTop E (J ^ (i + j)) := by
  rw [pow_add]
  exact TwoSidedIdeal.mul_mem_smulTop hx hy

section Bounded

variable [GradedRing (totalGrading v w θ P)]

omit [DecidableRel Γ.Adj] [GradedRing (totalGrading v w θ P)] in
/-- A matrix lies in `J • Matrix` if and only if its entries lie in `J • A`. -/
lemma mem_smul_top_matrix_iff {J : Ideal (MvPolynomial σ k)} {x : Matrix ι ι (KLRWAlg θ P)} :
    x ∈ J • (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) ↔
      ∀ b a, x b a ∈ J • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  classical
  refine ⟨fun h b a =>
    Submodule.smul_top_le_comap_smul_top _ (Matrix.entryLinearMap _ _ b a) h, fun h => ?_⟩
  rw [Matrix.matrix_eq_sum_single x]
  exact sum_mem fun b _ => sum_mem fun a _ =>
    Submodule.smul_top_le_comap_smul_top J (Matrix.singleLinearMap _ b a) (h b a)

/-- A graded endomorphism for the `q`-grading and for the total degree is zero if it lies in a
large power of the ideal of the variables. -/
lemma exists_forall_gradedEnd_eq_zero (hv : ∀ i, 0 < v i) (g : ι → KLRWAlg θ P) (deg : ι → ℕ)
    (s s' : ι → ℤ) (l : ℕ) :
    ∃ N : ℕ, ∀ x ∈ gradedEnd (grading θ P) g deg s l ⊓ gradedEnd (totalGrading v w θ P) g deg s' l,
      x ∈ idealOfVars σ k ^ N •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) → x = 0 := by
  choose N hN using fun b a : ι =>
    exists_forall_eq_zero_of_mem_pow (θ := θ) (P := P) (w := w) hv (s a - s b) (s' a - s' b)
  refine ⟨Finset.univ.sup fun q : ι × ι => N q.1 q.2, fun x hx hxN => Matrix.ext fun b a => ?_⟩
  refine hN b a _ (hx.1 b a).2.2.2 (hx.2 b a).2.2.2
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right ?_) (mem_smul_top_matrix_iff.1 hxN b a))
  exact Finset.le_sup (f := fun q : ι × ι => N q.1 q.2) (Finset.mem_univ (b, a))

/-- **The inductive step, for homogeneous endomorphisms.** If the summands are rigid at the origin,
the correction of `IsRigid.exists_add_sub_mem_smul_top` can be chosen homogeneous for the total
degree. -/
lemma IsRigid.exists_mem_inf_add_sub_mem_smul_top (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ grading θ P 0) (hg0' : ∀ a, g a ∈ totalGrading v w θ P 0)
    {D : Matrix ι ι (KLRWAlg θ P)} (hD : D ∈ gradedEnd (totalGrading v w θ P) g deg s' 1)
    (hrig : IsRigid (grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) {n : ℕ} {x : Matrix ι ι (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 1)
    (hxn : x ∈ idealOfVars σ k ^ n •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))))
    (hDx : D * x + x * D ∈ idealOfVars σ k ^ (n + 1) •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P)))) :
    ∃ c ∈ gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 0,
      c ∈ idealOfVars σ k ^ n •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) ∧
      x + D * c - c * D ∈ idealOfVars σ k ^ (n + 1) •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) := by
  obtain ⟨c, hc, hcn, hcD⟩ := hrig.exists_add_sub_mem_smul_top hgi hg0 hx.1 hxn hDx
  rw [mem_smul_top_matrix_iff] at hcn hcD
  refine ⟨matrixProj (totalGrading v w θ P) s' c,
    matrixProj_mem hg0' (fun _ m _ hy => proj_totalGrading_mem_grading hy m) hc,
    mem_smul_top_matrix_iff.2 fun b a => proj_totalGrading_mem_smul_top (hcn b a) _, ?_⟩
  rw [← matrixProj_mul_of_left_mem hD, ← matrixProj_mul_of_right_mem hD,
    ← matrixProj_eq_self hx.2, ← map_add, ← map_sub]
  exact mem_smul_top_matrix_iff.2 fun b a => proj_totalGrading_mem_smul_top (hcD b a) _

/-- For every `N` there is a gauge transformation `1 + H` from `D` to `D'` modulo `I ^ N`, as in
`exists_gauge_of_isRigid`, with `H` homogeneous for the total degree. -/
lemma exists_mem_inf_gauge_of_isRigid [DecidableEq ι]
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hg0' : ∀ a, g a ∈ totalGrading v w θ P 0) {D D' : Matrix ι ι (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 1)
    (hD' : D' ∈ gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 1)
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D'.map (KLRWAlg.baseChange constantCoeff θ) =
      D.map (KLRWAlg.baseChange constantCoeff θ))
    (hrig : IsRigid (grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) (N : ℕ) :
    ∃ H ∈ gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 0,
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧
      D' * (1 + H) - (1 + H) * D ∈ idealOfVars σ k ^ N •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) := by
  have h1 : (D' - D).map (KLRWAlg.baseChange constantCoeff θ) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), h0, sub_self]
  rw [map_baseChange_constantCoeff_eq_zero_iff, ← pow_one (idealOfVars σ k)] at h1
  obtain ⟨H, hH, hH1, hHN⟩ := TwoSidedIdeal.exists_mul_one_add_sub_mem
    (E₀ := gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 0)
    (E₁ := gradedEnd (grading θ P) g deg s 1 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 1)
    (F := fun n => .smulTop (Matrix ι ι (KLRWAlg θ P)) (idealOfVars σ k ^ n))
    (fun _ _ hx hy => mul_mem_gradedEnd_inf hx hy rfl)
    (fun _ _ hx hy => mul_mem_gradedEnd_inf hx hy rfl)
    (fun _ _ hx hy => mul_mem_gradedEnd_inf hx hy rfl) (mul_mem_smulTop_pow _)
    (fun _ _ h => TwoSidedIdeal.smulTop_mono (Ideal.pow_le_pow_right h)) hD hD' hDD hDD'
    (TwoSidedIdeal.mem_smulTop.2 h1) N fun n _ _ x hx hxn hDx => by
      simp only [TwoSidedIdeal.mem_smulTop] at hxn hDx ⊢
      exact hrig.exists_mem_inf_add_sub_mem_smul_top hgi hg0 hg0' hD.2 hx hxn hDx
  rw [TwoSidedIdeal.mem_smulTop] at hH1 hHN
  rw [pow_one, ← map_baseChange_constantCoeff_eq_zero_iff] at hH1
  exact ⟨H, hH, hH1, hHN⟩

end Bounded

/-- A graded endomorphism `H` for the two gradings that vanishes at the origin is nilpotent, if the
variables have positive degrees: its powers have bounded order. -/
lemma isNilpotent_of_mem_gradedEnd [DecidableEq ι] (hv : ∀ i, 0 < v i) (hθ : θ.IsHomogeneous v w)
    {H : Matrix ι ι (KLRWAlg θ P)}
    (hH : H ∈ gradedEnd (grading θ P) g deg s 0 ⊓ gradedEnd (totalGrading v w θ P) g deg s' 0)
    (h0 : H.map (KLRWAlg.baseChange constantCoeff θ) = 0) : IsNilpotent H := by
  let := totalGradedRing P hθ
  obtain ⟨N, hN⟩ := exists_forall_gradedEnd_eq_zero (w := w) hv g deg s s' 0
  have hpow (n : ℕ) :
      H ^ (n + 1) ∈ gradedEnd (grading θ P) g deg s 0 ⊓
        gradedEnd (totalGrading v w θ P) g deg s' 0 := by
    induction n with
    | zero => rwa [zero_add, pow_one]
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem_gradedEnd_inf ih hH rfl
  refine ⟨N + 1, hN _ (hpow N) (Submodule.smul_mono_left (Ideal.pow_le_pow_right N.le_succ) ?_)⟩
  rw [map_baseChange_constantCoeff_eq_zero_iff, ← pow_one (idealOfVars σ k)] at h0
  exact TwoSidedIdeal.mem_smulTop.1 (TwoSidedIdeal.pow_mem_of_mem_one
    (F := fun n => .smulTop (Matrix ι ι (KLRWAlg θ P)) (idealOfVars σ k ^ n))
    (mul_mem_smulTop_pow _)
    (TwoSidedIdeal.mem_smulTop.2 h0) N.succ_pos)

/-- **Uniqueness of the corrected differential, exactly.** Let `D` and `D'` be graded differentials
on the same graded projective module `⊕ₐ A g_a` over the KLRW algebra `A` with coefficients in a
polynomial ring `R = k[x_i]`. Suppose that the variables have positive degrees `v i`, that the
parameters `θ` are homogeneous for weights `w` of the generators, and that `D` and `D'` are also
homogeneous for the total degree, with some shifts `s'` of the summands. If `D` and `D'` agree at
the origin `x = 0`, and the summands are rigid for their common value there, then there is a graded
endomorphism `H` of homological degree `0`, homogeneous of total degree `0`, that vanishes at the
origin, such that `1 + H` is invertible and `D' * (1 + H) = (1 + H) * D`. -/
theorem exists_gauge_eq_of_isRigid [DecidableEq ι] (hv : ∀ i, 0 < v i) (hθ : θ.IsHomogeneous v w)
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ grading θ P 0)
    (hg0' : ∀ a, g a ∈ totalGrading v w θ P 0) {D D' : Matrix ι ι (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (grading θ P) g deg s 1) (hD' : D' ∈ gradedEnd (grading θ P) g deg s 1)
    (hDt : ∀ b a, D b a ∈ totalGrading v w θ P (s' a - s' b))
    (hDt' : ∀ b a, D' b a ∈ totalGrading v w θ P (s' a - s' b))
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D'.map (KLRWAlg.baseChange constantCoeff θ) =
      D.map (KLRWAlg.baseChange constantCoeff θ))
    (hrig : IsRigid (grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) :
    ∃ H ∈ gradedEnd (grading θ P) g deg s 0,
      (∀ b a, H b a ∈ totalGrading v w θ P (s' a - s' b)) ∧
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧ IsUnit (1 + H) ∧
      D' * (1 + H) = (1 + H) * D := by
  let := totalGradedRing P hθ
  replace hD := mem_gradedEnd_inf hD hDt
  replace hD' := mem_gradedEnd_inf hD' hDt'
  obtain ⟨N, hN⟩ := exists_forall_gradedEnd_eq_zero (w := w) hv g deg s s' 1
  obtain ⟨H, hH, hH1, hHN⟩ := exists_mem_inf_gauge_of_isRigid hgi hg0 hg0' hD hD' hDD hDD' h0 hrig N
  refine ⟨H, hH.1, fun b a => (hH.2 b a).2.2.2, hH1,
    (isNilpotent_of_mem_gradedEnd hv hθ hH hH1).isUnit_one_add, sub_eq_zero.1 (hN _ ?_ hHN)⟩
  rw [mul_add, add_mul, mul_one, one_mul, add_sub_add_comm]
  exact add_mem (sub_mem hD' hD)
    (sub_mem (mul_mem_gradedEnd_inf hD' hH rfl) (mul_mem_gradedEnd_inf hH hD rfl))

end KLRW
