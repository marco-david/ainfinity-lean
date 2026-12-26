/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.GradedEnd
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Homogeneous components of matrices, and graded endomorphisms for two gradings

Let `A` be a graded ring with idempotents `g a` of degree `0`, and consider the matrices over `A` as
endomorphisms of the graded projective right module `⊕ₐ g_a A` with grading shifts `s a`, as in
`KLRW/Deformation/GradedEnd.lean`. This file defines the component of degree `0` of such an
endomorphism, whose entry at `(b, a)` is the component of degree `s a - s b` of the entry. Taking
components commutes with the products with homogeneous endomorphisms. If `A` has a second grading
that is compatible with the first one, the component of a graded endomorphism for one grading is a
graded endomorphism for both.

## Main definitions

* `KLRW.matrixProj 𝒜 s`: the component of a matrix whose entry at `(b, a)` has degree `s a - s b`.

## Main statements

* `KLRW.matrixProj_mul_of_left_mem`, `KLRW.matrixProj_mul_of_right_mem`: components of products
  with a homogeneous matrix.
* `KLRW.matrixProj_mem`: components are graded endomorphisms for both gradings.
* `KLRW.exists_mem_gradedEnd_one_add_mul_eq_one`: for a nilpotent graded endomorphism `H`, the
  inverse of `1 + H` is graded.
-/

@[expose] public section

namespace KLRW

/-! ## Homogeneous components of matrices -/

variable {ι A τ τ' : Type*} [Ring A] [SetLike τ A] [AddSubgroupClass τ A] [SetLike τ' A]
  [AddSubgroupClass τ' A] {𝒜 : ℤ → τ} {ℬ : ℤ → τ'} {g : ι → A} {deg : ι → ℕ} {s s₀ : ι → ℤ} {l : ℕ}

/-! ## Graded endomorphisms for two gradings -/

/-- A graded endomorphism for a grading `ℬ` whose entries are homogeneous for `𝒜` is a graded
endomorphism for both. -/
lemma mem_gradedEnd_inf {x : Matrix ι ι A} (hx : x ∈ gradedEnd ℬ g deg s₀ l)
    (h : ∀ b a, x b a ∈ 𝒜 (s a - s b)) : x ∈ gradedEnd ℬ g deg s₀ l ⊓ gradedEnd 𝒜 g deg s l :=
  ⟨hx, fun b a => ⟨(hx b a).1, (hx b a).2.1, (hx b a).2.2.1, h b a⟩⟩

-- The sum of the homological degrees is given by an equation, which is faster to elaborate.
/-- Products of graded endomorphisms for two gradings are graded endomorphisms for both. -/
lemma mul_mem_gradedEnd_inf [Fintype ι] [SetLike.GradedMul 𝒜] [SetLike.GradedMul ℬ] {m n : ℕ}
    {x y : Matrix ι ι A}
    (hx : x ∈ gradedEnd ℬ g deg s₀ l ⊓ gradedEnd 𝒜 g deg s l)
    (hy : y ∈ gradedEnd ℬ g deg s₀ m ⊓ gradedEnd 𝒜 g deg s m)
    (h : l + m = n) : x * y ∈ gradedEnd ℬ g deg s₀ n ⊓ gradedEnd 𝒜 g deg s n :=
  h ▸ ⟨mul_mem_gradedEnd hx.1 hy.1, mul_mem_gradedEnd hx.2 hy.2⟩

/-! ## Powers and inverses -/

section Powers

variable [Fintype ι] [DecidableEq ι] [SetLike.GradedMul 𝒜] {H : Matrix ι ι A}

/-- The positive powers of a graded endomorphism of homological degree `0` are graded
endomorphisms. -/
lemma pow_succ_mem_gradedEnd (hH : H ∈ gradedEnd 𝒜 g deg s 0) (n : ℕ) :
    H ^ (n + 1) ∈ gradedEnd 𝒜 g deg s 0 := by
  induction n with
  | zero => rwa [zero_add, pow_one]
  | succ n ih => exact pow_succ H (n + 1) ▸ mul_mem_gradedEnd ih hH

/-- If `H` is a nilpotent graded endomorphism of homological degree `0`, the inverse of `1 + H` has
the form `1 + H'`, where `H'` is a graded endomorphism. -/
lemma exists_mem_gradedEnd_one_add_mul_eq_one (hH : H ∈ gradedEnd 𝒜 g deg s 0)
    (hn : IsNilpotent H) :
    ∃ H' ∈ gradedEnd 𝒜 g deg s 0, (1 + H) * (1 + H') = 1 ∧ (1 + H') * (1 + H) = 1 := by
  obtain ⟨N, hN⟩ := hn
  have h0 : (-H) ^ (N + 1) = 0 := by rw [neg_pow, pow_succ H, hN, zero_mul, mul_zero]
  have hs : 1 + ∑ i ∈ Finset.range N, (-H) ^ (i + 1) = ∑ i ∈ Finset.range (N + 1), (-H) ^ i := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  refine ⟨∑ i ∈ Finset.range N, (-H) ^ (i + 1),
    sum_mem fun i _ => pow_succ_mem_gradedEnd (neg_mem hH) i, ?_, ?_⟩
  · rw [hs, ← sub_neg_eq_add 1 H, mul_neg_geom_sum, h0, sub_zero]
  · rw [hs, ← sub_neg_eq_add 1 H, geom_sum_mul_neg, h0, sub_zero]

end Powers

/-! ## Homogeneous components of matrices -/

variable (𝒜 s) [GradedRing 𝒜]

/-- The homogeneous component of a matrix, as an endomorphism of a sum of modules with the
grading shifts `s a`: the entry at `(b, a)` is replaced by its component of degree
`s a - s b`. -/
def matrixProj : Matrix ι ι A →+ Matrix ι ι A where
  toFun x := .of fun b a => GradedRing.proj 𝒜 (s a - s b) (x b a)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable {𝒜 s}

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

/-- If an entry is fixed by the idempotents `g b` and `g a` of degree `0`, so is its component. -/
lemma mul_matrixProj_apply (hg : ∀ a, g a ∈ 𝒜 0) {x : Matrix ι ι A} {b a : ι}
    (hb : g b * x b a = x b a) (ha : x b a * g a = x b a) :
    g b * matrixProj 𝒜 s x b a = matrixProj 𝒜 s x b a ∧
      matrixProj 𝒜 s x b a * g a = matrixProj 𝒜 s x b a := by
  rw [matrixProj_apply, GradedRing.proj_apply]
  exact ⟨by rw [← DirectSum.coe_decompose_mul_of_left_mem_zero _ (hg b), hb],
    by rw [← DirectSum.coe_decompose_mul_of_right_mem_zero _ (hg a), ha]⟩

/-- The component of a graded endomorphism for a grading `ℬ` is a graded endomorphism for a second
grading `𝒜` whose components preserve the degrees of `ℬ`, and for `ℬ`. -/
lemma matrixProj_mem (hg : ∀ a, g a ∈ 𝒜 0)
    (hℬ : ∀ (n m : ℤ) (y : A), y ∈ ℬ n → GradedRing.proj 𝒜 m y ∈ ℬ n)
    {x : Matrix ι ι A} (hx : x ∈ gradedEnd ℬ g deg s₀ l) :
    matrixProj 𝒜 s x ∈ gradedEnd ℬ g deg s₀ l ⊓ gradedEnd 𝒜 g deg s l := by
  refine mem_gradedEnd_inf (fun b a => ?_) fun _ _ => SetLike.coe_mem _
  obtain ⟨h0, hb, ha, hd⟩ := hx b a
  obtain ⟨hb', ha'⟩ := mul_matrixProj_apply (s := s) hg hb ha
  exact ⟨fun h => by rw [matrixProj_apply, h0 h, map_zero], hb', ha', hℬ _ _ _ hd⟩

end KLRW
