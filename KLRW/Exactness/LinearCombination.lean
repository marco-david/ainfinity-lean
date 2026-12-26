/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Products of tuples with matrices, as linear combinations of the rows

Let `A` be a semiring, not necessarily commutative. The product of a tuple `x : ι → A` with a
matrix `m : ι → κ → A` is the linear combination `Fintype.linearCombination A m x` of the rows of
`m`, with the entries `∑ a, x a * m a b`. This file collects the facts on it that the complexes of
left modules use, and some facts on linear combinations in an arbitrary module that only depend on
the vectors at the nonzero coefficients.

## Main statements

* `Fintype.linearCombination_pi_apply`: the entries of the product of a tuple with a matrix.
* `Fintype.linearCombination_linearCombination_apply`: the product with two matrices in turn.
* `Fintype.linearCombination_congr_of_ne_zero`, `Fintype.linearCombination_eq_zero_of_ne_zero`,
  `Fintype.linearCombination_mem_of_ne_zero`: only the nonzero coefficients matter.
-/

@[expose] public section

namespace Fintype

variable {ι κ μ A M : Type*} [Fintype ι] [Semiring A] [AddCommMonoid M] [Module A M]

/-- The entries of the product of a tuple with a matrix. -/
lemma linearCombination_pi_apply (m : ι → κ → A) (x : ι → A) (b : κ) :
    Fintype.linearCombination A m x b = ∑ a, x a * m a b := by
  simp only [linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The product of a tuple with two matrices in turn is its product with their product. -/
lemma linearCombination_linearCombination_apply [Fintype κ] (f : ι → κ → A) (g : κ → μ → A)
    (x : ι → A) (c : μ) : Fintype.linearCombination A g (Fintype.linearCombination A f x) c =
      ∑ a, x a * ∑ b, f a b * g b c := by
  simp only [linearCombination_pi_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- A linear combination only depends on the vectors at the nonzero coefficients. -/
lemma linearCombination_congr_of_ne_zero {F G : ι → M} {x : ι → A}
    (h : ∀ a, x a ≠ 0 → F a = G a) :
      Fintype.linearCombination A F x = Fintype.linearCombination A G x := by
  rw [linearCombination_apply, linearCombination_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : x a = 0
  · rw [ha, zero_smul, zero_smul]
  · rw [h a ha]

/-- A linear combination is zero, if the vectors at the nonzero coefficients are. -/
lemma linearCombination_eq_zero_of_ne_zero {F : ι → M} {x : ι → A}
    (h : ∀ a, x a ≠ 0 → F a = 0) : Fintype.linearCombination A F x = 0 := by
  rw [linearCombination_congr_of_ne_zero (G := 0) h, linearCombination_apply]
  exact Finset.sum_eq_zero fun a _ => smul_zero _

/-- A linear combination is in a submodule, if the vectors at the nonzero coefficients are. -/
lemma linearCombination_mem_of_ne_zero {N : Submodule A M} {F : ι → M} {x : ι → A}
    (h : ∀ a, x a ≠ 0 → F a ∈ N) : Fintype.linearCombination A F x ∈ N := by
  rw [linearCombination_apply]
  refine sum_mem fun a _ => ?_
  by_cases ha : x a = 0
  · rw [ha, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (h a ha)

end Fintype
