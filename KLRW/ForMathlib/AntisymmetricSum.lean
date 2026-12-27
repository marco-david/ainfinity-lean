/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.LinearMap.Defs

/-! # Double sums of antisymmetric functions

A double sum of an antisymmetric function over the pairs of distinct elements of a finite set is
zero, over any additive group. It follows that a linear combination of anticommuting operators of
square zero has square zero. The Koszul differentials square to zero for this reason
(`KLRW/Exactness/Koszul.lean`, `KLRW/SlOmega1/Model/Operators.lean`).

## Main statements

* `Finset.sum_sum_erase_eq_zero_of_antisymm`: the double sum.
* `LinearMap.sum_smul_sum_smul_eq_zero`: the square of a linear combination of operators.
-/

@[expose] public section

namespace Finset

/-- A double sum over the pairs of distinct elements of `s` of an antisymmetric function vanishes.
This holds over any additive group, including those of characteristic `2`. -/
theorem sum_sum_erase_eq_zero_of_antisymm {α M : Type*} [DecidableEq α] [AddCommGroup M]
    (s : Finset α) (f : α → α → M) (hf : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → f k i = -f i k) :
    ∑ i ∈ s, ∑ k ∈ s.erase i, f i k = 0 := by
  simp_rw [← filter_ne, sum_filter]
  rw [← sum_product']
  refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i, k⟩ hp
    rw [mem_product] at hp
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h, hf i hp.1 k hp.2 h]
  · rintro ⟨i, k⟩ _ hne heq
    simp_all
  · rintro ⟨i, k⟩ hp
    simpa [and_comm] using hp
  · intros
    rfl

end Finset

/-- The square of a linear combination of anticommuting operators of square zero is zero. -/
theorem LinearMap.sum_smul_sum_smul_eq_zero {ι R M : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] [AddCommGroup M] [Module R M] (T : ι → M →ₗ[R] M)
    (hT : ∀ i x, T i (T i x) = 0) (hTT : ∀ i k x, T i (T k x) + T k (T i x) = 0) (a : ι → R)
    (x : M) : ∑ i, a i • T i (∑ k, a k • T k x) = 0 := by
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun i _ => (Finset.sum_erase _ ?_).symm).trans
    (Finset.sum_sum_erase_eq_zero_of_antisymm _ (fun i k => a i • a k • T i (T k x))
      fun i _ k _ _ => ?_)
  · rw [hT, smul_zero, smul_zero]
  · rw [eq_neg_iff_add_eq_zero, smul_comm, ← smul_add, ← smul_add, hTT, smul_zero, smul_zero]
