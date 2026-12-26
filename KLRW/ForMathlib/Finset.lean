/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.SymmDiff

/-! # General lemmas on finite sets

The symmetric difference of a finite set and the set with one element removed or added, and two
lemmas on the fibres `j i = j₀` of a function `j` on a finite set of indices. These lemmas do not
mention anything specific to KLRW algebras and are candidates for Mathlib.
-/

@[expose] public section

namespace Finset

/-! ## Symmetric differences -/

section SymmDiff

variable {α : Type*} [DecidableEq α] {s : Finset α} {e : α}

lemma symmDiff_erase_self (he : e ∈ s) : symmDiff s (s.erase e) = {e} := by
  ext f
  by_cases hf : f = e <;> simp [mem_symmDiff, hf, he]

lemma symmDiff_insert_self (he : e ∉ s) : symmDiff s (insert e s) = {e} := by
  ext f
  by_cases hf : f = e <;> simp [mem_symmDiff, hf, he]

end SymmDiff

/-! ## Fibres of a function on the indices -/

/-- In a vanishing sum `∑ A i * x i`, if the terms with `j i < j₀` have zero coefficient and those
with `j i > j₀` vanish, then the terms with `j i = j₀` sum to zero. -/
lemma sum_filter_eq_zero_of_sum_eq_zero {ι R : Type*} [CommRing R] {s : Finset ι} (j : ι → ℕ)
    (j₀ : ℕ) {A x y : ι → R} (hsum : ∑ i ∈ s, A i * x i = 0)
    (hlt : ∀ i ∈ s, j i < j₀ → A i = 0) (hgt : ∀ i ∈ s, x i ≠ 0 → j i ≤ j₀)
    (heq : ∀ i ∈ s, j i = j₀ → x i = y i) :
    ∑ i ∈ s with j i = j₀, A i * y i = 0 := by
  rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun i hi => ?_).trans hsum
  split_ifs with h
  · rw [heq i hi h]
  · rcases lt_or_gt_of_ne h with h | h
    · simp [hlt i hi h]
    · have hx : x i = 0 := by_contra fun hx => absurd (hgt i hi hx) (by omega)
      simp [hx]

/-- If the words `u i = w (j i) ++ v i` are distinct, so are the words `v i` with a given `j i`. -/
lemma injOn_filter_of_eq_append {ι α : Type*} {F : Finset ι} {u v : ι → List α}
    {w : ℕ → List α} {j : ι → ℕ} (hu : Set.InjOn u F) (hw : ∀ i ∈ F, u i = w (j i) ++ v i)
    (j₀ : ℕ) : Set.InjOn v (F.filter fun i => j i = j₀) := fun i₁ hi₁ i₂ hi₂ h => by
  rw [Finset.coe_filter] at hi₁ hi₂
  exact hu hi₁.1 hi₂.1 (by rw [hw i₁ hi₁.1, hw i₂ hi₂.1, hi₁.2, hi₂.2, h])

end Finset
