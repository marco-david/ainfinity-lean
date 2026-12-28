/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.WellFounded

/-! # Unitriangular changes of basis

Let `b` be a basis of a module, indexed by `ι`, and let `ℓ : ι → α` be a level function with
values in a well-founded preorder. A family `v` with `v i - b i` in the span of the basis
vectors of lower level, for every `i`, is again a basis: the change of basis is unitriangular
for the filtration by levels. The index set may be infinite.

## Main definitions

* `Module.Basis.unitriangular b ℓ h`: the basis given by such a family `v`.

## Main results

* `Module.Basis.linearIndependent_of_sub_mem_span_image`: such a family is linearly independent.
* `Module.Basis.span_eq_top_of_sub_mem_span_image`: such a family spans.
* `Module.Basis.unitriangular_apply`: the vectors of `Module.Basis.unitriangular b ℓ h` are
  those of `v`.

## Proof

Linear independence: in a vanishing combination of the `v i`, take a term with nonzero
coefficient of maximal level; its coordinate in `b` comes from that term alone. Spanning: `b i`
is in the span of the `v j`, by well-founded induction on the level of `i`.
-/

@[expose] public section

namespace Module.Basis

open Submodule

variable {ι R M α : Type*} [Ring R] [AddCommGroup M] [Module R M] [Preorder α]
variable (b : Basis ι R M) (ℓ : ι → α) {v : ι → M}

/-- The coordinates of `v i` in `b`, at indices `j` whose level is not below that of `i`: `1` at
`i`, and `0` elsewhere. -/
lemma repr_apply_eq_single_of_sub_mem_span_image
    (h : ∀ i, v i - b i ∈ span R (b '' {j | ℓ j < ℓ i})) {i j : ι} (hj : ¬ ℓ j < ℓ i) :
    b.repr (v i) j = Finsupp.single i 1 j := by
  have hsub := (b.mem_span_image.mp (h i))
  have hj0 : b.repr (v i - b i) j = 0 :=
    Finsupp.notMem_support_iff.mp fun hmem => hj (hsub hmem)
  rw [map_sub, Finsupp.sub_apply, repr_self, sub_eq_zero] at hj0
  exact hj0

/-- **Unitriangular families are linearly independent.** -/
theorem linearIndependent_of_sub_mem_span_image
    (h : ∀ i, v i - b i ∈ span R (b '' {j | ℓ j < ℓ i})) : LinearIndependent R v := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg i hi => by_contra fun hgi => ?_
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_maximalFor ℓ (s.filter fun j => g j ≠ 0)
    ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hsum := congrArg (fun x => b.repr x i₀) hg
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    map_zero, Finsupp.coe_zero, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single i₀ (fun j hj hji₀ => ?_) (fun h' => absurd (Finset.mem_filter.mp hi₀).1
    h'), repr_apply_eq_single_of_sub_mem_span_image b ℓ h (lt_irrefl _)] at hsum
  · simp only [Finsupp.single_eq_same, smul_eq_mul, mul_one] at hsum
    exact (Finset.mem_filter.mp hi₀).2 hsum
  · by_cases hgj : g j = 0
    · rw [hgj, zero_smul]
    rw [repr_apply_eq_single_of_sub_mem_span_image b ℓ h
      (fun hlt => hlt.not_ge (hmax (Finset.mem_filter.mpr ⟨hj, hgj⟩) hlt.le)),
      Finsupp.single_eq_of_ne hji₀.symm, smul_zero]

/-- Every basis vector `b i` is in the span of a unitriangular family `v`. -/
lemma mem_span_range_of_sub_mem_span_image [WellFoundedLT α]
    (h : ∀ i, v i - b i ∈ span R (b '' {j | ℓ j < ℓ i})) (i : ι) :
    b i ∈ span R (Set.range v) := by
  induction hi : ℓ i using WellFoundedLT.induction generalizing i with
  | ind a ih =>
  have hle : span R (b '' {j | ℓ j < ℓ i}) ≤ span R (Set.range v) :=
    span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact ih _ (hi ▸ hj) j rfl)
  have := sub_mem (subset_span (Set.mem_range_self i)) (hle (h i))
  rwa [sub_sub_cancel] at this

/-- **Unitriangular families span.** -/
theorem span_eq_top_of_sub_mem_span_image [WellFoundedLT α]
    (h : ∀ i, v i - b i ∈ span R (b '' {j | ℓ j < ℓ i})) : span R (Set.range v) = ⊤ :=
  eq_top_iff.mpr <| b.span_eq.symm.le.trans <| span_le.mpr <| by
    rintro _ ⟨i, rfl⟩
    exact mem_span_range_of_sub_mem_span_image b ℓ h i

/-- **Unitriangular change of basis.** If `ℓ : ι → α` is a level function with values in a
well-founded preorder and `v i - b i` lies in the span of the basis vectors `b j` of lower
level `ℓ j < ℓ i`, for every `i`, then the family `v` is a basis. -/
noncomputable def unitriangular [WellFoundedLT α]
    (h : ∀ i, v i - b i ∈ span R (b '' {j | ℓ j < ℓ i})) : Basis ι R M :=
  .mk (b.linearIndependent_of_sub_mem_span_image ℓ h)
    (b.span_eq_top_of_sub_mem_span_image ℓ h).ge

@[simp] lemma unitriangular_apply [WellFoundedLT α]
    (h : ∀ i, v i - b i ∈ span R (b '' {j | ℓ j < ℓ i})) (i : ι) :
    b.unitriangular ℓ h i = v i :=
  Basis.mk_apply _ _ i

end Module.Basis
