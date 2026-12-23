/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul

/-! # The kernel of a triangular map of square zero

Let `D` be a linear map with `D ∘ D = 0` on a direct sum `B ⊕ T`. If the component of `D` from `B`
to `T` is bijective, then the kernel of `D` is its image: such a complex is exact. No condition on
`D` on the summand `T` is needed.

## Main statements

* `LinearMap.exists_mem_apply_eq_of_disjoint`: the statement for two submodules `B` and `T`, where
  the leading part of `D` on `B` is a given linear map `Φ`.
* `Module.Basis.exists_mem_span_apply_eq_of_bijOn`: the statement for a module with a basis. The
  leading part of `D` maps the members of the basis with index in `L` bijectively to the members
  with index in `U`, up to units.
-/

public section

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- **The kernel of a triangular map of square zero.** Let `D ∘ D = 0`, and let `B` and `T` be
disjoint submodules. Let `Φ` map `B` bijectively to `T`, and let `D - Φ` map `B` to `B`. Then
every element of `B ⊔ T` in the kernel of `D` is the image of an element of `B`. -/
theorem LinearMap.exists_mem_apply_eq_of_disjoint {D Φ : M →ₗ[S] M} {B T : Submodule S M}
    (hD : D ∘ₗ D = 0) (hBT : Disjoint B T) (hΦ : ∀ b ∈ B, Φ b ∈ T) (hDΦ : ∀ b ∈ B, D b - Φ b ∈ B)
    (hinj : ∀ b ∈ B, Φ b = 0 → b = 0) (hsurj : ∀ t ∈ T, ∃ b ∈ B, Φ b = t) {x : M}
    (hx : x ∈ B ⊔ T) (hDx : D x = 0) : ∃ y ∈ B, D y = x := by
  obtain ⟨b, hb, t, ht, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨b', hb', rfl⟩ := hsurj t ht
  have hB : b + Φ b' - D b' ∈ B := by
    rw [← sub_sub_eq_add_sub]
    exact B.sub_mem hb (hDΦ b' hb')
  have hD0 : D (b + Φ b' - D b') = 0 := by
    rw [map_sub, hDx, ← LinearMap.comp_apply, hD, LinearMap.zero_apply, sub_zero]
  have hΦB := hDΦ _ hB
  rw [hD0, zero_sub, neg_mem_iff] at hΦB
  exact ⟨b', hb', (sub_eq_zero.1
    (hinj _ hB (Submodule.disjoint_def.1 hBT _ hΦB (hΦ _ hB)))).symm⟩

namespace Module.Basis

variable {I : Type*} (b : Basis I S M) {L U : Set I} {e : I → I} {u : I → Sˣ}

/-- **The kernel of a triangular map of square zero, for a basis.** Let `D ∘ D = 0`, and let `L` and
`U` be disjoint sets of indices with a bijection `e` from `L` to `U`. For `k ∈ L`, let `D (b k)`
be a unit multiple of `b (e k)` up to the span of the `b k'` with `k' ∈ L`. Then every element of
the span of the members of the basis with index in `L ∪ U` in the kernel of `D` is the image of an
element of the span of those with index in `L`. -/
theorem exists_mem_span_apply_eq_of_bijOn {D : M →ₗ[S] M} (hD : D ∘ₗ D = 0)
    (hLU : Disjoint L U) (he : Set.BijOn e L U)
    (hDb : ∀ k ∈ L, D (b k) - u k • b (e k) ∈ Submodule.span S (b '' L)) {x : M}
    (hx : x ∈ Submodule.span S (b '' (L ∪ U))) (hDx : D x = 0) :
    ∃ y ∈ Submodule.span S (b '' L), D y = x := by
  classical
  let Φ : M →ₗ[S] M := b.constr ℕ fun k => u k • b (e k)
  have hΦ (k : I) : Φ (b k) = u k • b (e k) := b.constr_basis ℕ _ k
  rw [Set.image_union, Submodule.span_union] at hx
  refine LinearMap.exists_mem_apply_eq_of_disjoint (Φ := Φ) hD
    (b.linearIndependent.disjoint_span_image hLU) ?_ ?_ ?_ ?_ hx hDx
  · refine fun y hy => (Submodule.span_le (p := (Submodule.span S (b '' U)).comap Φ)).2 ?_ hy
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hΦ, Units.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e k, he.mapsTo hk, rfl⟩)
  · refine fun y hy =>
      (Submodule.span_le (p := (Submodule.span S (b '' L)).comap (D - Φ))).2 ?_ hy
    rintro _ ⟨k, hk, rfl⟩
    simpa only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, hΦ] using hDb k hk
  · have hli : LinearIndependent S (Φ ∘ fun k : L => b k) := by
      convert (b.linearIndependent.comp _ he.injOn.injective).units_smul fun k : L => u k
      exact funext fun k => hΦ k
    rw [Set.image_eq_range]
    exact Submodule.disjoint_def.1 (Submodule.range_ker_disjoint hli)
  · refine fun t ht => (Submodule.span_le (p := (Submodule.span S (b '' L)).map Φ)).2 ?_ ht
    rintro _ ⟨k', hk', rfl⟩
    obtain ⟨k, hk, rfl⟩ := he.surjOn hk'
    refine ⟨(u k)⁻¹ • b k, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [Units.smul_def, map_smul, hΦ, ← Units.smul_def, inv_smul_smul]

end Module.Basis
