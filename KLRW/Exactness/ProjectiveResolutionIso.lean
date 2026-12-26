/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! # Projective resolutions: augmentations and isomorphic objects

General facts on complexes and projective resolutions in an abelian category. An augmentation
`π : K.X 0 ⟶ Z` of a chain complex `K` is a quasi-isomorphism from `K` to `Z` in degree `0`, if
`K.X 1 ⟶ K.X 0 ⟶ Z ⟶ 0` is exact and `K` is exact in positive degrees. A projective resolution of
`Z` is a projective resolution of every object isomorphic to `Z`, with the same complex.

## Main definitions

* `CategoryTheory.ProjectiveResolution.ofIso`: the change of the resolved object.

## Main statements

* `ChainComplex.quasiIso_toSingle₀Equiv_symm`: an augmentation is a quasi-isomorphism.
* `CategoryTheory.ProjectiveResolution.exists_complex_eq_iff_of_iso`: isomorphic objects have
  projective resolutions with the same complexes.
-/

@[expose] public section

namespace ChainComplex

open CategoryTheory

variable {C : Type*} [Category C] [Abelian C]

/-- **An augmentation is a quasi-isomorphism**, if `K.X 1 ⟶ K.X 0 ⟶ Z ⟶ 0` is exact and the chain
complex `K` is exact in positive degrees. -/
theorem quasiIso_toSingle₀Equiv_symm (K : ChainComplex C ℕ) {Z : C} (π : K.X 0 ⟶ Z)
    (w : K.d 1 0 ≫ π = 0) (h₀ : (ShortComplex.mk _ _ w).Exact ∧ Epi π)
    (h : ∀ n, K.ExactAt (n + 1)) : QuasiIso ((toSingle₀Equiv K Z).symm ⟨π, w⟩) := by
  refine ⟨fun n => ?_⟩
  cases n with
  | zero =>
    rw [quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 h₀
      refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
      simp only [Iso.refl_hom, HomologicalComplex.shortComplexFunctor'_map_τ₂,
        toSingle₀Equiv_symm_apply_f_zero]
      exact (Category.id_comp π).trans (Category.comp_id π).symm
    · exact K.shape 0 0 (by simp)
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · exact h n
    · exact exactAt_succ_single_obj _ _

end ChainComplex

namespace CategoryTheory.ProjectiveResolution

variable {C : Type*} [Category C] [Abelian C]

/-- A projective resolution of `Z` is a projective resolution of every object isomorphic to
`Z`. -/
noncomputable def ofIso {Z Z' : C} (R : ProjectiveResolution Z) (e : Z ≅ Z') :
    ProjectiveResolution Z' where
  complex := R.complex
  π := R.π ≫ (ChainComplex.single₀ C).map e.hom

@[simp]
lemma ofIso_complex {Z Z' : C} (R : ProjectiveResolution Z) (e : Z ≅ Z') :
    (R.ofIso e).complex = R.complex :=
  rfl

lemma ofIso_π {Z Z' : C} (R : ProjectiveResolution Z) (e : Z ≅ Z') :
    (R.ofIso e).π = R.π ≫ (ChainComplex.single₀ C).map e.hom :=
  rfl

/-- Isomorphic objects have projective resolutions with the same complexes. -/
theorem exists_complex_eq_iff_of_iso {Z Z' : C} (e : Z ≅ Z') (K : ChainComplex C ℕ) :
    (∃ R : ProjectiveResolution Z, R.complex = K) ↔
      ∃ R : ProjectiveResolution Z', R.complex = K :=
  ⟨fun ⟨R, h⟩ => ⟨R.ofIso e, h⟩, fun ⟨R, h⟩ => ⟨R.ofIso e.symm, h⟩⟩

end CategoryTheory.ProjectiveResolution
