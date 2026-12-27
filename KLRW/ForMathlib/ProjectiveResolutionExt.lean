/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-! # `Ext` from a projective resolution whose `Hom` complex has zero differential

Let `R` be a projective resolution of an object `X` of an abelian category, and `Y` an object.
If the differential of the complex `R.complex`, followed by any morphism to `Y`, is zero, then the
complex `Hom(R.complex, Y)` has zero differential, so its cohomology in degree `n` is
`Hom(R.complex.X n, Y)`. This file proves that the class map `ProjectiveResolution.extMk` is then
a bijection from `Hom(R.complex.X n, Y)` onto `Ext X Y n`, in every degree `n`. It does not
mention anything specific to KLRW algebras and is a candidate for Mathlib.

## Main definitions

* `CategoryTheory.ProjectiveResolution.homAddEquivExt`: the class map as an additive equivalence,
  if the `Hom` complex has zero differential.

## Main statements

* `CategoryTheory.ProjectiveResolution.eq_zero_of_extMk_eq_zero`: in degree `0`, a morphism
  whose class in `Ext X Y 0` is zero is zero.
* `CategoryTheory.ProjectiveResolution.extMk_bijective_of_d_comp_eq_zero`: the class map is a
  bijection if the `Hom` complex has zero differential. The version
  `CategoryTheory.ProjectiveResolution.extMk_bijective_of_d_comp_eq_zero_of_degree` needs the
  hypothesis only at the degree in question.
-/

@[expose] public section

namespace CategoryTheory.ProjectiveResolution

open CochainComplex HomComplex Abelian

variable {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y : C} (R : ProjectiveResolution X)

/-- In degree `0`, a morphism `R.complex.X 0 ⟶ Y` whose class in `Ext X Y 0` is zero is zero:
there are no coboundaries in degree `0`. -/
lemma eq_zero_of_extMk_eq_zero (f : R.complex.X 0 ⟶ Y) (hf : R.complex.d 1 0 ≫ f = 0)
    (h0 : R.extMk f 1 rfl hf = 0) : f = 0 := by
  simp only [← R.extEquivCohomologyClass.apply_eq_iff_eq, extEquivCohomologyClass_extMk,
    extEquivCohomologyClass_zero, CohomologyClass.mk_eq_zero_iff] at h0
  rw [Cocycle.toSingleMk_mem_coboundaries_iff _ _ _ _ _ 1 (by lia)] at h0
  obtain ⟨g, hg⟩ := h0
  rw [(isZero_of_isStrictlyLE R.cochainComplex 0 1).eq_of_src g 0, Limits.comp_zero] at hg
  rw [← cancel_epi (R.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom, ← hg, Limits.comp_zero]

/-- **`Ext` from a resolution, in one degree.** If the differentials of the complex of a projective
resolution `R` of `X` into and out of degree `n`, followed by any morphism to `Y`, are zero, then
the class map `ProjectiveResolution.extMk` is a bijection from `R.complex.X n ⟶ Y` onto
`Ext X Y n`. -/
theorem extMk_bijective_of_d_comp_eq_zero_of_degree (n : ℕ)
    (h : ∀ f : R.complex.X n ⟶ Y, R.complex.d (n + 1) n ≫ f = 0)
    (h' : ∀ (m : ℕ) (g : R.complex.X m ⟶ Y), m + 1 = n → R.complex.d n m ≫ g = 0) :
    Function.Bijective fun f : R.complex.X n ⟶ Y => R.extMk f (n + 1) rfl (h f) := by
  refine ⟨fun f g hfg => ?_, fun α => ?_⟩
  · have h0 := (R.sub_extMk f g _ rfl (h f) (h g)).symm.trans (sub_eq_zero.2 hfg)
    rw [← sub_eq_zero]
    cases n with
    | zero => exact R.eq_zero_of_extMk_eq_zero _ _ h0
    | succ p =>
      obtain ⟨g', hg'⟩ := (R.extMk_eq_zero_iff (f - g) _ rfl _ p rfl).1 h0
      rw [← hg', h' p g' rfl]
  · obtain ⟨f, -, rfl⟩ := R.extMk_surjective α (n + 1) rfl
    exact ⟨f, rfl⟩

/-- **`Ext` from a resolution whose `Hom` complex has zero differential.** If the differential
of the complex of a projective resolution `R` of `X`, followed by any morphism to `Y`, is zero,
then every morphism `R.complex.X n ⟶ Y` is a cocycle, and the class map
`ProjectiveResolution.extMk` is a bijection from `R.complex.X n ⟶ Y` onto `Ext X Y n`. -/
theorem extMk_bijective_of_d_comp_eq_zero
    (h : ∀ (i j : ℕ) (f : R.complex.X j ⟶ Y), R.complex.d i j ≫ f = 0) (n : ℕ) :
    Function.Bijective fun f : R.complex.X n ⟶ Y => R.extMk f (n + 1) rfl (h _ _ f) :=
  R.extMk_bijective_of_d_comp_eq_zero_of_degree n (h _ _) fun _ g _ => h _ _ g

/-- If the differential of `R.complex`, followed by any morphism to `Y`, is zero, the class map is
an additive equivalence of `R.complex.X n ⟶ Y` and `Ext X Y n`. -/
noncomputable def homAddEquivExt
    (h : ∀ (i j : ℕ) (f : R.complex.X j ⟶ Y), R.complex.d i j ≫ f = 0) (n : ℕ) :
    (R.complex.X n ⟶ Y) ≃+ Ext X Y n :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun f => R.extMk f (n + 1) rfl (h _ _ f))
    fun _ _ => (R.add_extMk _ _ _ rfl _ _).symm) (R.extMk_bijective_of_d_comp_eq_zero h n)

lemma homAddEquivExt_apply
    (h : ∀ (i j : ℕ) (f : R.complex.X j ⟶ Y), R.complex.d i j ≫ f = 0) (n : ℕ)
    (f : R.complex.X n ⟶ Y) : R.homAddEquivExt h n f = R.extMk f (n + 1) rfl (h _ _ f) :=
  rfl

end CategoryTheory.ProjectiveResolution
