/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.ProjectiveResolutionExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! # `Ext` from a resolution whose `Hom` complex has zero differential, in a linear category

This file adds the scalars to `KLRW/ForMathlib/ProjectiveResolutionExt.lean`: in a linear abelian
category, the class map from `Hom(R.complex.X n, Y)` to `Ext X Y n` is linear. It does not mention
anything specific to KLRW algebras and is a candidate for Mathlib.

## Main definitions

* `CategoryTheory.ProjectiveResolution.homLinearEquivExt`: the class map as a linear equivalence,
  if the `Hom` complex has zero differential.
-/

@[expose] public section

namespace CategoryTheory.ProjectiveResolution

open Abelian

variable {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y : C} (R : ProjectiveResolution X)
variable (R₀ : Type*) [Ring R₀] [Linear R₀ C]

/-- If the differential of `R.complex`, followed by any morphism to `Y`, is zero, the class map is
a linear equivalence of `R.complex.X n ⟶ Y` and `Ext X Y n`, in a linear category. -/
noncomputable def homLinearEquivExt
    (h : ∀ (i j : ℕ) (f : R.complex.X j ⟶ Y), R.complex.d i j ≫ f = 0) (n : ℕ) :
    (R.complex.X n ⟶ Y) ≃ₗ[R₀] Ext X Y n where
  __ := R.homAddEquivExt h n
  map_smul' r f := (R.smul_extMk r f (n + 1) rfl (h _ _ f)).symm

lemma homLinearEquivExt_apply
    (h : ∀ (i j : ℕ) (f : R.complex.X j ⟶ Y), R.complex.d i j ≫ f = 0) (n : ℕ)
    (f : R.complex.X n ⟶ Y) :
    R.homLinearEquivExt R₀ h n f = R.extMk f (n + 1) rfl (h _ _ f) :=
  rfl

end CategoryTheory.ProjectiveResolution
