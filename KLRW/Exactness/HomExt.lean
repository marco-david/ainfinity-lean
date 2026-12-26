/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.ProjectiveResolutionExt

/-! # `Ext` as the group of morphisms from a term of a minimal projective resolution

Let `R` be a projective resolution of an object `X` of an abelian category, and `Y` an object. If
the differential of `R.complex`, followed by any morphism to `Y`, is zero, the class map is a
bijection from `R.complex.X n ⟶ Y` onto `Ext X Y n`
(`KLRW/ForMathlib/ProjectiveResolutionExt.lean`). This file states it as an additive equivalence.

## Main definitions

* `CategoryTheory.ProjectiveResolution.homAddEquivExt`: the additive equivalence.
-/

@[expose] public section

namespace CategoryTheory.ProjectiveResolution

open Abelian

variable {C : Type*} [Category C] [Abelian C] [HasExt C] {X Y : C} (R : ProjectiveResolution X)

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
