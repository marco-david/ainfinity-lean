/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.CategoryTheory.Retract

/-! # A retract of a projective resolution

Let `P` be a projective resolution of an object `Z`, and let `K` be a chain complex that is a
retract of `P.complex`, with inclusion `i : K ⟶ P.complex` and retraction `r : P.complex ⟶ K`. If
`r ≫ i` is compatible with the augmentation `P.π`, then `K`, augmented by `i ≫ P.π`, is a projective
resolution of `Z`: the objects of `K` are retracts of those of `P.complex`, hence projective, the
augmentation of `K` is a retract of `P.π` in the arrow category, and quasi-isomorphisms are stable
under retracts. This file does not mention anything specific to KLRW algebras and is a candidate for
Mathlib.

## Main definitions

* `CategoryTheory.ProjectiveResolution.retractArrowπ`: the augmentation of the retract is a retract
  of the augmentation of the resolution.
* `CategoryTheory.ProjectiveResolution.ofRetract`: the projective resolution given by the retract.
-/

@[expose] public section

namespace CategoryTheory.ProjectiveResolution

open Limits

variable {C : Type*} [Category C] [HasZeroObject C] [HasZeroMorphisms C]
variable {Z : C} (P : ProjectiveResolution Z) {K : ChainComplex C ℕ}

/-- If the complex `K` is a retract of the complex of a projective resolution, compatibly with the
augmentation `P.π`, then the augmentation `h.i ≫ P.π` of `K` is a retract of `P.π` in the arrow
category. -/
@[simps]
noncomputable def retractArrowπ (h : Retract K P.complex) (hπ : h.r ≫ h.i ≫ P.π = P.π) :
    RetractArrow (h.i ≫ P.π) P.π where
  i := Arrow.homMk h.i (𝟙 _) (Category.comp_id _).symm
  r := Arrow.homMk h.r (𝟙 _) (hπ.trans (Category.comp_id _).symm)
  retract := by ext1 <;> simp

variable [∀ i, K.HasHomology i]

/-- A retract of a projective resolution, compatible with the augmentation, is a projective
resolution of the same object. -/
noncomputable def ofRetract (h : Retract K P.complex) (hπ : h.r ≫ h.i ≫ P.π = P.π) :
    ProjectiveResolution Z where
  complex := K
  projective n := (h.map (HomologicalComplex.eval C _ n)).projective (p := P.projective n)
  π := h.i ≫ P.π
  quasiIso := quasiIso_of_retractArrow (P.retractArrowπ h hπ)

@[simp]
lemma ofRetract_complex (h : Retract K P.complex) (hπ : h.r ≫ h.i ≫ P.π = P.π) :
    (P.ofRetract h hπ).complex = K :=
  rfl

@[simp]
lemma ofRetract_π (h : Retract K P.complex) (hπ : h.r ≫ h.i ≫ P.π = P.π) :
    (P.ofRetract h hπ).π = h.i ≫ P.π :=
  rfl

end CategoryTheory.ProjectiveResolution
