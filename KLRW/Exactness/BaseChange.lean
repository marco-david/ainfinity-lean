/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.HomFrom
public import KLRW.ForMathlib.BasisExtension
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Base change of the complexes of morphisms

Let `F : C ⥤ D` be an additive functor from an `R`-linear to an `S`-linear category that is
semilinear over a ring homomorphism `f : R →+* S`, and let `T` be a complex of formal direct
summands of `C`. The functor maps the families of morphisms from an object `Y` into the summands
of `T` to the families of morphisms from `F.obj Y` into the summands of `T.map F`
(`CategoryTheory.IdempotentSumComplex.homMap`), compatibly with the differentials and the
idempotents.

If this map carries a basis to a basis, as for the KLRW categories over `R` and over `S`, then
linear maps on the families over `R` extend to the families over `S`, and identities between
them extend too (`KLRW/ForMathlib/BasisExtension.lean`). So a contracting homotopy of the complex
of morphisms over `R` gives one over `S`: exactness that is shown by a contracting homotopy
survives every base change. (Exactness alone does not.)

## Main definitions

* `CategoryTheory.IdempotentSumComplex.homMap`: the semilinear map of families of morphisms
  induced by a semilinear functor.

## Main statements

* `CategoryTheory.IdempotentSumComplex.HasContractingHomotopy.map`: base change of a
  contracting homotopy.
* `CategoryTheory.IdempotentSumComplex.IsExactInDegree.map_of_full_of_faithful`: a fully
  faithful linear functor preserves exactness of the complexes of morphisms.
-/

@[expose] public section

namespace CategoryTheory.IdempotentSumComplex

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
variable {R S : Type*} [Semiring R] [Semiring S] [Linear R C] [Linear S D]
variable (f : R →+* S) (F : C ⥤ D) [F.Additive]
variable (hF : ∀ {X Y : C} (c : R) (g : X ⟶ Y), F.map (c • g) = f c • F.map g)
variable (T : IdempotentSumComplex C) (Y : C)

/-- The map from the families of morphisms from `Y` into the summands of `T` to the families of
morphisms from `F.obj Y` into the summands of `T.map F`, for an additive functor `F` that is
semilinear over a ring homomorphism `f`: the family `z` becomes the family `F.map (z a)`. -/
def homMap : T.HomFrom Y →ₛₗ[f] (T.map F).HomFrom (F.obj Y) where
  toFun z a := F.map (z a)
  map_add' _ _ := funext fun _ => F.map_add
  map_smul' c z := funext fun a => hF c (z a)

variable {f F hF T Y}

lemma homMap_apply (z : T.HomFrom Y) (a : T.ι) : homMap f F hF T Y z a = F.map (z a) := rfl

/-- The map of families commutes with the differentials. -/
lemma homD_homMap (z : T.HomFrom Y) :
    (T.map F).homD S (F.obj Y) (homMap f F hF T Y z) = homMap f F hF T Y (T.homD R Y z) := by
  funext b
  simp only [homD_apply, homMap_apply, Functor.map_sum, Functor.map_comp]

/-- The map of families commutes with the idempotents. -/
lemma homIdem_homMap (z : T.HomFrom Y) :
    (T.map F).homIdem S (F.obj Y) (homMap f F hF T Y z) =
      homMap f F hF T Y (T.homIdem R Y z) := by
  funext a
  simp only [homIdem_apply, homMap_apply, Functor.map_comp]

/-- The map of families commutes with the restriction to a degree. -/
lemma homRestrict_homMap (n : ℕ) (z : T.HomFrom Y) :
    (T.map F).homRestrict S (F.obj Y) n (homMap f F hF T Y z) =
      homMap f F hF T Y (T.homRestrict R Y n z) := by
  funext a
  simp only [homRestrict_apply, homMap_apply]
  by_cases h : T.deg a = n
  · rw [ite_eq_left h, ite_eq_left (show (T.map F).deg a = n from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬(T.map F).deg a = n from h), Functor.map_zero]

/-- **Base change of a contracting homotopy.** If the map of families carries a basis to a
basis, a contracting homotopy of the complex of morphisms from `Y` into `T` gives a contracting
homotopy of the complex of morphisms from `F.obj Y` into `T.map F`. -/
theorem HasContractingHomotopy.map {ι : Type*} (b : Module.Basis ι R (T.HomFrom Y))
    (b' : Module.Basis ι S ((T.map F).HomFrom (F.obj Y)))
    (hb : ∀ i, homMap f F hF T Y (b i) = b' i) (h : T.HasContractingHomotopy R Y) :
    (T.map F).HasContractingHomotopy S (F.obj Y) := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨h', hh'⟩ := b.exists_linearMap_apply_eq b' hb h (homMap f F hF T Y)
  exact ⟨h', b.linearMap_apply_eq_of_apply_eq b' hb
    ((T.map F).homD S _ ∘ₗ h' + h' ∘ₗ (T.map F).homD S _) ((T.map F).homIdem S _) fun x => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hh', homD_homMap, homIdem_homMap,
        ← map_add, hh]⟩

end CategoryTheory.IdempotentSumComplex

/-! ## Fully faithful functors -/

namespace CategoryTheory.IdempotentSumComplex

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
variable {R : Type*} [Semiring R] [Linear R C] [Linear R D]

/-- **Exactness under a fully faithful functor.** A fully faithful `R`-linear functor `F`
preserves exactness of the complex of morphisms from `Y` into `T` in degree `n`: the complex of
morphisms from `F.obj Y` into `T.map F` is exact in degree `n`. -/
theorem IsExactInDegree.map_of_full_of_faithful (F : C ⥤ D) [F.Additive] [F.Linear R]
    [F.Full] [F.Faithful] {T : IdempotentSumComplex C} {Y : C} {n : ℕ}
    (h : T.IsExactInDegree R Y n) : (T.map F).IsExactInDegree R (F.obj Y) n := by
  let φ := homMap (RingHom.id R) F (fun c g => F.map_smul c g) T Y
  have hφ : Function.Injective φ := fun z w e => funext fun a => F.map_injective (congrFun e a)
  intro z' hdeg hidem hd
  obtain ⟨z, rfl⟩ : ∃ z, φ z = z' := ⟨fun a => F.preimage (z' a), funext fun a => F.map_preimage _⟩
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := h z
    (fun a ha => F.map_injective ((hdeg a ha).trans (F.map_zero _ _).symm))
    (hφ (by rw [← homIdem_homMap, hidem])) (hφ (by rw [← homD_homMap, hd, map_zero]))
  refine ⟨φ w, fun a ha => ?_, by rw [homIdem_homMap, hw₂], by rw [homD_homMap, hw₃]⟩
  rw [homMap_apply, hw₁ a ha, F.map_zero]

end CategoryTheory.IdempotentSumComplex
