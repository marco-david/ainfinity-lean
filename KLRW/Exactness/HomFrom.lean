/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.IdempotentSumComplex
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Morphisms from an object into a complex of formal direct summands

Let `C` be an `R`-linear category, `T` an `IdempotentSumComplex C` and `Y` an object of `C`. The
morphisms from `Y` into the terms of the chain complex of `T` form a complex of `R`-modules. This
file describes it without the Karoubi envelope and the additive completion: an element is a
family `z a : Y ⟶ T.obj a` over all summands `a` (`T.HomFrom Y`), the differential `T.homD R Y`
composes with the matrix of components of `T`, and `T.homIdem R Y` composes with the
idempotents. The complex of morphisms into the formal direct summands is the image of
`homIdem`, on which `homD` squares to zero.

For the KLRW category, the family of these complexes over all objects `Y` is the complex of
projective right modules of a certificate, so the complex of modules is exact where each of them
is.

## Main definitions

* `CategoryTheory.IdempotentSumComplex.HomFrom`: families of morphisms from `Y` to the summands.
* `CategoryTheory.IdempotentSumComplex.homD`, `homIdem`: the differential and the idempotent.
* `CategoryTheory.IdempotentSumComplex.homRestrict`: the part of a family in one degree.

## Main statements

* `CategoryTheory.IdempotentSumComplex.exists_homD_eq`: if `h` is a contracting homotopy,
  `homD ∘ h + h ∘ homD = homIdem`, then every cycle in the image of `homIdem` is a boundary.
* `CategoryTheory.IdempotentSumComplex.exists_homD_eq_of_degree`: the same in one degree, for a
  homotopy that contracts the degrees `n ≥ 1` only.
-/

@[expose] public noncomputable section

namespace CategoryTheory.IdempotentSumComplex

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (R : Type*) [Semiring R] [Linear R C]
variable (T : IdempotentSumComplex C) (Y : C)

/-- The families of morphisms from the object `Y` to the summands of `T`. The families `z` with
`z a ≫ T.idem a = z a` for all `a` are the morphisms from `Y` into the formal direct summands,
all degrees together. -/
abbrev HomFrom : Type _ := ∀ a : T.ι, (Y ⟶ T.obj a)

/-- The differential on the families of morphisms from `Y`: composition with the matrix of
components of `T`. -/
def homD : T.HomFrom Y →ₗ[R] T.HomFrom Y where
  toFun z b := ∑ a, z a ≫ T.d a b
  map_add' z w := by
    ext b
    simp only [Pi.add_apply, Preadditive.add_comp, Finset.sum_add_distrib]
  map_smul' c z := by
    ext b
    simp only [Pi.smul_apply, Linear.smul_comp, Finset.smul_sum, RingHom.id_apply]

/-- The idempotent on the families of morphisms from `Y`: composition with the idempotents of
the summands of `T`. -/
def homIdem : T.HomFrom Y →ₗ[R] T.HomFrom Y where
  toFun z a := z a ≫ T.idem a
  map_add' z w := by
    ext a
    simp only [Pi.add_apply, Preadditive.add_comp]
  map_smul' c z := by
    ext a
    simp only [Pi.smul_apply, Linear.smul_comp, RingHom.id_apply]

variable {R T Y}

lemma homD_apply (z : T.HomFrom Y) (b : T.ι) : T.homD R Y z b = ∑ a, z a ≫ T.d a b := rfl

lemma homIdem_apply (z : T.HomFrom Y) (a : T.ι) : T.homIdem R Y z a = z a ≫ T.idem a := rfl

@[simp]
lemma homD_homD (z : T.HomFrom Y) : T.homD R Y (T.homD R Y z) = 0 := by
  ext c
  simp only [homD_apply, Preadditive.sum_comp, Category.assoc, Pi.zero_apply]
  rw [Finset.sum_comm]
  simp only [← Preadditive.comp_sum, T.sum_d_comp_d, comp_zero, Finset.sum_const_zero]

@[simp]
lemma homIdem_homIdem (z : T.HomFrom Y) : T.homIdem R Y (T.homIdem R Y z) = T.homIdem R Y z := by
  ext a
  simp only [homIdem_apply, Category.assoc, T.idem_idem]

@[simp]
lemma homD_homIdem (z : T.HomFrom Y) : T.homD R Y (T.homIdem R Y z) = T.homD R Y z := by
  ext b
  simp only [homD_apply, homIdem_apply, Category.assoc, T.idem_comp_d]

@[simp]
lemma homIdem_homD (z : T.HomFrom Y) : T.homIdem R Y (T.homD R Y z) = T.homD R Y z := by
  ext b
  simp only [homD_apply, homIdem_apply, Preadditive.sum_comp, Category.assoc, T.d_comp_idem]

/-- **A contracting homotopy gives exactness.** If `homD ∘ h + h ∘ homD = homIdem`, then every
cycle in the image of the idempotent is the boundary of an element of the image. -/
theorem exists_homD_eq (h : T.HomFrom Y →ₗ[R] T.HomFrom Y)
    (hh : ∀ z, T.homD R Y (h z) + h (T.homD R Y z) = T.homIdem R Y z) {z : T.HomFrom Y}
    (hz : T.homIdem R Y z = z) (hD : T.homD R Y z = 0) :
    ∃ w, T.homIdem R Y w = w ∧ T.homD R Y w = z := by
  refine ⟨T.homIdem R Y (h z), homIdem_homIdem _, ?_⟩
  have key := hh z
  rw [hD, map_zero, add_zero, hz] at key
  rw [homD_homIdem, key]

/-! ### Degrees -/

variable (R T Y) in
/-- The part of a family of morphisms in the homological degree `n`: the components at the
summands of the other degrees are replaced by zero. -/
def homRestrict (n : ℕ) : T.HomFrom Y →ₗ[R] T.HomFrom Y where
  toFun z a := if T.deg a = n then z a else 0
  map_add' z w := by
    ext a
    by_cases h : T.deg a = n <;> simp [h]
  map_smul' c z := by
    ext a
    by_cases h : T.deg a = n <;> simp [h]

lemma homRestrict_apply (n : ℕ) (z : T.HomFrom Y) (a : T.ι) :
    T.homRestrict R Y n z a = if T.deg a = n then z a else 0 := rfl

lemma homRestrict_eq_self {n : ℕ} {z : T.HomFrom Y} (hz : ∀ a, T.deg a ≠ n → z a = 0) :
    T.homRestrict R Y n z = z := by
  ext a
  by_cases h : T.deg a = n
  · simp [homRestrict_apply, h]
  · simp [homRestrict_apply, h, hz a h]

lemma homRestrict_apply_of_ne {n : ℕ} (z : T.HomFrom Y) {a : T.ι} (h : T.deg a ≠ n) :
    T.homRestrict R Y n z a = 0 := by
  simp [homRestrict_apply, h]

/-- The differential lowers the degree by one. -/
lemma homD_homRestrict_succ (n : ℕ) (z : T.HomFrom Y) :
    T.homD R Y (T.homRestrict R Y (n + 1) z) = T.homRestrict R Y n (T.homD R Y z) := by
  ext b
  simp only [homD_apply, homRestrict_apply]
  by_cases hb : T.deg b = n
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : T.deg a = n + 1
    · simp only [ha, ↓reduceIte]
    · simp only [ha, ↓reduceIte, T.d_eq_zero a b (by omega), comp_zero]
  · simp only [hb, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : T.deg a = n + 1
    · simp only [ha, ↓reduceIte, T.d_eq_zero a b (by omega), comp_zero]
    · simp only [ha, ↓reduceIte, zero_comp]

lemma homIdem_homRestrict (n : ℕ) (z : T.HomFrom Y) :
    T.homIdem R Y (T.homRestrict R Y n z) = T.homRestrict R Y n (T.homIdem R Y z) := by
  ext a
  by_cases h : T.deg a = n <;> simp [homIdem_apply, homRestrict_apply, h]

/-- **Exactness in one degree.** If `homD ∘ h + h ∘ homD` agrees with `homIdem` on the families
of degree `n`, then every cycle of degree `n` in the image of the idempotent is the boundary of
an element of degree `n + 1` of the image. -/
theorem exists_homD_eq_of_degree {n : ℕ} (h : T.HomFrom Y →ₗ[R] T.HomFrom Y)
    (hh : ∀ z, (∀ a, T.deg a ≠ n → z a = 0) →
      T.homD R Y (h z) + h (T.homD R Y z) = T.homIdem R Y z)
    {z : T.HomFrom Y} (hn : ∀ a, T.deg a ≠ n → z a = 0) (hz : T.homIdem R Y z = z)
    (hD : T.homD R Y z = 0) :
    ∃ w, (∀ a, T.deg a ≠ n + 1 → w a = 0) ∧ T.homIdem R Y w = w ∧ T.homD R Y w = z := by
  refine ⟨T.homRestrict R Y (n + 1) (T.homIdem R Y (h z)),
    fun a ha => homRestrict_apply_of_ne _ ha, ?_, ?_⟩
  · rw [homIdem_homRestrict, homIdem_homIdem]
  · rw [homD_homRestrict_succ, homD_homIdem]
    have key := hh z hn
    rw [hD, map_zero, add_zero, hz] at key
    rw [key, homRestrict_eq_self hn]

end CategoryTheory.IdempotentSumComplex
