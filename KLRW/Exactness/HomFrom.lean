/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.IdempotentSumComplex
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-! # Morphisms from an object into a complex of formal direct summands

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
* `CategoryTheory.IdempotentSumComplex.homPrecomp`: precomposition with a morphism `Z ⟶ Y`,
  which commutes with the differential and the idempotent.
* `CategoryTheory.IdempotentSumComplex.IsExactInDegree`: exactness of the complex of morphisms
  from `Y` in one degree.
* `CategoryTheory.IdempotentSumComplex.homologyAnnihilator`: the endomorphisms of `Y` that act
  by zero on the homology in one degree.

## Main statements

* `CategoryTheory.IdempotentSumComplex.exists_homD_eq_of_degree`: if `homD ∘ h + h ∘ homD`
  agrees with `homIdem` on the families of degree `n`, then every cycle of degree `n` in the
  image of `homIdem` is a boundary.
* `CategoryTheory.IdempotentSumComplex.HasContractingHomotopy.isExactInDegree`: a complex of
  morphisms with a contracting homotopy is exact in every degree.
* `CategoryTheory.IdempotentSumComplex.isExactInDegree_zero_iff`: in degree `0` every family is
  a cycle, so exactness says that every family in the image of the idempotent is a boundary.
* `CategoryTheory.IdempotentSumComplex.IsExactInDegree.of_sum_comp_eq_id`: if the identity of
  `Y` is a linear combination of composites through objects at which the complex of morphisms is
  exact in a degree, then the complex of morphisms from `Y` is exact in that degree.
-/

@[expose] public noncomputable section

namespace CategoryTheory.IdempotentSumComplex

/-! ### The differential and the idempotent -/

section Differential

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

/-- A family of morphisms into the summands of degree `0` is a cycle. -/
lemma homD_eq_zero_of_degree_zero {z : T.HomFrom Y} (hn : ∀ a, T.deg a ≠ 0 → z a = 0) :
    T.homD R Y z = 0 := by
  ext b
  rw [homD_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : T.deg a = 0
  · rw [T.d_eq_zero a b (by omega), comp_zero]
  · rw [hn a ha, zero_comp]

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

lemma homRestrict_succ_apply_comp_d (n : ℕ) (z : T.HomFrom Y) (a b : T.ι) :
    T.homRestrict R Y (n + 1) z a ≫ T.d a b = if T.deg b = n then z a ≫ T.d a b else 0 := by
  by_cases hab : T.deg a = T.deg b + 1
  · by_cases hb : T.deg b = n <;> simp [homRestrict_apply, hb, hab]
  · simp [T.d_eq_zero a b hab]

/-- The differential lowers the degree by one. -/
lemma homD_homRestrict_succ (n : ℕ) (z : T.HomFrom Y) :
    T.homD R Y (T.homRestrict R Y (n + 1) z) = T.homRestrict R Y n (T.homD R Y z) := by
  ext b
  rw [homD_apply, homRestrict_apply, homD_apply]
  simp only [homRestrict_succ_apply_comp_d]
  by_cases hb : T.deg b = n <;> simp [hb]

lemma homIdem_homRestrict (n : ℕ) (z : T.HomFrom Y) :
    T.homIdem R Y (T.homRestrict R Y n z) = T.homRestrict R Y n (T.homIdem R Y z) := by
  ext a
  by_cases h : T.deg a = n <;> simp [homIdem_apply, homRestrict_apply, h]

/-- A family of degree `n` that is a boundary is the boundary of a family of degree `n + 1` in
the image of the idempotent. -/
lemma exists_homD_eq_of_homD_eq {n : ℕ} {z v : T.HomFrom Y} (hn : ∀ a, T.deg a ≠ n → z a = 0)
    (hv : T.homD R Y v = z) :
    ∃ w, (∀ a, T.deg a ≠ n + 1 → w a = 0) ∧ T.homIdem R Y w = w ∧ T.homD R Y w = z := by
  refine ⟨T.homRestrict R Y (n + 1) (T.homIdem R Y v),
    fun a ha => homRestrict_apply_of_ne _ ha, ?_, ?_⟩
  · rw [homIdem_homRestrict, homIdem_homIdem]
  · rw [homD_homRestrict_succ, homD_homIdem, hv, homRestrict_eq_self hn]

/-- **Exactness in one degree.** If `homD ∘ h + h ∘ homD` agrees with `homIdem` on the families
of degree `n`, then every cycle of degree `n` in the image of the idempotent is the boundary of
an element of degree `n + 1` of the image. -/
theorem exists_homD_eq_of_degree {n : ℕ} (h : T.HomFrom Y →ₗ[R] T.HomFrom Y)
    (hh : ∀ z, (∀ a, T.deg a ≠ n → z a = 0) →
      T.homD R Y (h z) + h (T.homD R Y z) = T.homIdem R Y z)
    {z : T.HomFrom Y} (hn : ∀ a, T.deg a ≠ n → z a = 0) (hz : T.homIdem R Y z = z)
    (hD : T.homD R Y z = 0) :
    ∃ w, (∀ a, T.deg a ≠ n + 1 → w a = 0) ∧ T.homIdem R Y w = w ∧ T.homD R Y w = z := by
  have key := hh z hn
  rw [hD, map_zero, add_zero, hz] at key
  exact exists_homD_eq_of_homD_eq hn key

end Differential

/-! ### Precomposition -/

section Precomposition

variable {C : Type*} [Category C] [Preadditive C] (R : Type*) [Semiring R] [Linear R C]
variable {T : IdempotentSumComplex C} {X Y Z : C}

/-- Precomposition with a morphism `u : Z ⟶ Y`, from the families of morphisms from `Y` into the
summands of `T` to those from `Z`: the family `z` becomes the family `u ≫ z a`. -/
def homPrecomp (u : Z ⟶ Y) : T.HomFrom Y →ₗ[R] T.HomFrom Z where
  toFun z a := u ≫ z a
  map_add' z w := by
    ext a
    simp only [Pi.add_apply, Preadditive.comp_add]
  map_smul' c z := by
    ext a
    simp only [Pi.smul_apply, Linear.comp_smul, RingHom.id_apply]

variable {R}

lemma homPrecomp_apply (u : Z ⟶ Y) (z : T.HomFrom Y) (a : T.ι) :
    homPrecomp R u z a = u ≫ z a := rfl

/-- Precomposition commutes with the differential. -/
lemma homD_homPrecomp (u : Z ⟶ Y) (z : T.HomFrom Y) :
    T.homD R Z (homPrecomp R u z) = homPrecomp R u (T.homD R Y z) := by
  ext b
  simp only [homD_apply, homPrecomp_apply, Preadditive.comp_sum, Category.assoc]

/-- Precomposition commutes with the idempotent. -/
lemma homIdem_homPrecomp (u : Z ⟶ Y) (z : T.HomFrom Y) :
    T.homIdem R Z (homPrecomp R u z) = homPrecomp R u (T.homIdem R Y z) := by
  ext a
  simp only [homIdem_apply, homPrecomp_apply, Category.assoc]

lemma homPrecomp_homPrecomp (u : X ⟶ Z) (w : Z ⟶ Y) (z : T.HomFrom Y) :
    homPrecomp R u (homPrecomp R w z) = homPrecomp R (u ≫ w) z := by
  ext a
  simp only [homPrecomp_apply, Category.assoc]

@[simp]
lemma homPrecomp_id (z : T.HomFrom Y) : homPrecomp R (𝟙 Y) z = z := by
  ext a
  simp only [homPrecomp_apply, Category.id_comp]

@[simp]
lemma homPrecomp_zero (z : T.HomFrom Y) : homPrecomp R (0 : Z ⟶ Y) z = 0 := by
  ext a
  simp only [homPrecomp_apply, Limits.zero_comp, Pi.zero_apply]

lemma homPrecomp_add (u v : Z ⟶ Y) (z : T.HomFrom Y) :
    homPrecomp R (u + v) z = homPrecomp R u z + homPrecomp R v z := by
  ext a
  simp only [homPrecomp_apply, Preadditive.add_comp, Pi.add_apply]

lemma homPrecomp_smul (c : R) (u : Z ⟶ Y) (z : T.HomFrom Y) :
    homPrecomp R (c • u) z = c • homPrecomp R u z := by
  ext a
  simp only [homPrecomp_apply, Linear.smul_comp, Pi.smul_apply]

lemma homPrecomp_single [DecidableEq T.ι] (u : Z ⟶ Y) (a : T.ι) (x : Y ⟶ T.obj a) :
    homPrecomp R u (Pi.single (M := fun a => Y ⟶ T.obj a) a x) =
      Pi.single (M := fun a => Z ⟶ T.obj a) a (u ≫ x) := by
  ext b
  by_cases h : b = a
  · subst h
    simp only [homPrecomp_apply, Pi.single_eq_same]
  · simp only [homPrecomp_apply, Pi.single_eq_of_ne h, Limits.comp_zero]

/-- Precomposition `homPrecomp`, as a map that is linear in the morphism and in the family, for a
category that is linear over a commutative ring. -/
def homPrecompBilin {R : Type*} [CommRing R] [Linear R C] :
    (Z ⟶ Y) →ₗ[R] T.HomFrom Y →ₗ[R] T.HomFrom Z :=
  LinearMap.mk₂ R (fun u z => homPrecomp R u z) homPrecomp_add homPrecomp_smul
    (fun _ => map_add _) (fun _ _ => map_smul _ _)

lemma homPrecompBilin_apply {R : Type*} [CommRing R] [Linear R C] (u : Z ⟶ Y)
    (z : T.HomFrom Y) : homPrecompBilin (R := R) u z = homPrecomp R u z :=
  rfl

/-! ### Exactness in one degree, and factorizations of the identity -/

variable (R T) in
/-- The complex of morphisms from `Y` into `T` is exact in the degree `n`: every cycle of degree
`n` in the image of the idempotent is the boundary of an element of degree `n + 1` of the
image. -/
def IsExactInDegree (Y : C) (n : ℕ) : Prop :=
  ∀ z : T.HomFrom Y, (∀ a, T.deg a ≠ n → z a = 0) → T.homIdem R Y z = z → T.homD R Y z = 0 →
    ∃ w : T.HomFrom Y, (∀ a, T.deg a ≠ n + 1 → w a = 0) ∧ T.homIdem R Y w = w ∧
      T.homD R Y w = z

/-- In degree `0` the cycle condition in `IsExactInDegree` is automatic. -/
lemma isExactInDegree_zero_iff : T.IsExactInDegree R Y 0 ↔
    ∀ z : T.HomFrom Y, (∀ a, T.deg a ≠ 0 → z a = 0) → T.homIdem R Y z = z →
      ∃ w : T.HomFrom Y, (∀ a, T.deg a ≠ 1 → w a = 0) ∧ T.homIdem R Y w = w ∧
        T.homD R Y w = z :=
  ⟨fun h z hn hz => h z hn hz (homD_eq_zero_of_degree_zero hn), fun h z hn hz _ => h z hn hz⟩

variable (R T) in
/-- The endomorphisms of `Y` that act by zero, by precomposition, on the homology in degree `n`
of the complex of morphisms from `Y` into `T`. The complex is exact in degree `n` if and only if
`𝟙 Y` is one of them (`isExactInDegree_iff_id_mem`). -/
def homologyAnnihilator (Y : C) (n : ℕ) : Submodule R (Y ⟶ Y) where
  carrier := {e | ∀ z : T.HomFrom Y, (∀ a, T.deg a ≠ n → z a = 0) → T.homIdem R Y z = z →
    T.homD R Y z = 0 → ∃ w : T.HomFrom Y, (∀ a, T.deg a ≠ n + 1 → w a = 0) ∧
      T.homIdem R Y w = w ∧ T.homD R Y w = homPrecomp R e z}
  zero_mem' z _ _ _ := ⟨0, fun _ _ => rfl, map_zero _, by rw [map_zero, homPrecomp_zero]⟩
  add_mem' {e f} he hf z hn hz hD := by
    obtain ⟨w, hw, hwi, hwd⟩ := he z hn hz hD
    obtain ⟨w', hw', hwi', hwd'⟩ := hf z hn hz hD
    exact ⟨w + w', fun a ha => by rw [Pi.add_apply, hw a ha, hw' a ha, add_zero],
      by rw [map_add, hwi, hwi'], by rw [map_add, hwd, hwd', homPrecomp_add]⟩
  smul_mem' c e he z hn hz hD := by
    obtain ⟨w, hw, hwi, hwd⟩ := he z hn hz hD
    exact ⟨c • w, fun a ha => by rw [Pi.smul_apply, hw a ha, smul_zero],
      by rw [map_smul, hwi], by rw [map_smul, hwd, homPrecomp_smul]⟩

lemma mem_homologyAnnihilator_iff {n : ℕ} {e : Y ⟶ Y} : e ∈ T.homologyAnnihilator R Y n ↔
    ∀ z : T.HomFrom Y, (∀ a, T.deg a ≠ n → z a = 0) → T.homIdem R Y z = z →
      T.homD R Y z = 0 → ∃ w : T.HomFrom Y, (∀ a, T.deg a ≠ n + 1 → w a = 0) ∧
        T.homIdem R Y w = w ∧ T.homD R Y w = homPrecomp R e z :=
  Iff.rfl

/-- The complex of morphisms from `Y` is exact in degree `n` if and only if the identity of `Y`
acts by zero on its homology in degree `n`. -/
lemma isExactInDegree_iff_id_mem {n : ℕ} :
    T.IsExactInDegree R Y n ↔ 𝟙 Y ∈ T.homologyAnnihilator R Y n := by
  simp only [IsExactInDegree, mem_homologyAnnihilator_iff, homPrecomp_id]

/-- A composite `Y ⟶ Z ⟶ Y` through an object `Z` at which the complex of morphisms is exact in
degree `n` acts by zero on the homology in degree `n` of the complex of morphisms from `Y`. -/
lemma comp_mem_homologyAnnihilator {n : ℕ} (hZ : T.IsExactInDegree R Z n) (v : Y ⟶ Z)
    (u : Z ⟶ Y) : v ≫ u ∈ T.homologyAnnihilator R Y n := by
  intro z hn hz hD
  obtain ⟨w, hw, hwi, hwd⟩ := hZ (homPrecomp R u z)
    (fun a ha => by rw [homPrecomp_apply, hn a ha, Limits.comp_zero])
    (by rw [homIdem_homPrecomp, hz]) (by rw [homD_homPrecomp, hD, map_zero])
  exact ⟨homPrecomp R v w, fun a ha => by rw [homPrecomp_apply, hw a ha, Limits.comp_zero],
    by rw [homIdem_homPrecomp, hwi], by rw [homD_homPrecomp, hwd, homPrecomp_homPrecomp]⟩

/-- **Exactness from a factorization of the identity.** If the identity of `Y` is a linear
combination of composites `Y ⟶ Z i ⟶ Y` through objects `Z i` at which the complex of morphisms
into `T` is exact in degree `n`, then the complex of morphisms from `Y` is exact in degree
`n`. -/
theorem IsExactInDegree.of_sum_comp_eq_id {ι : Type*} {s : Finset ι} {n : ℕ} {Z : ι → C}
    (hZ : ∀ i ∈ s, T.IsExactInDegree R (Z i) n) (c : ι → R) (v : ∀ i, Y ⟶ Z i)
    (u : ∀ i, Z i ⟶ Y) (h : ∑ i ∈ s, c i • (v i ≫ u i) = 𝟙 Y) : T.IsExactInDegree R Y n :=
  isExactInDegree_iff_id_mem.2 (h ▸ Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (comp_mem_homologyAnnihilator (hZ i hi) _ _))

end Precomposition

/-! ### Contracting homotopies -/

section ContractingHomotopy

variable {C : Type*} [Category C] [Preadditive C] (R : Type*) [Semiring R] [Linear R C]
variable (T : IdempotentSumComplex C) (Y : C)

/-- The complex of morphisms from `Y` into `T` has a contracting homotopy: a linear map `h` on
the families of morphisms with `homD ∘ h + h ∘ homD = homIdem`. -/
def HasContractingHomotopy : Prop :=
  ∃ h : T.HomFrom Y →ₗ[R] T.HomFrom Y,
    ∀ z, T.homD R Y (h z) + h (T.homD R Y z) = T.homIdem R Y z

variable {R T Y}

/-- A complex of morphisms with a contracting homotopy is exact in every degree. -/
theorem HasContractingHomotopy.isExactInDegree (h : T.HasContractingHomotopy R Y) (n : ℕ) :
    T.IsExactInDegree R Y n := by
  obtain ⟨h, hh⟩ := h
  exact fun z hn hz hD => exists_homD_eq_of_degree h (fun z _ => hh z) hn hz hD

end ContractingHomotopy

end CategoryTheory.IdempotentSumComplex
