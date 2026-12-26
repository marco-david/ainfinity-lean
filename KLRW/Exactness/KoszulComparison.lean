/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.BaseChange
public import KLRW.Exactness.Koszul

/-! # Comparison of a complex of morphisms with a Koszul complex

Let `T` be a complex of formal direct summands of an `R`-linear category and `Y` an object. A
*comparison* of the complex of morphisms from `Y` into `T` with the Koszul complex `K` of the
variables of `MvPolynomial σ R` consists of `R`-linear maps

$$ h : \operatorname{Hom}(Y, T) \to \operatorname{Hom}(Y, T), \qquad
   g : K \to \operatorname{Hom}(Y, T), \qquad p : \operatorname{Hom}(Y, T) \to K, $$

where `g` and `p` are chain maps, `p` maps the degree `n` to the exterior degree `n`, and `h` is
a homotopy from the idempotent to `g ∘ p`: `D h + h D + g p = G`. A cycle of the Koszul complex
without component in exterior degree `0` is a boundary (`MvPolynomial.exists_koszulD_eq`), so the
complex of morphisms is exact in positive degrees.

As for contracting homotopies (`KLRW/Exactness/BaseChange.lean`), a comparison over `R` gives a
comparison over every `S` with a semilinear functor that carries a basis of the families of
morphisms to a basis: the Koszul complex over `R` has the basis of the monomials, which the map
of the coefficients (`MvPolynomial.koszulMap`) carries to the monomials over `S`.

## Main definitions

* `CategoryTheory.IdempotentSumComplex.HasKoszulComparison`: the complex of morphisms from `Y`
  into `T` has a comparison with the Koszul complex of the variables `σ`.

## Main statements

* `CategoryTheory.IdempotentSumComplex.HasKoszulComparison.isExactInDegree_succ`: a complex of
  morphisms with a comparison is exact in positive degrees.
* `CategoryTheory.IdempotentSumComplex.HasKoszulComparison.map`: base change of a comparison.
-/

@[expose] public section

namespace CategoryTheory.IdempotentSumComplex

open MvPolynomial

variable {C : Type*} [Category C] [Preadditive C] {R : Type*} [CommRing R] [Linear R C]
variable {T : IdempotentSumComplex C} {Y : C} {σ : Type*} [LinearOrder σ] [Fintype σ]

variable (R T Y σ) in
/-- **A comparison with a Koszul complex.** The complex of morphisms from `Y` into `T` has a
comparison with the Koszul complex of the variables `σ`: linear maps `h` on the families of
morphisms, `g` from the Koszul complex and `p` to the Koszul complex, such that `g` and `p`
commute with the differentials, `p` maps the families of degree `n` to the exterior degree `n`,
and `homD ∘ h + h ∘ homD + g ∘ p = homIdem`. Nothing is asked of `p ∘ g`, so this shows exactness
in positive degrees but does not compute the homology in degree `0`. -/
def HasKoszulComparison : Prop :=
  ∃ (h : T.HomFrom Y →ₗ[R] T.HomFrom Y) (g : (Finset σ → MvPolynomial σ R) →ₗ[R] T.HomFrom Y)
    (p : T.HomFrom Y →ₗ[R] (Finset σ → MvPolynomial σ R)),
    (∀ z, T.homD R Y (h z) + h (T.homD R Y z) + g (p z) = T.homIdem R Y z) ∧
    (∀ z, p (T.homD R Y z) = koszulD (p z)) ∧ (∀ x, T.homD R Y (g x) = g (koszulD x)) ∧
    ∀ (n : ℕ) (J : Finset σ), J.card ≠ n → ∀ z, p (T.homRestrict R Y n z) J = 0

/-- **Exactness from a comparison with a Koszul complex.** A complex of morphisms with a
comparison with a Koszul complex is exact in positive degrees. -/
theorem HasKoszulComparison.isExactInDegree_succ (h : T.HasKoszulComparison R Y σ) (n : ℕ) :
    T.IsExactInDegree R Y (n + 1) := by
  obtain ⟨h, g, p, hK, hp, hg, hdeg⟩ := h
  intro z hn hz hD
  have key := hK z
  rw [hD, map_zero, add_zero, hz] at key
  have hp0 : p z ∅ = 0 := by
    rw [← homRestrict_eq_self (R := R) hn]
    exact hdeg (n + 1) ∅ (by simp) z
  obtain ⟨y, hy⟩ := exists_koszulD_eq _ (by rw [← hp, hD, map_zero]) hp0
  exact exists_homD_eq_of_homD_eq (v := h z + g y) hn (by rw [map_add, hg, hy, key])

variable {D : Type*} [Category D] [Preadditive D] {S : Type*} [CommRing S] [Linear S D]
variable {f : R →+* S} {F : C ⥤ D} [F.Additive]
variable {hF : ∀ {X Y : C} (c : R) (g : X ⟶ Y), F.map (c • g) = f c • F.map g}

/-- **Base change of a comparison with a Koszul complex.** If the map of families carries a
basis to a basis, a comparison of the complex of morphisms from `Y` into `T` with a Koszul
complex gives a comparison of the complex of morphisms from `F.obj Y` into `T.map F` with the
Koszul complex of the same variables. -/
theorem HasKoszulComparison.map {ι : Type*} (b : Module.Basis ι R (T.HomFrom Y))
    (b' : Module.Basis ι S ((T.map F).HomFrom (F.obj Y)))
    (hb : ∀ i, homMap f F hF T Y (b i) = b' i) (h : T.HasKoszulComparison R Y σ) :
    (T.map F).HasKoszulComparison S (F.obj Y) σ := by
  classical
  obtain ⟨h, g, p, hK, hp, hg, hdeg⟩ := h
  obtain ⟨h', hh'⟩ := b.exists_linearMap_apply_eq b' hb h (homMap f F hF T Y)
  obtain ⟨p', hp'⟩ := b.exists_linearMap_apply_eq b' hb p (koszulMap f)
  obtain ⟨g', hg'⟩ := (Pi.basis fun _ : Finset σ => basisMonomials σ R).exists_linearMap_apply_eq
    (Pi.basis fun _ : Finset σ => basisMonomials σ S) (koszulMap_basis f) g (homMap f F hF T Y)
  have hbK := koszulMap_basis (σ := σ) f
  refine ⟨h', g', p',
    b.linearMap_apply_eq_of_apply_eq b' hb ((T.map F).homD S _ ∘ₗ h' +
      h' ∘ₗ (T.map F).homD S _ + g' ∘ₗ p') ((T.map F).homIdem S _) fun x => ?_,
    b.linearMap_apply_eq_of_apply_eq b' hb (p' ∘ₗ (T.map F).homD S _)
      (koszulD.restrictScalars S ∘ₗ p') fun x => ?_,
    Module.Basis.linearMap_apply_eq_of_apply_eq _ _ hbK ((T.map F).homD S _ ∘ₗ g')
      (g' ∘ₗ koszulD.restrictScalars S) fun x => ?_,
    fun n J hJ => b.linearMap_apply_eq_of_apply_eq b' hb
      (LinearMap.proj J ∘ₗ p' ∘ₗ (T.map F).homRestrict S _ n) 0 fun x => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, hh', hp', hg', homD_homMap,
      homIdem_homMap, ← map_add, hK]
  · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, homD_homMap, hp', hp,
      koszulD_koszulMap]
  · simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hg', homD_homMap, hg,
      koszulD_koszulMap]
  · simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply,
      homRestrict_homMap, hp', koszulMap_apply, hdeg n J hJ x, map_zero]

end CategoryTheory.IdempotentSumComplex
