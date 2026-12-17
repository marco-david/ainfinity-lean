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
a homotopy from the idempotent to `g ∘ p`: `D h + h D + g p = G`. The Koszul complex is exact
away from the constants (`MvPolynomial.exists_koszulD_eq`), so the complex of morphisms is exact
in positive degrees.

As for contracting homotopies (`KLRW/Exactness/BaseChange.lean`), a comparison over `R` gives a
comparison over every `S` with a semilinear functor that carries a basis of the families of
morphisms to a basis: the Koszul complex over `R` has the basis of the monomials, which the map
of the coefficients carries to the monomials over `S`.

## Main definitions

* `MvPolynomial.koszulMap`: the semilinear map of Koszul complexes induced by a ring
  homomorphism of the coefficients.
* `CategoryTheory.IdempotentSumComplex.HasKoszulComparison`: the complex of morphisms from `Y`
  into `T` has a comparison with the Koszul complex of the variables `σ`.

## Main statements

* `CategoryTheory.IdempotentSumComplex.HasKoszulComparison.isExactInDegree_succ`: a complex of
  morphisms with a comparison is exact in positive degrees.
* `CategoryTheory.IdempotentSumComplex.HasKoszulComparison.map`: base change of a comparison.
-/

@[expose] public section

namespace MvPolynomial

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- The map of the Koszul complexes of the variables `σ` induced by a ring homomorphism `f` of
the coefficients: `MvPolynomial.map f` in each component. It is semilinear over `f`. -/
noncomputable def koszulMap :
    (Finset σ → MvPolynomial σ R) →ₛₗ[f] (Finset σ → MvPolynomial σ S) where
  toFun x J := map f (x J)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c x := funext fun J => by
    simp only [Pi.smul_apply, smul_eq_C_mul, map_mul, map_C]

lemma koszulMap_apply (x : Finset σ → MvPolynomial σ R) (J : Finset σ) :
    koszulMap f x J = map f (x J) := rfl

/-- The map of the coefficients carries the monomials to the monomials. -/
lemma koszulMap_basis [DecidableEq σ] [Fintype σ] (i : Σ _ : Finset σ, σ →₀ ℕ) :
    koszulMap f (Pi.basis (fun _ : Finset σ => basisMonomials σ R) i) =
      Pi.basis (fun _ : Finset σ => basisMonomials σ S) i := by
  funext J
  rw [koszulMap_apply, Pi.basis_apply, Pi.basis_apply, Pi.single_apply, Pi.single_apply]
  split_ifs
  · rw [coe_basisMonomials, coe_basisMonomials, map_monomial, map_one]
  · rw [map_zero]

/-- The map of the coefficients commutes with the Koszul differentials. -/
lemma koszulD_koszulMap [LinearOrder σ] [Fintype σ] (x : Finset σ → MvPolynomial σ R) :
    koszulD (koszulMap f x) = koszulMap f (koszulD x) := by
  funext J
  simp only [koszulD_apply, koszulMap_apply, map_sum, map_zsmul, map_mul, map_X]

end MvPolynomial

namespace CategoryTheory.IdempotentSumComplex

open MvPolynomial

variable {C : Type*} [Category C] [Preadditive C] {R : Type*} [CommRing R] [Linear R C]
variable {T : IdempotentSumComplex C} {Y : C} {σ : Type*} [LinearOrder σ] [Fintype σ]

variable (R T Y σ) in
/-- **A comparison with a Koszul complex.** The complex of morphisms from `Y` into `T` has a
comparison with the Koszul complex of the variables `σ`: linear maps `h` on the families of
morphisms, `g` from the Koszul complex and `p` to the Koszul complex, such that `g` and `p`
commute with the differentials, `p` maps the families of degree `n` to the exterior degree `n`,
and `homD ∘ h + h ∘ homD + g ∘ p = homIdem`. -/
def HasKoszulComparison : Prop :=
  ∃ (h : T.HomFrom Y →ₗ[R] T.HomFrom Y) (g : (Finset σ → MvPolynomial σ R) →ₗ[R] T.HomFrom Y)
    (p : T.HomFrom Y →ₗ[R] (Finset σ → MvPolynomial σ R)),
    (∀ z, T.homD R Y (h z) + h (T.homD R Y z) + g (p z) = T.homIdem R Y z) ∧
    (∀ z, p (T.homD R Y z) = koszulD (p z)) ∧ (∀ x, T.homD R Y (g x) = g (koszulD x)) ∧
    ∀ (n : ℕ) (J : Finset σ), J.card ≠ n → ∀ z, p (T.homRestrict R Y n z) J = 0

/-- **Exactness from a comparison with a Koszul complex.** A complex of morphisms with a
comparison with a Koszul complex is exact in positive degrees: a cycle `z` of degree `n + 1` in
the image of the idempotent has `p z` a cycle of the Koszul complex without constant part, so
`p z = d y`, and `z = D (h z + g y)`. -/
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
  have hw : T.homD R Y (h z + g y) = z := by rw [map_add, hg, hy, key]
  refine ⟨T.homRestrict R Y (n + 1 + 1) (T.homIdem R Y (h z + g y)),
    fun a ha => homRestrict_apply_of_ne _ ha, ?_, ?_⟩
  · rw [homIdem_homRestrict, homIdem_homIdem]
  · rw [homD_homRestrict_succ, homD_homIdem, hw, homRestrict_eq_self hn]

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
  have hK' : (T.map F).homD S _ ∘ₗ h' + h' ∘ₗ (T.map F).homD S _ + g' ∘ₗ p' =
      (T.map F).homIdem S _ := b.linearMap_ext_of_apply_eq b' hb fun x => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, hh', hp', hg', homD_homMap,
      homIdem_homMap, ← map_add, hK]
  have hp'' : p' ∘ₗ (T.map F).homD S _ = koszulD.restrictScalars S ∘ₗ p' :=
    b.linearMap_ext_of_apply_eq b' hb fun x => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, homD_homMap, hp', hp,
        koszulD_koszulMap]
  have hg'' : (T.map F).homD S _ ∘ₗ g' = g' ∘ₗ koszulD.restrictScalars S :=
    (Pi.basis fun _ : Finset σ => basisMonomials σ R).linearMap_ext_of_apply_eq _
      (koszulMap_basis f) fun x => by
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hg', homD_homMap, hg,
          koszulD_koszulMap]
  refine ⟨h', g', p', fun z => LinearMap.congr_fun hK' z, fun z => LinearMap.congr_fun hp'' z,
    fun x => LinearMap.congr_fun hg'' x, fun n J hJ z => ?_⟩
  have key : LinearMap.proj J ∘ₗ p' ∘ₗ (T.map F).homRestrict S _ n = 0 :=
    b.linearMap_ext_of_apply_eq b' hb fun x => by
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply,
        homRestrict_homMap, hp', koszulMap_apply, hdeg n J hJ x, map_zero]
  exact LinearMap.congr_fun key z

end CategoryTheory.IdempotentSumComplex
