/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-! # The Yoneda product of classes given by cocycles on a projective resolution

Let `R` be a projective resolution of an object `X` of an abelian category, `f : R_k ⟶ X` and
`g : R_n ⟶ Y` two cocycles, and `[f] : Ext X X k` and `[g] : Ext X Y n` their classes
(`ProjectiveResolution.extMk`). This file computes the Yoneda product `[f] * [g] : Ext X Y (k + n)`,
that is `Ext.comp [f] [g]` (first `f`, then `g`), from a lift of `f` to a family of maps
`σ : R_{j + k} ⟶ R_j`: it is the class of `σ ≫ g`, up to a sign that depends on the convention for
the lift. This file does not mention anything specific to KLRW algebras and is a candidate for
Mathlib.

## Signs

In Mathlib the class of `f` is the class of the cochain `f` without a sign, and cochains are
composed without a sign. The family `σ` is then a cocycle of degree `k` of the complex of
endomorphisms of `R` if `d ≫ σ = (-1) ^ k • σ ≫ d`, and for such a lift
`[f] * [g] = [σ ≫ g]` (`extMk_comp_extMk_of_negOnePow`).

A lift that commutes with the differentials, `d ≫ σ = σ ≫ d`, becomes a family of this kind if the
map `σ : R_{j + k} ⟶ R_j` is multiplied by `(-1) ^ (k * j)` for all `j`. This gives
`[f] * [g] = (-1) ^ (k * n) • [σ ≫ g]` (`extMk_comp_extMk`). There is no sign if `k` or `n` is even.

## Main statements

* `CochainComplex.HomComplex.Cocycle.comp`: the composition of two cocycles of degrees `a` and `b`.
* `CategoryTheory.ProjectiveResolution.extMk_comp_extMk_of_negOnePow`: the product, for a lift that
  commutes with the differentials up to the sign `(-1) ^ k`.
* `CategoryTheory.ProjectiveResolution.extMk_comp_extMk`: the product, for a lift that commutes with
  the differentials.
* `CategoryTheory.ProjectiveResolution.extMk_π`: the class of the augmentation is the class of the
  identity.
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex.HomComplex.Cocycle

variable {C : Type*} [Category C] [Preadditive C] {K L M : CochainComplex C ℤ} {a b c : ℤ}

/-- The composition of two cocycles of the complexes of homomorphisms. It is a cocycle, whose degree
is the sum of the two degrees. -/
@[simps!]
def comp (z : Cocycle K L a) (w : Cocycle L M b) (h : a + b = c) : Cocycle K M c :=
  Cocycle.mk (z.1.comp w.1 h) (c + 1) rfl (by
    rw [δ_comp z.1 w.1 h (a + 1) (b + 1) (c + 1) rfl rfl rfl]
    simp)

/-- A cocycle of degree `a` is the same as a morphism to the shift by `a`. This identification takes
the composition of cocycles to the composition of shifted morphisms. -/
lemma equivHomShift_symm_comp (z : Cocycle K L a) (w : Cocycle L M b) (h : b + a = c) :
    equivHomShift.symm (z.comp w ((add_comm a b).trans h)) =
      ShiftedHom.comp (equivHomShift.symm z) (equivHomShift.symm w) h := by
  subst h
  ext p
  simp only [equivHomShift_symm_apply, ShiftedHom.comp, homOf_f, rightShift_coe, comp_coe,
    HomologicalComplex.comp_f, shiftFunctor_map_f', shiftFunctorAdd'_inv_app_f',
    Cochain.rightShift_v _ _ _ _ p p _ (p + (b + a)) rfl,
    Cochain.rightShift_v _ _ _ _ p p _ (p + a) rfl,
    w.1.rightShift_v b 0 (zero_add b) (p + a) (p + a) (add_zero _) (p + (b + a)) (by lia),
    z.1.comp_v w.1 _ p (p + a) (p + (b + a)) rfl (by lia)]
  simp [shiftFunctorObjXIso]

end CochainComplex.HomComplex.Cocycle

namespace CategoryTheory.ProjectiveResolution

open CochainComplex HomComplex Abelian

variable {C : Type*} [Category C] [Abelian C] {X Y : C} (R : ProjectiveResolution X)

section Cocycle

variable {k : ℕ}

/-- **A family of maps `σ : R_{n + k} ⟶ R_n` that commutes with the differentials up to the sign
`(-1) ^ k` is a cocycle of degree `k`** of the complex of endomorphisms of the resolution, seen as a
cochain complex in degrees `≤ 0`. -/
lemma exists_cocycle_v_eq (σ : ∀ m n, n + k = m → (R.complex.X m ⟶ R.complex.X n))
    (hσ : ∀ m n (h : n + k = m), R.complex.d (m + 1) m ≫ σ m n h =
      (k : ℤ).negOnePow • σ (m + 1) (n + 1) (by lia) ≫ R.complex.d (n + 1) n) :
    ∃ z : Cocycle R.cochainComplex R.cochainComplex k, ∀ (p q : ℤ) (m n : ℕ) (h : n + k = m)
      (hp : -m = p) (hq : -n = q), z.1.v p q (by lia) =
        (R.cochainComplexXIso p m hp).hom ≫ σ m n h ≫ (R.cochainComplexXIso q n hq).inv := by
  let z : Cochain R.cochainComplex R.cochainComplex k := .mk fun p q hpq =>
    if hq : q ≤ 0 then (R.cochainComplexXIso p (q.natAbs + k) (by lia)).hom ≫ σ _ q.natAbs rfl ≫
      (R.cochainComplexXIso q q.natAbs (by lia)).inv else 0
  have hz (p q : ℤ) (m n : ℕ) (h : n + k = m) (hp : -m = p) (hq : -n = q) : z.v p q (by lia) =
      (R.cochainComplexXIso p m hp).hom ≫ σ m n h ≫ (R.cochainComplexXIso q n hq).inv := by
    obtain rfl : n = q.natAbs := by lia
    subst h
    exact dite_eq_left (by lia)
  refine ⟨Cocycle.mk z (k + 1) rfl ?_, hz⟩
  ext p q hpq
  by_cases hq : 0 < q
  · exact (isZero_of_isStrictlyLE R.cochainComplex 0 q).eq_of_tgt _ _
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (not_lt.1 hq)
    rw [δ_v _ _ rfl _ p (-n) hpq (-(n + 1 : ℕ)) (p + 1) (by lia) rfl,
      hz p _ (n + k + 1) (n + 1) (by lia) (by lia) rfl, hz _ _ (n + k) n rfl (by lia) rfl,
      R.cochainComplex_d _ _ (n + 1) n rfl rfl,
      R.cochainComplex_d _ _ (n + k + 1) (n + k) (by lia) (by lia)]
    simp [reassoc_of% (hσ (n + k) n rfl), Int.negOnePow_succ, smul_smul]

end Cocycle

/-- The component of degree zero of the quasi-isomorphism from the resolution, seen as a cochain
complex, to `X` in degree zero is the augmentation. -/
lemma π'_f_zero_comp_hom {ε : R.complex.X 0 ⟶ X} (hε : R.π.f 0 = ε) :
    R.π'.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom =
      (R.cochainComplexXIso 0 0 rfl).hom ≫ ε := by
  subst hε
  exact (Iso.eq_comp_inv _).1 (R.π'_f_zero.trans (Category.assoc _ _ _).symm)

variable [HasExt C]

/-- **The Yoneda product in terms of cocycles.** Let `z` be a cocycle of degree `k` of the complex
of endomorphisms of a projective resolution of `X`, and `x` a cocycle of degree `n` with values in
`Y`. The product of the class of `z`, followed by the augmentation, and the class of `x` is the
class of the composition of `z` and `x`. -/
theorem comp_extEquivCohomologyClass_symm {k n c : ℕ}
    (z : Cocycle R.cochainComplex R.cochainComplex k)
    (x : Cocycle R.cochainComplex ((singleFunctor C 0).obj Y) n) (h : k + n = c) :
    (R.extEquivCohomologyClass.symm (.mk (z.postcomp R.π'))).comp
        (R.extEquivCohomologyClass.symm (.mk x)) h =
      R.extEquivCohomologyClass.symm (.mk (z.comp x (by lia))) := by
  have := HasDerivedCategory.standard C
  ext
  simp only [Ext.comp_hom, extEquivCohomologyClass_symm_mk_hom]
  rw [Cocycle.equivHomShift_symm_postcomp, ← ShiftedHom.comp_mk₀ _ 0 rfl, ShiftedHom.map_comp,
    ShiftedHom.map_mk₀, Cocycle.equivHomShift_symm_comp _ _ (by lia), ShiftedHom.map_comp]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
  have hπ : (shiftFunctor (DerivedCategory C) (k : ℤ)).map (DerivedCategory.Q.map R.π') ≫
      (shiftFunctor _ (k : ℤ)).map ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X) ≫
      (shiftFunctor _ (k : ℤ)).map ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X) ≫
      (shiftFunctor _ (k : ℤ)).map (inv (DerivedCategory.Q.map R.π')) = 𝟙 _ := by
    simp
  rw [reassoc_of% hπ, ← NatTrans.naturality, Functor.comp_map]

/-- **The Yoneda product of the classes of two cocycles, for a lift with signs.** Let `f : R_k ⟶ X`
and `g : R_n ⟶ Y` be cocycles on a projective resolution `R` of `X`. Let `σ : R_{j + k} ⟶ R_j` be a
family of maps with `d ≫ σ = (-1) ^ k • σ ≫ d`, that lifts `f`: the composition of
`σ : R_k ⟶ R_0` with the augmentation is `f`. Then the product of the classes of `f` and `g`, in
this order, is the class of `σ ≫ g`. -/
theorem extMk_comp_extMk_of_negOnePow {k n c : ℕ} (f : R.complex.X k ⟶ X)
    (hf : R.complex.d (k + 1) k ≫ f = 0) (g : R.complex.X n ⟶ Y)
    (hg : R.complex.d (n + 1) n ≫ g = 0) (h : k + n = c)
    (σ : ∀ i j, j + k = i → (R.complex.X i ⟶ R.complex.X j))
    (hσ : ∀ i j (h : j + k = i), R.complex.d (i + 1) i ≫ σ i j h =
      (k : ℤ).negOnePow • σ (i + 1) (j + 1) (by lia) ≫ R.complex.d (j + 1) j)
    (hσf : σ k 0 (zero_add k) ≫ R.π.f 0 = f)
    (hσg : R.complex.d (c + 1) c ≫ σ c n (by lia) ≫ g = 0) :
    (R.extMk f (k + 1) rfl hf).comp (R.extMk g (n + 1) rfl hg) h =
      R.extMk (σ c n (by lia) ≫ g) (c + 1) rfl hσg := by
  obtain ⟨z, hz⟩ := R.exists_cocycle_v_eq σ hσ
  obtain ⟨ε, hε⟩ : ∃ ε : R.complex.X 0 ⟶ X, R.π.f 0 = ε := ⟨_, rfl⟩
  obtain rfl : σ k 0 (zero_add k) ≫ ε = f := hε ▸ hσf
  simp only [extMk]
  rw [show Cocycle.toSingleMk ((R.cochainComplexXIso (-k) k rfl).hom ≫ σ k 0 _ ≫ ε) _ _ _ _ =
    z.postcomp R.π' from ?_, comp_extEquivCohomologyClass_symm]
  · congr 2
    ext : 1
    refine (Cochain.toSingleEquiv (neg_add_cancel (c : ℤ))).injective ?_
    simp [Cochain.toSingleEquiv, hz _ _ c n (by lia) rfl rfl,
      Cochain.comp_v (n₁ := k) (n₂ := n) _ _ _ (-c : ℤ) (-n) 0 (by lia) (by lia)]
  · ext : 1
    refine (Cochain.toSingleEquiv (neg_add_cancel (k : ℤ))).injective ?_
    simp [Cochain.toSingleEquiv, hz (-k) 0 k 0 (zero_add k) rfl rfl, R.π'_f_zero_comp_hom hε]

/-- **The Yoneda product of the classes of two cocycles, for a lift that commutes with the
differentials.** Let `f : R_k ⟶ X` and `g : R_n ⟶ Y` be cocycles on a projective resolution `R` of
`X`. Let `σ : R_{j + k} ⟶ R_j` be a family of maps with `d ≫ σ = σ ≫ d`, that lifts `f`: the
composition of `σ : R_k ⟶ R_0` with the augmentation is `f`. Then the product of the classes of `f`
and `g`, in this order, is `(-1) ^ (k * n)` times the class of `σ ≫ g`. -/
theorem extMk_comp_extMk {k n c : ℕ} (f : R.complex.X k ⟶ X)
    (hf : R.complex.d (k + 1) k ≫ f = 0) (g : R.complex.X n ⟶ Y)
    (hg : R.complex.d (n + 1) n ≫ g = 0) (h : k + n = c)
    (σ : ∀ i j, j + k = i → (R.complex.X i ⟶ R.complex.X j))
    (hσ : ∀ i j (h : j + k = i), R.complex.d (i + 1) i ≫ σ i j h =
      σ (i + 1) (j + 1) (by lia) ≫ R.complex.d (j + 1) j)
    (hσf : σ k 0 (zero_add k) ≫ R.π.f 0 = f)
    (hσg : R.complex.d (c + 1) c ≫ σ c n (by lia) ≫ g = 0) :
    (R.extMk f (k + 1) rfl hf).comp (R.extMk g (n + 1) rfl hg) h =
      (k * n : ℤ).negOnePow • R.extMk (σ c n (by lia) ≫ g) (c + 1) rfl hσg := by
  rw [R.extMk_comp_extMk_of_negOnePow f hf g hg h (fun i j h => (k * j : ℤ).negOnePow • σ i j h)
    (fun i j h => ?_) (by simpa using hσf) (by simp [hσg])]
  · obtain hu | hu := Int.units_eq_one_or (k * n : ℤ).negOnePow <;> simp [hu, neg_extMk]
  · rw [Linear.comp_units_smul, Linear.units_smul_comp, hσ, smul_smul, Nat.cast_succ, mul_add,
      mul_one, Int.negOnePow_add, mul_left_comm, Int.units_mul_self, mul_one]

/-- **The class of the augmentation is the class of the identity.** -/
lemma extMk_π : R.extMk (R.π.f 0) 1 rfl R.complex_d_comp_π_f_zero = Ext.mk₀ (𝟙 X) := by
  obtain ⟨g, hg, h⟩ := R.extMk_surjective (Ext.mk₀ (𝟙 X)) 1 rfl
  have h1 := R.extMk_comp_extMk (R.π.f 0) R.complex_d_comp_π_f_zero g hg (zero_add 0)
    (fun i j h => eqToHom (by rw [← h, add_zero])) (fun i j h => by subst h; simp)
    (Category.id_comp _) (by simpa)
  rw [h] at h1
  refine (Ext.comp_mk₀_id _).symm.trans (h1.trans ?_)
  simp [h]

end CategoryTheory.ProjectiveResolution
