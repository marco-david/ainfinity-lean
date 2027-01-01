/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.IdempotentSumComplex

/-! # Chain maps between complexes of formal direct summands, and their cones

A chain map of degree zero between two complexes of formal direct summands
(`CategoryTheory.IdempotentSumComplex`) is a matrix of morphisms that commutes with the
differentials. Its cone has the summands of the target, and those of the source one degree higher.

**Signs.** Usually the cone of `φ : L → R` has the differential `-d + φ` on the summands of `L`.
Here it is `d ± φ`, with the sign `(-1) ^ deg c` on a summand `c` of `L`. The two cones are
isomorphic by the change of basis with these signs. The choice here has two advantages: the cone
contains `L` and not only `L` with the opposite differential, and the product of a complex with a
cone is the cone of a product, without a change of basis (`KLRW/Placement/ProductChainMap.lean`).

## Main definitions

* `CategoryTheory.IdempotentSumComplex.ChainMap`: a chain map, as a matrix of components.
* `CategoryTheory.IdempotentSumComplex.ChainMap.cone`: its cone.
-/

@[expose] public section

namespace CategoryTheory.IdempotentSumComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- A **chain map** of degree zero between two complexes of formal direct summands, as a matrix. -/
structure ChainMap (L R : IdempotentSumComplex C) where
  /-- The component from a summand of `L` to a summand of `R`. -/
  app : ∀ c b, L.obj c ⟶ R.obj b
  /-- The chain map has degree zero. -/
  app_eq_zero : ∀ c b, L.deg c ≠ R.deg b → app c b = 0
  /-- The components are compatible with the idempotents of `L`. -/
  idem_comp_app : ∀ c b, L.idem c ≫ app c b = app c b
  /-- The components are compatible with the idempotents of `R`. -/
  app_comp_idem : ∀ c b, app c b ≫ R.idem b = app c b
  /-- The chain map commutes with the differentials. -/
  sum_app_comp_d : ∀ c b, ∑ b', app c b' ≫ R.d b' b = ∑ c', L.d c c' ≫ app c' b

namespace ChainMap

variable {L R : IdempotentSumComplex C} (φ : ChainMap L R)

/-- The components of the differential of the cone. -/
def coneD : ∀ a b : R.ι ⊕ L.ι, (Sum.elim R.obj L.obj a : C) ⟶ Sum.elim R.obj L.obj b
  | .inl b, .inl b' => R.d b b'
  | .inl _, .inr _ => 0
  | .inr c, .inl b => (-1 : ℤ) ^ L.deg c • φ.app c b
  | .inr c, .inr c' => L.d c c'

/-- The part of the square of the differential of the cone from `L` to `R` is zero. -/
lemma sum_d_comp_smul_app_add (c : L.ι) (b : R.ι) :
    ∑ b', ((-1 : ℤ) ^ L.deg c • φ.app c b') ≫ R.d b' b +
      ∑ c', L.d c c' ≫ ((-1 : ℤ) ^ L.deg c' • φ.app c' b) = 0 := by
  have h (c' : L.ι) : L.d c c' ≫ ((-1 : ℤ) ^ L.deg c' • φ.app c' b) =
      -((-1 : ℤ) ^ L.deg c • L.d c c' ≫ φ.app c' b) := by
    by_cases hc : L.deg c = L.deg c' + 1
    · rw [hc, pow_succ, mul_neg_one, neg_smul, neg_neg, Preadditive.comp_zsmul]
    · rw [L.d_eq_zero c c' hc, Limits.zero_comp, Limits.zero_comp, smul_zero, neg_zero]
  simp only [h, Preadditive.zsmul_comp, Finset.sum_neg_distrib, ← Finset.smul_sum,
    φ.sum_app_comp_d, add_neg_cancel]

/-- The differential of the cone lowers the degree by one. -/
lemma coneD_eq_zero : ∀ a b : R.ι ⊕ L.ι, Sum.elim R.deg (fun c => L.deg c + 1) a ≠
    Sum.elim R.deg (fun c => L.deg c + 1) b + 1 → φ.coneD a b = 0
  | .inl b, .inl b', h => R.d_eq_zero b b' h
  | .inl _, .inr _, _ => rfl
  | .inr c, .inl b, h => by
    rw [coneD, φ.app_eq_zero c b fun h' => h (congrArg (· + 1) h')]
    exact zsmul_zero _
  | .inr c, .inr c', h => L.d_eq_zero c c' fun h' => h (congrArg (· + 1) h')

/-- The differential of the cone squares to zero. -/
lemma sum_coneD_comp_coneD : ∀ a c : R.ι ⊕ L.ι, ∑ b, φ.coneD a b ≫ φ.coneD b c = 0
  | .inl b, .inl b' => (Fintype.sum_sum_type _).trans <|
    (add_eq_left.2 (Finset.sum_eq_zero fun _ _ => Limits.zero_comp)).trans (R.sum_d_comp_d b b')
  | .inl _, .inr _ => (Fintype.sum_sum_type _).trans <|
    (add_eq_left.2 (Finset.sum_eq_zero fun _ _ => Limits.zero_comp)).trans
      (Finset.sum_eq_zero fun _ _ => Limits.comp_zero)
  | .inr c, .inl b => (Fintype.sum_sum_type _).trans (φ.sum_d_comp_smul_app_add c b)
  | .inr c, .inr c' => (Fintype.sum_sum_type _).trans <|
    (add_eq_right.2 (Finset.sum_eq_zero fun _ _ => Limits.comp_zero)).trans (L.sum_d_comp_d c c')

/-- The **cone** of a chain map `φ` from `L` to `R`: the summands of `R`, and those of `L` one
degree higher. The differential is that of `R` on the summands of `R`, and that of `L` plus
`(-1) ^ deg c • φ` on the summand `c` of `L`. -/
@[simps ι deg obj idem d]
def cone : IdempotentSumComplex C where
  ι := R.ι ⊕ L.ι
  deg := Sum.elim R.deg fun c => L.deg c + 1
  obj := Sum.elim R.obj L.obj
  idem := Sum.rec R.idem L.idem
  idem_idem := Sum.rec R.idem_idem L.idem_idem
  d := φ.coneD
  d_eq_zero := φ.coneD_eq_zero
  idem_comp_d
    | .inl b, .inl b' => R.idem_comp_d b b'
    | .inl _, .inr _ => Limits.comp_zero
    | .inr c, .inl b => (Preadditive.comp_zsmul _ _ _).trans (congrArg _ (φ.idem_comp_app c b))
    | .inr c, .inr c' => L.idem_comp_d c c'
  d_comp_idem
    | .inl b, .inl b' => R.d_comp_idem b b'
    | .inl _, .inr _ => Limits.zero_comp
    | .inr c, .inl b => (Preadditive.zsmul_comp _ _ _).trans (congrArg _ (φ.app_comp_idem c b))
    | .inr c, .inr c' => L.d_comp_idem c c'
  sum_d_comp_d := φ.sum_coneD_comp_coneD

/-- The identity chain map. Its components are the idempotents. -/
def id [DecidableEq L.ι] : ChainMap L L where
  app a b := if h : a = b then L.idem a ≫ eqToHom (congrArg L.obj h) else 0
  app_eq_zero a b h := dite_eq_right fun h' => h (congrArg L.deg h')
  idem_comp_app a b := by
    split_ifs
    · rw [← Category.assoc, L.idem_idem]
    · exact Limits.comp_zero
  app_comp_idem a b := by
    split_ifs with h
    · subst h
      simp [L.idem_idem]
    · exact Limits.zero_comp
  sum_app_comp_d a b := by
    simp only [dite_comp, comp_dite, Limits.zero_comp, Limits.comp_zero]
    rw [Finset.sum_dite_eq, Finset.sum_dite_eq']
    simp [L.idem_comp_d, L.d_comp_idem]

end ChainMap

end CategoryTheory.IdempotentSumComplex
