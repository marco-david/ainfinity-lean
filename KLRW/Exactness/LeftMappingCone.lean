/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.BlockEmbedding
public import KLRW.Exactness.BlockRetract
public import KLRW.Exactness.MappingCone

/-! # Chain maps and cones as matrices that act on tuples

A chain map `φ` between two complexes of formal direct summands over the KLRW category
(`CategoryTheory.IdempotentSumComplex.ChainMap`) acts on tuples by right multiplication with the
matrix of its reflected components (`KLRW.leftApp`), as the differential does. The differential of
the cone of `φ` is a block matrix of the two differentials and `± φ`.

## Main definitions

* `KLRW.leftApp`: the matrix of a chain map.
* `KLRW.coneRank`: a rank function for which the differential of a cone is triangular.

## Main statements

* `KLRW.isBlockRetract_of_chainMap`: two chain maps `f` and `g` with `f ≫ g = 1` are the matrices
  of a retract.
* `KLRW.isTriangular_coneRank`: the differential of a cone is triangular.
-/

@[expose] public section

namespace KLRW

open CategoryTheory IdempotentSumComplex

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {L R : IdempotentSumComplex (KLRWCat θ P)}

/-! ### The matrix of a chain map -/

section LeftApp

variable (φ : ChainMap L R)

/-- The reflection of the component of a chain map from the summand `c` to the summand `b`. Right
multiplication by it maps `A ĝ_c` to `A ĝ_b`. -/
noncomputable def leftApp (c : L.ι) (b : R.ι) : KLRWAlg θ P :=
  (KLRWAlg.flip θ (φ.app c b).val).unop

/-- The reflection of a composition is the product of the reflections, in the same order. -/
lemma unop_flip_comp {X Y Z : KLRWCat θ P} (x : X ⟶ Y) (y : Y ⟶ Z) :
    (KLRWAlg.flip θ (x ≫ y).val).unop =
      (KLRWAlg.flip θ x.val).unop * (KLRWAlg.flip θ y.val).unop := by
  rw [KLRWCat.comp_val, map_mul, MulOpposite.unop_mul]

lemma leftApp_eq_zero {c : L.ι} {b : R.ι} (h : L.deg c ≠ R.deg b) : leftApp φ c b = 0 := by
  rw [leftApp, φ.app_eq_zero c b h, KLRWCat.zero_val, map_zero, MulOpposite.unop_zero]

lemma leftIdem_mul_leftApp (c : L.ι) (b : R.ι) : leftIdem L c * leftApp φ c b = leftApp φ c b := by
  rw [leftIdem, leftApp, ← unop_flip_comp, φ.idem_comp_app]

lemma leftApp_mul_leftIdem (c : L.ι) (b : R.ι) : leftApp φ c b * leftIdem R b = leftApp φ c b := by
  rw [leftIdem, leftApp, ← unop_flip_comp, φ.app_comp_idem]

/-- The matrix of a chain map commutes with the differentials. -/
lemma sum_leftApp_mul_leftComponent (c : L.ι) (b : R.ι) :
    ∑ b', leftApp φ c b' * leftComponent R b' b = ∑ c', leftComponent L c c' * leftApp φ c' b := by
  simp only [leftApp, leftComponent, ← unop_flip_comp]
  have h := congrArg (fun x => (KLRWAlg.flip θ x.val).unop) (φ.sum_app_comp_d c b)
  simpa only [KLRWCat.sum_val, map_sum, Finset.unop_sum] using h

/-- The matrix of the identity chain map. -/
@[simp] lemma leftApp_id [DecidableEq L.ι] (a b : L.ι) :
    leftApp (ChainMap.id (L := L)) a b = if a = b then leftIdem L a else 0 := by
  rw [leftApp]
  dsimp only [ChainMap.id]
  split_ifs with h
  · subst h
    rw [eqToHom_refl, Category.comp_id, leftIdem]
  · rw [KLRWCat.zero_val, map_zero, MulOpposite.unop_zero]

end LeftApp

/-- **A retract from two chain maps.** If the composition of `f : M → T` and `g : T → M` is the
identity, then their matrices make `M` a retract of `T`. -/
lemma isBlockRetract_of_chainMap {M T : IdempotentSumComplex (KLRWCat θ P)} (f : ChainMap M T)
    (g : ChainMap T M) {rank : M.ι → ℕ} {hi : ℕ} (hall : ∀ a, rank a < hi)
    (h : ∀ a, ∑ b, leftApp f a b * leftApp g b a = leftIdem M a)
    (h' : ∀ a c, a ≠ c → ∑ b, leftApp f a b * leftApp g b c = 0) :
    IsBlockRetract M T rank 0 hi 0 (leftApp f) (leftApp g) where
  le_deg _ _ _ := Nat.zero_le _
  inclusion_mul_leftIdem := leftApp_mul_leftIdem f
  retraction_mul_leftIdem := leftApp_mul_leftIdem g
  inclusion_eq_zero a b hab := leftApp_eq_zero f fun e =>
    hab ⟨⟨Nat.zero_le _, hall a⟩, by rw [e, Nat.zero_add]⟩
  retraction_eq_zero b a hab := leftApp_eq_zero g fun e =>
    hab ⟨⟨Nat.zero_le _, hall a⟩, by rw [e, Nat.zero_add]⟩
  inclusion_comm a _ _ := sum_leftApp_mul_leftComponent f a
  retraction_comm b c _ _ := sum_leftApp_mul_leftComponent g b c
  sum_mul_self a _ _ := h a
  sum_mul_of_ne a c _ _ := h' a c

/-! ### The cone -/

section Cone

variable (φ : ChainMap L R)

/-- A sum over the summands of the cone is a sum over those of `R` and one over those of `L`. -/
lemma sum_cone {A : Type*} [AddCommMonoid A] (x : φ.cone.ι → A) :
    ∑ a, x a = ∑ b : R.ι, x (.inl b) + ∑ c : L.ι, x (.inr c) := Fintype.sum_sum_type x

@[simp] lemma leftIdem_cone_inl (b : R.ι) : leftIdem φ.cone (.inl b) = leftIdem R b := rfl

@[simp] lemma leftIdem_cone_inr (c : L.ι) : leftIdem φ.cone (.inr c) = leftIdem L c := rfl

@[simp] lemma leftComponent_cone_inl_inl (b b' : R.ι) :
    leftComponent φ.cone (.inl b) (.inl b') = leftComponent R b b' := rfl

@[simp] lemma leftComponent_cone_inr_inr (c c' : L.ι) :
    leftComponent φ.cone (.inr c) (.inr c') = leftComponent L c c' := rfl

@[simp] lemma leftComponent_cone_inl_inr (b : R.ι) (c : L.ι) :
    leftComponent φ.cone (.inl b) (.inr c) = 0 := by
  change (KLRWAlg.flip θ 0).unop = 0
  rw [map_zero, MulOpposite.unop_zero]

@[simp] lemma leftComponent_cone_inr_inl (c : L.ι) (b : R.ι) :
    leftComponent φ.cone (.inr c) (.inl b) = (-1 : ℤ) ^ L.deg c • leftApp φ c b := by
  change (KLRWAlg.flip θ ((-1 : ℤ) ^ L.deg c • (φ.app c b).val)).unop = _
  rw [map_zsmul, MulOpposite.unop_smul, leftApp]

/-- A rank function on the summands of the cone: the degree on those of `R`, and the degree plus `H`
on those of `L`. -/
def coneRank (L R : IdempotentSumComplex (KLRWCat θ P)) (H : ℕ) : R.ι ⊕ L.ι → ℕ :=
  Sum.elim R.deg fun c => H + L.deg c

variable {H : ℕ}

/-- **The differential of a cone is triangular**, if `H` is larger than the degrees of `R`. -/
lemma isTriangular_coneRank (hR : ∀ b, R.deg b < H) : IsTriangular φ.cone (coneRank L R H)
  | .inl b, .inl b', h => by
    have : R.deg b ≤ R.deg b' := h
    exact leftComponent_eq_zero R (by omega)
  | .inl b, .inr c, _ => leftComponent_cone_inl_inr φ b c
  | .inr c, .inl b, h => by
    have : H + L.deg c ≤ R.deg b := h
    have := hR b
    omega
  | .inr c, .inr c', h => by
    have : H + L.deg c ≤ H + L.deg c' := h
    exact leftComponent_eq_zero L (by omega)

/-- The summands of `R` are the block of the cone on the interval `[0, H)`. -/
lemma coneRank_mem_iff_inl (hR : ∀ b, R.deg b < H) (a : R.ι ⊕ L.ι) :
    0 ≤ coneRank L R H a ∧ coneRank L R H a < H ↔ a ∈ Set.range (Sum.inl : R.ι → R.ι ⊕ L.ι) := by
  cases a <;> simp [coneRank, hR]

/-- The summands of `L` are the block of the cone on the interval `[H, 2 * H)`. -/
lemma coneRank_mem_iff_inr (hR : ∀ b, R.deg b < H) (hL : ∀ c, L.deg c < H) (a : R.ι ⊕ L.ι) :
    H ≤ coneRank L R H a ∧ coneRank L R H a < 2 * H ↔
      a ∈ Set.range (Sum.inr : L.ι → R.ι ⊕ L.ι) := by
  cases a with
  | inl b => simpa [coneRank] using fun h => absurd (hR b) (not_lt.2 h)
  | inr c => simpa [coneRank, two_mul] using hL c

end Cone

end KLRW
