/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.SlOmega1.Model.Contraction

/-! # The reduced functions of the commutative model and the Koszul complex

Let `f` be an edge, and `emb : σ ↪o E` an order embedding onto the other edges. The functions of
the commutative model of `KLRW/SlOmega1/Model.lean` that are reduced for `f` correspond to the
functions on `Finset σ`, and on them the differential is the Koszul differential of the elements
`a (emb k)`.

## Main definitions

* `Model.koszulRestrict emb`, `Model.koszulExtend emb f`: the passage between the two.

## Main statements

* `Model.koszulExtend_koszulRestrict`, `Model.koszulRestrict_koszulExtend`: they are inverse to
  each other.
* `Model.koszulRestrict_diff`, `Model.diff_koszulExtend`: the differential.
-/

@[expose] public section

namespace KLRW.SlOmega1.Model

open MvPolynomial (koszulSign koszulSign_map)

variable {R : Type*} [CommRing R] {E : Type*} [LinearOrder E] [Fintype E]

variable {σ : Type*} [LinearOrder σ] [Fintype σ] (emb : σ ↪o E)

/-! ## The restriction -/

section Restrict

omit [Fintype E] [Fintype σ]

/-- The restriction of a function on the pairs to the sets of edges in the image of `emb`:
`J ↦ x (emb J, 0)`. -/
def koszulRestrict : (Finset E × ℕ → R) →ₗ[R] (Finset σ → R) :=
  LinearMap.funLeft R R fun J => (J.map emb.toEmbedding, 0)

lemma koszulRestrict_apply (x : Finset E × ℕ → R) (J : Finset σ) :
    koszulRestrict emb x J = x (J.map emb.toEmbedding, 0) :=
  rfl

variable {emb} in
/-- The restriction of a function of degree `k` vanishes at the sets with another number of
elements. -/
lemma koszulRestrict_apply_eq_zero_of_isConcentrated {k : ℕ} {x : Finset E × ℕ → R}
    (hx : IsConcentrated k x) {J : Finset σ} (hJ : J.card ≠ k) :
    koszulRestrict emb x J = 0 :=
  hx _ (by simpa using hJ)

end Restrict

/-! ## The extension -/

section Extend

omit [Fintype E]

/-- The extension of a function on the sets of the edges in the image of `emb` to the pairs, by
zero outside the pairs `(J, 0)` with `f ∉ J`. -/
def koszulExtend (f : E) : (Finset σ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun y p := if p.2 = 0 ∧ f ∉ p.1 then y (Finset.univ.filter fun k => emb k ∈ p.1) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma koszulExtend_apply (f : E) (y : Finset σ → R) (p : Finset E × ℕ) :
    koszulExtend emb f y p =
      if p.2 = 0 ∧ f ∉ p.1 then y (Finset.univ.filter fun k => emb k ∈ p.1) else 0 :=
  rfl

variable {emb} {f : E}

lemma isReduced_koszulExtend (f : E) (y : Finset σ → R) : IsReduced f (koszulExtend emb f y) :=
  fun _ hp => ite_eq_right hp

lemma koszulRestrict_koszulExtend (hf : ∀ k, emb k ≠ f) (y : Finset σ → R) :
    koszulRestrict emb (koszulExtend emb f y) = y := by
  funext J
  simp [koszulRestrict_apply, koszulExtend_apply, hf]

lemma map_filter_mem_eq (hemb : ∀ e, e ≠ f → e ∈ Set.range emb) {J : Finset E} (hJ : f ∉ J) :
    (Finset.univ.filter fun k => emb k ∈ J).map emb.toEmbedding = J := by
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk, h⟩ => h ▸ hk, fun he => ?_⟩
  obtain ⟨k, rfl⟩ := hemb e fun h => hJ (h ▸ he)
  exact ⟨k, he, rfl⟩

/-- A reduced function is the extension of its restriction, if `emb` reaches all edges other
than `f`. -/
theorem koszulExtend_koszulRestrict (hemb : ∀ e, e ≠ f → e ∈ Set.range emb)
    {x : Finset E × ℕ → R} (hx : IsReduced f x) :
    koszulExtend emb f (koszulRestrict emb x) = x := by
  funext p
  rw [koszulExtend_apply]
  split_ifs with h
  · rw [koszulRestrict_apply, map_filter_mem_eq hemb h.2, ← h.1]
  · exact (hx p h).symm

end Extend

/-! ## The differential on the reduced functions -/

variable {emb} {f : E}

/-- On the reduced functions the differential of the model is the Koszul differential of the
elements `a (emb k)`. -/
theorem koszulRestrict_diff (a b c : E → R) (hf : ∀ k, emb k ≠ f)
    (hemb : ∀ e, e ≠ f → e ∈ Set.range emb) {x : Finset E × ℕ → R} (hx : IsReduced f x)
    (J : Finset σ) :
    koszulRestrict emb (diff a b c x) J =
      ∑ k ∈ Jᶜ, koszulSign k J • (a (emb k) * koszulRestrict emb x (insert k J)) := by
  have hsub : Jᶜ.map emb.toEmbedding ⊆ (J.map emb.toEmbedding)ᶜ := fun e he => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 he
    simpa using hk
  rw [koszulRestrict_apply, diff_apply_of_isReduced a b c hx, ← Finset.sum_subset hsub,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [koszulRestrict_apply, Finset.map_insert]
    exact congrArg (· • _) (koszulSign_map emb k J)
  · intro e he he'
    obtain rfl : e = f := by_contra fun h => by
      obtain ⟨k, rfl⟩ := hemb e h
      simp_all
    rw [hx _ fun h => h.2 (Finset.mem_insert_self _ _), mul_zero, smul_zero]

/-- The differential of the model of an extension is the extension of the Koszul differential of
the elements `a (emb k)`. -/
theorem diff_koszulExtend (a b c : E → R) (hf : ∀ k, emb k ≠ f)
    (hemb : ∀ e, e ≠ f → e ∈ Set.range emb) (y : Finset σ → R) :
    diff a b c (koszulExtend emb f y) =
      koszulExtend emb f fun J => ∑ k ∈ Jᶜ, koszulSign k J • (a (emb k) * y (insert k J)) := by
  have hy := isReduced_koszulExtend (emb := emb) f y
  rw [← koszulExtend_koszulRestrict hemb (isReduced_diff a b c hy)]
  congr 1
  funext J
  rw [koszulRestrict_diff a b c hf hemb hy, koszulRestrict_koszulExtend hf]

/-- An extension is truncated at `m` if `|E| ≤ m + 1`. -/
lemma isTruncated_koszulExtend (f : E) {m : ℕ} (hm : Fintype.card E ≤ m + 1)
    (y : Finset σ → R) : IsTruncated m (koszulExtend emb f y) :=
  (isReduced_koszulExtend f y).isTruncated hm

end KLRW.SlOmega1.Model
