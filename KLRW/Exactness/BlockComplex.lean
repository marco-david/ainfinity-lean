/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.BlockRetract
public import Mathlib.LinearAlgebra.Pi

/-! # A block of a complex as a complex of its own

Let `T` be an `IdempotentSumComplex` in the KLRW category with a rank function on its summands. The
summands with rank in an interval `[lo, hi)` form a block, a subquotient complex if the differential
is triangular. This file compares the block with a complex of its own.

* Let `M` be a second complex and `emb` an injective map from its summands to those of `T`, whose
  image is the block. If `emb` raises the degrees by `k`, and the idempotents and the components of
  `T` inside of the block are those of `M`, then the block is a copy of `M` with the degrees raised
  by `k`. So it is a resolution if `M` is. This is the special case of
  `KLRW/Exactness/BlockRetract.lean` in which both matrices have the idempotents as entries.
* Conversely, every block of `T` is such a copy: of the complex with the summands of the block.

## Main definitions

* `CategoryTheory.IdempotentSumComplex.subquotient`: the complex with the summands of a block.

## Main statements

* `KLRW.isBlockRetract_of_injective`: a block that is a copy of `M` is a retract of `M`.
* `KLRW.isResolutionOn_of_injective`: if `M` is a resolution, so is the block.
* `KLRW.IsBlockRetract.subquotient`: if a block is a retract of a complex, then so is the complex
  with the summands of the block.
* `KLRW.sum_mul_extend`: the sum against a family that is extended by zero.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

/-- The sum of the products with a family that is extended by zero along an injective map is a sum
over the source of the map. -/
lemma sum_mul_extend {ι κ A : Type*} [Fintype ι] [Fintype κ] [Semiring A] {emb : ι → κ}
    (hinj : Function.Injective emb) (x : κ → A) (u : ι → A) :
    ∑ a, x a * Function.extend emb u 0 a = ∑ i, x (emb i) * u i := by
  refine (Fintype.sum_of_injective emb hinj _ _ (fun a ha => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply, mul_zero]
  · rw [hinj.extend_apply]

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {M T : IdempotentSumComplex (KLRWCat θ P)} {emb : M.ι → T.ι} {rank : T.ι → ℕ}
variable {lo hi k : ℕ}

open Classical in
/-- **A block that is equal to another complex is a retract of it.** Both matrices have the
idempotents of `M` as entries at the pairs of corresponding summands. -/
theorem isBlockRetract_of_injective (hinj : Function.Injective emb)
    (hmem : ∀ a, (lo ≤ rank a ∧ rank a < hi) ↔ a ∈ Set.range emb)
    (hdeg : ∀ i, T.deg (emb i) = k + M.deg i) (hidem : ∀ i, leftIdem T (emb i) = leftIdem M i)
    (hcomp : ∀ i j, leftComponent T (emb i) (emb j) = leftComponent M i j) :
    IsBlockRetract T M rank lo hi k (fun a i => if emb i = a then leftIdem M i else 0)
      fun i a => if emb i = a then leftIdem M i else 0 where
  le_deg a ha ha' := by
    obtain ⟨i, rfl⟩ := (hmem a).1 ⟨ha, ha'⟩
    exact (Nat.le_add_right k _).trans (hdeg i).ge
  inclusion_mul_leftIdem a i := by simp
  retraction_mul_leftIdem i a := by
    split_ifs with h
    · rw [← h, hidem, leftIdem_mul_leftIdem]
    · exact zero_mul _
  inclusion_eq_zero a i h := ite_eq_right <| by
    rintro rfl
    exact h ⟨(hmem _).2 ⟨i, rfl⟩, hdeg i⟩
  retraction_eq_zero i a h := ite_eq_right <| by
    rintro rfl
    exact h ⟨(hmem _).2 ⟨i, rfl⟩, hdeg i⟩
  inclusion_comm a ha ha' j := by
    obtain ⟨i, rfl⟩ := (hmem a).1 ⟨ha, ha'⟩
    simp [hinj.eq_iff, hcomp]
  retraction_comm i c hc hc' := by
    obtain ⟨j, rfl⟩ := (hmem c).1 ⟨hc, hc'⟩
    simp [hinj.eq_iff, hcomp]
  sum_mul_self a ha ha' := by
    obtain ⟨i, rfl⟩ := (hmem a).1 ⟨ha, ha'⟩
    simp [hinj.eq_iff, hidem]
  sum_mul_of_ne a c ha ha' hac := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : emb i = a
    · rw [ite_eq_right fun h' => hac (h.symm.trans h'), mul_zero]
    · rw [ite_eq_right h, zero_mul]

/-- **A block that is equal to a resolution is a resolution**, with the degrees raised by `k`. Its
boundaries of degree `k` are the tuples whose components at the summands of `M` are a boundary
of `M`. -/
theorem isResolutionOn_of_injective (hinj : Function.Injective emb)
    (hmem : ∀ a, (lo ≤ rank a ∧ rank a < hi) ↔ a ∈ Set.range emb)
    (hdeg : ∀ i, T.deg (emb i) = k + M.deg i) (hidem : ∀ i, leftIdem T (emb i) = leftIdem M i)
    (hcomp : ∀ i j, leftComponent T (emb i) (emb j) = leftComponent M i j)
    {rankM : M.ι → ℕ} {hiM : ℕ} {N : Submodule (KLRWAlg θ P) (M.ι → KLRWAlg θ P)}
    (hM : IsResolutionOn M rankM 0 hiM 0 N) (hall : ∀ i, rankM i < hiM) :
    IsResolutionOn T rank lo hi k
      (N.comap (LinearMap.funLeft (KLRWAlg θ P) (KLRWAlg θ P) emb)) := by
  classical
  refine ((isBlockRetract_of_injective hinj hmem hdeg hidem hcomp).isResolutionOn hM hall).congr
    fun x hx => ?_
  rw [Submodule.mem_comap, Submodule.mem_comap]
  refine iff_of_eq (congrArg (· ∈ N) (funext fun i => ?_))
  rw [linearCombination_matrix_apply, LinearMap.funLeft_apply, ← hx.1.1, hidem]
  simp

/-! ### The complex with the summands of a block -/

/-- The complex with the summands of `T` in a set `s`, the components of `T` between them, and the
degrees lowered by `k`. The differential has square zero if no pair of components leaves `s` and
comes back to it. -/
@[reducible, simps]
def _root_.CategoryTheory.IdempotentSumComplex.subquotient {C : Type*} [Category* C]
    [Preadditive C] (T : IdempotentSumComplex C) (s : T.ι → Prop) [DecidablePred s] (k : ℕ)
    (hdeg : ∀ a, s a → k ≤ T.deg a)
    (h : ∀ a b c, s a → ¬s b → s c → T.d a b ≫ T.d b c = 0) : IdempotentSumComplex C where
  ι := {a // s a}
  deg a := T.deg a.1 - k
  obj a := T.obj a.1
  idem a := T.idem a.1
  idem_idem a := T.idem_idem a.1
  d a b := T.d a.1 b.1
  d_eq_zero a b hab := T.d_eq_zero _ _ (by have := hdeg a a.2; have := hdeg b b.2; omega)
  idem_comp_d a b := T.idem_comp_d a.1 b.1
  d_comp_idem a b := T.d_comp_idem a.1 b.1
  sum_d_comp_d a c := (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun b hb => h a.1 b c.1 a.2 (by simpa using hb) c.2) fun _ => rfl).trans
      (T.sum_d_comp_d a.1 c.1)

/-- A component of the differential is zero if its reflection is. -/
lemma d_eq_zero_of_leftComponent_eq_zero {a b : T.ι} (h : leftComponent T a b = 0) :
    T.d a b = 0 :=
  KLRWCat.hom_ext <| by
    rw [← KLRWAlg.unop_flip_unop_flip θ (T.d a b).val]
    exact (congrArg (fun x => (KLRWAlg.flip θ x).unop) h).trans unop_flip_zero

/-- For a triangular differential no pair of components leaves an interval of ranks and comes back
to it. -/
lemma IsTriangular.d_comp_d_eq_zero (hT : IsTriangular T rank) (a b c : T.ι)
    (ha : lo ≤ rank a ∧ rank a < hi) (hb : ¬(lo ≤ rank b ∧ rank b < hi))
    (hc : lo ≤ rank c ∧ rank c < hi) : T.d a b ≫ T.d b c = 0 := by
  by_cases h : rank a ≤ rank b
  · rw [d_eq_zero_of_leftComponent_eq_zero (hT a b h), Limits.zero_comp]
  · rw [d_eq_zero_of_leftComponent_eq_zero (hT b c (by omega)), Limits.comp_zero]

/-- **Restriction of a retract to its block.** If the block of `T` on `[lo, hi)` is a retract of `M`
with the degrees raised by `k`, then the complex with the summands of the block and the degrees
lowered by `k` is a retract of `M`. -/
theorem IsBlockRetract.subquotient {f : T.ι → M.ι → KLRWAlg θ P} {g : M.ι → T.ι → KLRWAlg θ P}
    (h : IsBlockRetract T M rank lo hi k f g)
    (hd : ∀ a b c, lo ≤ rank a ∧ rank a < hi → ¬(lo ≤ rank b ∧ rank b < hi) →
      lo ≤ rank c ∧ rank c < hi → T.d a b ≫ T.d b c = 0) :
    IsBlockRetract (T.subquotient (fun a => lo ≤ rank a ∧ rank a < hi) k
      (fun a ha => h.le_deg a ha.1 ha.2) hd) M (fun _ => 0) 0 1 0 (fun a => f a.1)
        fun b a => g b a.1 where
  le_deg _ _ _ := Nat.zero_le _
  inclusion_mul_leftIdem a := h.inclusion_mul_leftIdem a.1
  retraction_mul_leftIdem b a := h.retraction_mul_leftIdem b a.1
  inclusion_eq_zero a b hab := h.inclusion_eq_zero a.1 b fun h' => hab (by simp [h'.2])
  retraction_eq_zero b a hab := h.retraction_eq_zero b a.1 fun h' => hab (by simp [h'.2])
  inclusion_comm a _ _ c := (h.inclusion_comm a.1 a.2.1 a.2.2 c).trans <| Eq.symm <|
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun b hb => by
      rw [h.inclusion_eq_zero b c fun h' => hb ⟨⟨b, h'.1⟩, rfl⟩, mul_zero]) fun _ => rfl
  retraction_comm b c _ _ := Eq.trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective
    _ _ (fun a ha => by
      rw [h.retraction_eq_zero b a fun h' => ha ⟨⟨a, h'.1⟩, rfl⟩, zero_mul]) fun _ => rfl)
        (h.retraction_comm b c.1 c.2.1 c.2.2)
  sum_mul_self a _ _ := h.sum_mul_self a.1 a.2.1 a.2.2
  sum_mul_of_ne a c _ _ hac := h.sum_mul_of_ne a.1 c.1 a.2.1 a.2.2 (Subtype.coe_ne_coe.2 hac)

end KLRW
