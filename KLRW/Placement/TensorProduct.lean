/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.BiPlacement
public import KLRW.Placement.Functor

/-! # The product of diagrams in two windows

Let `β` be a placement of `P₁` and `P₂` in two disjoint windows of `P'`
(`KLRW/Placement/BiPlacement.lean`). The product `x ⊗ y = β.tmul θ x y` of a diagram `x` of `P₁` and
a diagram `y` of `P₂` is the diagram with `x` in the first window and `y` in the second one, next to
the fixed strands. It is bilinear in `x` and `y`. Diagrams in different windows commute, so the
product is compatible with the multiplication: `(x ⊗ y) * (x' ⊗ y') = x * x' ⊗ y * y'`, without a
sign.

## Main definitions

* `KLRW.BiPlacement.homFst`, `KLRW.BiPlacement.homSnd`: a diagram in one window, next to the sum of
  the idempotents of all states in the other window.
* `KLRW.BiPlacement.tmul`: the product, as a bilinear map.

## Main statements

* `KLRW.BiPlacement.tmul_wordMorph`: the product of the diagrams of two words.
* `KLRW.BiPlacement.commute_homFst_homSnd`: diagrams in different windows commute.
* `KLRW.BiPlacement.tmul_mul_tmul`: the product is multiplicative.
* `KLRW.BiPlacement.tmul_idemMorph_idemMorph`, `KLRW.BiPlacement.tmul_mem_klrwHom`: idempotents and
  morphisms.
* `KLRW.BiPlacement.tmul_idemMorph_right`, `KLRW.BiPlacement.tmul_idemMorph_left`: the product with
  an idempotent is a placed diagram.
* `KLRW.BiPlacement.tmul_hom_left`, `KLRW.BiPlacement.tmul_hom_right`, `KLRW.Placement.hom_tmul`:
  windows inside windows.
* `KLRW.BiPlacement.unop_flip_tmul`, `KLRW.BiPlacement.baseChange_tmul`: reflection and base change.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n₁ n₂ n₃ n' n'' : ℕ}
variable {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂} {P₃ : KLRWStructure Γ n₃}
variable {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-- Two bilinear maps on KLRW algebras are equal if they agree on the diagrams of words. -/
lemma KLRWAlg.linearMap₂_ext {M : Type*} [AddCommMonoid M] [Module S M] {θ : KLRWParams S Γ}
    {f g : KLRWAlg θ P₁ →ₗ[S] KLRWAlg θ P₂ →ₗ[S] M} (h : ∀ X₁ ops₁ X₂ ops₂,
      f (wordMorph θ X₁ ops₁) (wordMorph θ X₂ ops₂) =
        g (wordMorph θ X₁ ops₁) (wordMorph θ X₂ ops₂)) : f = g :=
  KLRWAlg.linearMap_ext fun X₁ ops₁ => KLRWAlg.linearMap_ext (h X₁ ops₁)

/-! ## Families of placements with different states -/

namespace Placement

variable {n : ℕ} {P : KLRWStructure Γ n} {I : Type*} {κ : I → Placement P P'}

/-- If the placements `κ i` and `κ j` have no state in common, a diagram placed by `κ i` can not be
multiplied with a morphism to a state of `κ j`. -/
lemma hom_mul_eq_zero (hκ : ∀ i j X Y, (κ i).obj X = (κ j).obj Y → i = j) {i j : I} (hij : i ≠ j)
    (x : KLRWAlg θ P) {a : KLRWAlg θ P'} {X : KLRWObject P} {Z : KLRWObject P'}
    (ha : a ∈ klrwHom θ Z ((κ j).obj X)) : (κ i).hom θ x * a = 0 := by
  rw [← mul_one x, map_mul, mul_assoc, hom_one, idem, Finset.sum_mul,
    Finset.sum_eq_zero fun Y _ => ?_, mul_zero]
  exact mul_eq_zero_of_mem_klrwHom_of_ne idemMorph_mem_klrwHom ha fun h => hij (hκ i j Y X h)

lemma hom_mul_hom_eq_zero (hκ : ∀ i j X Y, (κ i).obj X = (κ j).obj Y → i = j) {i j : I}
    (hij : i ≠ j) (x y : KLRWAlg θ P) : (κ i).hom θ x * (κ j).hom θ y = 0 := by
  rw [← one_mul y, map_mul, hom_one, idem, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun Y _ => ?_
  rw [← mul_assoc, hom_mul_eq_zero θ hκ hij x idemMorph_mem_klrwHom, zero_mul]

variable [Fintype I] (hκ : ∀ i j X Y, (κ i).obj X = (κ j).obj Y → i = j)

/-- The sum of the placing maps of a family of placements without common states. -/
noncomputable def sumHom : KLRWAlg θ P →ₙₐ[S] KLRWAlg θ P' :=
  .sumOfOrthogonal (fun i => (κ i).hom θ) fun _ _ => hom_mul_hom_eq_zero θ hκ

lemma sumHom_apply (x : KLRWAlg θ P) : sumHom θ hκ x = ∑ i, (κ i).hom θ x := rfl

/-- Only the placement with the right states contributes to the product with a morphism. -/
lemma sumHom_mul_of_mem (x : KLRWAlg θ P) {i : I} {X : KLRWObject P} {a : KLRWAlg θ P'}
    {Z : KLRWObject P'} (ha : a ∈ klrwHom θ Z ((κ i).obj X)) :
    sumHom θ hκ x * a = (κ i).hom θ x * a := by
  rw [sumHom_apply, Finset.sum_mul]
  exact Fintype.sum_eq_single i fun j hj => hom_mul_eq_zero θ hκ hj x ha

end Placement

namespace BiPlacement

variable (β : BiPlacement P₁ P₂ P')

/-! ## Diagrams in one window -/

/-- A diagram of `P₁` in the first window, next to the sum of the idempotents of all states in the
second window. -/
noncomputable def homFst : KLRWAlg θ P₁ →ₙₐ[S] KLRWAlg θ P' :=
  Placement.sumHom θ (κ := β.fst) fun _ _ _ _ h => (β.obj_inj.1 h).2

/-- A diagram of `P₂` in the second window, next to the sum of the idempotents of all states in the
first window. -/
noncomputable def homSnd : KLRWAlg θ P₂ →ₙₐ[S] KLRWAlg θ P' :=
  Placement.sumHom θ (κ := β.snd) fun _ _ _ _ h => (β.obj_inj.1 h).1

lemma homFst_apply (x : KLRWAlg θ P₁) : β.homFst θ x = ∑ X₂, (β.fst X₂).hom θ x := rfl

lemma homSnd_apply (y : KLRWAlg θ P₂) : β.homSnd θ y = ∑ X₁, (β.snd X₁).hom θ y := rfl

variable {θ} {a : KLRWAlg θ P'} {Z : KLRWObject P'} {X₁ : KLRWObject P₁} {X₂ : KLRWObject P₂}

lemma homFst_mul_of_mem (ha : a ∈ klrwHom θ Z (β.obj X₁ X₂)) (x : KLRWAlg θ P₁) :
    β.homFst θ x * a = (β.fst X₂).hom θ x * a :=
  Placement.sumHom_mul_of_mem θ (κ := β.fst) _ x ha

lemma homSnd_mul_of_mem (ha : a ∈ klrwHom θ Z (β.obj X₁ X₂)) (y : KLRWAlg θ P₂) :
    β.homSnd θ y * a = (β.snd X₁).hom θ y * a :=
  Placement.sumHom_mul_of_mem θ (κ := β.snd) _ y ha

/-! ## Diagrams in different windows -/

variable (θ)

/-- The product of two words, the one in the second window first. -/
lemma homFst_wordMorph_mul_homSnd_wordMorph (X₁ : KLRWObject P₁) (ops₁ : List (StrandGenOp P₁))
    (X₂ : KLRWObject P₂) (ops₂ : List (StrandGenOp P₂)) :
    β.homFst θ (wordMorph θ X₁ ops₁) * β.homSnd θ (wordMorph θ X₂ ops₂) =
      wordMorph θ (β.obj X₁ X₂) (ops₁.map (β.fst X₂).op ++ ops₂.map (β.snd X₁).op) := by
  have h := (β.snd X₁).obj_strandGenSeqEnd X₂ ops₂
  rw [homSnd_apply, Finset.mul_sum, Fintype.sum_eq_single X₁ fun Y₁ hY => ?_]
  · rw [β.homFst_mul_of_mem ((β.snd X₁).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₂ ops₂)),
      Placement.hom_wordMorph, Placement.hom_wordMorph]
    exact wordMorph_mul_wordMorph θ _ _ h.symm
  · rw [β.homFst_mul_of_mem ((β.snd Y₁).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₂ ops₂))]
    exact mul_eq_zero_of_mem_klrwHom_of_ne
      (((β.fst _).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₁ ops₁)))
      (((β.snd Y₁).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₂ ops₂))) (by simp [hY.symm])

/-- The product of two words, the one in the first window first. -/
lemma homSnd_wordMorph_mul_homFst_wordMorph (X₁ : KLRWObject P₁) (ops₁ : List (StrandGenOp P₁))
    (X₂ : KLRWObject P₂) (ops₂ : List (StrandGenOp P₂)) :
    β.homSnd θ (wordMorph θ X₂ ops₂) * β.homFst θ (wordMorph θ X₁ ops₁) =
      wordMorph θ (β.obj X₁ X₂) (ops₂.map (β.snd X₁).op ++ ops₁.map (β.fst X₂).op) := by
  have h := (β.fst X₂).obj_strandGenSeqEnd X₁ ops₁
  rw [homFst_apply, Finset.mul_sum, Fintype.sum_eq_single X₂ fun Y₂ hY => ?_]
  · rw [β.homSnd_mul_of_mem ((β.fst X₂).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₁ ops₁)),
      Placement.hom_wordMorph, Placement.hom_wordMorph]
    exact wordMorph_mul_wordMorph θ _ _ h.symm
  · rw [β.homSnd_mul_of_mem ((β.fst Y₂).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₁ ops₁))]
    exact mul_eq_zero_of_mem_klrwHom_of_ne
      (((β.snd _).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₂ ops₂)))
      (((β.fst Y₂).hom_mem_klrwHom (wordMorph_mem_klrwHom θ X₁ ops₁))) (by simp [hY.symm])

/-- A last idempotent in a word of two moves can be left out. -/
lemma _root_.KLRW.wordMorph_pair_idem (X : KLRWObject P') (a : StrandGenOp P') :
    wordMorph θ X [a, .idem] = wordMorph θ X [a] := by
  rw [wordMorph_cons, wordMorph_idem]
  exact wordMorph_mul_idemMorph θ X [a]

/-- Two moves in different windows commute. -/
lemma wordMorph_op_op_comm (X₁ : KLRWObject P₁) (X₂ : KLRWObject P₂) (a : StrandGenOp P₁)
    (b : StrandGenOp P₂) :
    wordMorph θ (β.obj X₁ X₂) [(β.fst X₂).op a, (β.snd X₁).op b] =
      wordMorph θ (β.obj X₁ X₂) [(β.snd X₁).op b, (β.fst X₂).op a] := by
  have := β.shift₁_add_le
  rcases a with p | k | _ <;> rcases b with q | l | _ <;>
    try simp only [Placement.op_idem, wordMorph_cons_idem, wordMorph_pair_idem]
  · exact wordMorph_dot_dot_comm θ _ _ _
  · refine wordMorph_cross_dot_far_comm θ ?_ ?_ <;>
      simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight, Placement.val_pos,
        Placement.val_crossing, fst_shift, snd_shift] <;> omega
  · refine (wordMorph_cross_dot_far_comm θ ?_ ?_).symm <;>
      simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight, Placement.val_pos,
        Placement.val_crossing, fst_shift, snd_shift] <;> omega
  · refine wordMorph_cross_cross_comm θ (.inr ?_)
    simp only [Placement.val_crossing, fst_shift, snd_shift]
    omega

/-- Two generators in different windows commute. -/
lemma commute_wordMorph_singleton (X₁ : KLRWObject P₁) (X₂ : KLRWObject P₂) (a : StrandGenOp P₁)
    (b : StrandGenOp P₂) :
    Commute (β.homFst θ (wordMorph θ X₁ [a])) (β.homSnd θ (wordMorph θ X₂ [b])) := by
  rw [Commute, SemiconjBy, homFst_wordMorph_mul_homSnd_wordMorph,
    homSnd_wordMorph_mul_homFst_wordMorph]
  exact β.wordMorph_op_op_comm θ X₁ X₂ a b

/-- A generator in the first window commutes with a word in the second one. -/
lemma commute_wordMorph_singleton_left (X₁ : KLRWObject P₁) (a : StrandGenOp P₁)
    (X₂ : KLRWObject P₂) (ops₂ : List (StrandGenOp P₂)) :
    Commute (β.homFst θ (wordMorph θ X₁ [a])) (β.homSnd θ (wordMorph θ X₂ ops₂)) := by
  induction ops₂ with
  | nil =>
    exact wordMorph_cons_idem (θ := θ) X₂ [] ▸ β.commute_wordMorph_singleton θ X₁ X₂ a .idem
  | cons b ops ih =>
    rw [wordMorph_cons θ X₂ b ops, map_mul]
    exact (β.commute_wordMorph_singleton θ X₁ _ a b).mul_right ih

/-- Two words in different windows commute. -/
lemma commute_wordMorph (X₁ : KLRWObject P₁) (ops₁ : List (StrandGenOp P₁)) (X₂ : KLRWObject P₂)
    (ops₂ : List (StrandGenOp P₂)) :
    Commute (β.homFst θ (wordMorph θ X₁ ops₁)) (β.homSnd θ (wordMorph θ X₂ ops₂)) := by
  induction ops₁ with
  | nil =>
    exact wordMorph_cons_idem (θ := θ) X₁ [] ▸
      β.commute_wordMorph_singleton_left θ X₁ .idem X₂ ops₂
  | cons a ops ih =>
    rw [wordMorph_cons, map_mul]
    exact (β.commute_wordMorph_singleton_left θ _ a X₂ ops₂).mul_left ih

/-- **Diagrams in different windows commute.** -/
theorem commute_homFst_homSnd (x : KLRWAlg θ P₁) (y : KLRWAlg θ P₂) :
    Commute (β.homFst θ x) (β.homSnd θ y) := by
  induction x using KLRWAlg.induction_wordMorph with
  | word X₁ ops₁ =>
    induction y using KLRWAlg.induction_wordMorph with
    | word X₂ ops₂ => exact β.commute_wordMorph θ X₁ ops₁ X₂ ops₂
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add y y' hy hy' => rw [map_add]; exact hy.add_right hy'
    | smul c y hy => rw [map_smul]; exact hy.smul_right c
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add x x' hx hx' => rw [map_add]; exact hx.add_left hx'
  | smul c x hx => rw [map_smul]; exact hx.smul_left c

/-! ## The product -/

/-- **The product `x ⊗ y` of a diagram in the first window and a diagram in the second one**, next
to the fixed strands. It is linear in `x` and in `y`. -/
noncomputable def tmul : KLRWAlg θ P₁ →ₗ[S] KLRWAlg θ P₂ →ₗ[S] KLRWAlg θ P' :=
  (LinearMap.mul S (KLRWAlg θ P')).compl₁₂ (β.homFst θ : KLRWAlg θ P₁ →ₗ[S] KLRWAlg θ P')
    (β.homSnd θ : KLRWAlg θ P₂ →ₗ[S] KLRWAlg θ P')

lemma tmul_apply (x : KLRWAlg θ P₁) (y : KLRWAlg θ P₂) :
    β.tmul θ x y = β.homFst θ x * β.homSnd θ y := rfl

/-- **The product of the diagrams of two words** is the diagram of the two placed words. -/
@[simp] theorem tmul_wordMorph (X₁ : KLRWObject P₁) (ops₁ : List (StrandGenOp P₁))
    (X₂ : KLRWObject P₂) (ops₂ : List (StrandGenOp P₂)) :
    β.tmul θ (wordMorph θ X₁ ops₁) (wordMorph θ X₂ ops₂) =
      wordMorph θ (β.obj X₁ X₂) (ops₁.map (β.fst X₂).op ++ ops₂.map (β.snd X₁).op) :=
  β.homFst_wordMorph_mul_homSnd_wordMorph θ X₁ ops₁ X₂ ops₂

/-- **The product is multiplicative**, since diagrams in different windows commute. No sign
appears. -/
theorem tmul_mul_tmul (x x' : KLRWAlg θ P₁) (y y' : KLRWAlg θ P₂) :
    β.tmul θ x y * β.tmul θ x' y' = β.tmul θ (x * x') (y * y') := by
  simp only [tmul_apply, map_mul]
  exact (β.commute_homFst_homSnd θ x' y).symm.mul_mul_mul_comm _ _

@[simp] lemma tmul_idemMorph_idemMorph (X₁ : KLRWObject P₁) (X₂ : KLRWObject P₂) :
    β.tmul θ (idemMorph θ X₁) (idemMorph θ X₂) = idemMorph θ (β.obj X₁ X₂) :=
  β.tmul_wordMorph θ X₁ [] X₂ []

/-- The product with the idempotent of `X₂` is the placement of the first window for the fixed state
`X₂`. -/
lemma tmul_idemMorph_right (x : KLRWAlg θ P₁) (X₂ : KLRWObject P₂) :
    β.tmul θ x (idemMorph θ X₂) = (β.fst X₂).hom θ x := by
  refine LinearMap.congr_fun (f := (β.tmul θ).flip (idemMorph θ X₂))
    (g := ((β.fst X₂).hom θ : KLRWAlg θ P₁ →ₗ[S] KLRWAlg θ P')) ?_ x
  refine KLRWAlg.linearMap_ext fun X₁ ops => ?_
  exact (β.tmul_wordMorph θ X₁ ops X₂ []).trans (by simp)

/-- The product with the idempotent of `X₁` is the placement of the second window for the fixed
state `X₁`. -/
lemma tmul_idemMorph_left (X₁ : KLRWObject P₁) (y : KLRWAlg θ P₂) :
    β.tmul θ (idemMorph θ X₁) y = (β.snd X₁).hom θ y := by
  refine LinearMap.congr_fun (f := β.tmul θ (idemMorph θ X₁))
    (g := ((β.snd X₁).hom θ : KLRWAlg θ P₂ →ₗ[S] KLRWAlg θ P')) ?_ y
  refine KLRWAlg.linearMap_ext fun X₂ ops => ?_
  exact (β.tmul_wordMorph θ X₁ [] X₂ ops).trans (by simp)

variable {θ} in
/-- The product of two morphisms is a morphism. -/
lemma tmul_mem_klrwHom {X₁ Y₁ : KLRWObject P₁} {X₂ Y₂ : KLRWObject P₂} {x : KLRWAlg θ P₁}
    {y : KLRWAlg θ P₂} (hx : x ∈ klrwHom θ X₁ Y₁) (hy : y ∈ klrwHom θ X₂ Y₂) :
    β.tmul θ x y ∈ klrwHom θ (β.obj X₁ X₂) (β.obj Y₁ Y₂) := by
  rw [mem_klrwHom_iff] at hx hy ⊢
  rw [← tmul_idemMorph_idemMorph, ← tmul_idemMorph_idemMorph, tmul_mul_tmul, tmul_mul_tmul, hx, hy]

/-! ## Windows inside windows -/

/-- The product with a diagram in a smaller window inside the first window. -/
theorem tmul_hom_left (β : BiPlacement P₃ P₂ P') (κ : Placement P₁ P₃) (x : KLRWAlg θ P₁)
    (y : KLRWAlg θ P₂) : β.tmul θ (κ.hom θ x) y = (β.compFst κ).tmul θ x y := by
  refine LinearMap.congr_fun₂ (g := (β.compFst κ).tmul θ)
    (f := (β.tmul θ).comp (κ.hom θ : KLRWAlg θ P₁ →ₗ[S] KLRWAlg θ P₃))
    (KLRWAlg.linearMap₂_ext fun X₁ ops₁ X₂ ops₂ => ?_) x y
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, Placement.hom_wordMorph, tmul_wordMorph,
    fst_compFst, snd_compFst, Placement.map_comp_op, compFst_obj]

/-- The product with a diagram in a smaller window inside the second window. -/
theorem tmul_hom_right (β : BiPlacement P₁ P₃ P') (κ : Placement P₂ P₃) (x : KLRWAlg θ P₁)
    (y : KLRWAlg θ P₂) : β.tmul θ x (κ.hom θ y) = (β.compSnd κ).tmul θ x y := by
  refine LinearMap.congr_fun₂ (g := (β.compSnd κ).tmul θ)
    (f := (β.tmul θ).compl₂ (κ.hom θ : KLRWAlg θ P₂ →ₗ[S] KLRWAlg θ P₃))
    (KLRWAlg.linearMap₂_ext fun X₁ ops₁ X₂ ops₂ => ?_) x y
  simp only [LinearMap.compl₂_apply, LinearMap.coe_ofClass, Placement.hom_wordMorph, tmul_wordMorph,
    fst_compSnd, snd_compSnd, Placement.map_comp_op, compSnd_obj]

/-- The product of two diagrams, placed in a larger KLRW algebra. -/
theorem _root_.KLRW.Placement.hom_tmul (κ : Placement P' P'') (x : KLRWAlg θ P₁)
    (y : KLRWAlg θ P₂) : κ.hom θ (β.tmul θ x y) = (κ.compBi β).tmul θ x y := by
  refine LinearMap.congr_fun₂ (g := (κ.compBi β).tmul θ)
    (f := (β.tmul θ).compr₂ (κ.hom θ : KLRWAlg θ P' →ₗ[S] KLRWAlg θ P''))
    (KLRWAlg.linearMap₂_ext fun X₁ ops₁ X₂ ops₂ => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.coe_ofClass, Placement.hom_wordMorph, tmul_wordMorph,
    Placement.fst_compBi, Placement.snd_compBi, Placement.map_comp_op, Placement.compBi_obj,
    List.map_append]

/-! ## Reflection and base change -/

variable {θ}

/-- The reflection of a product in a horizontal line is the product of the reflections. -/
theorem unop_flip_tmul (x : KLRWAlg θ P₁) (y : KLRWAlg θ P₂) :
    (KLRWAlg.flip θ (β.tmul θ x y)).unop =
      β.tmul θ (KLRWAlg.flip θ x).unop (KLRWAlg.flip θ y).unop := by
  rw [tmul_apply, unop_flip_mul, tmul_apply, (β.commute_homFst_homSnd θ _ _).eq]
  simp only [homFst_apply, homSnd_apply, map_sum, Finset.unop_sum, Placement.hom_unop_flip]

/-- The base change of a product is the product of the base changes. -/
theorem baseChange_tmul {S' : Type*} [CommRing S'] (φ : S →+* S') (x : KLRWAlg θ P₁)
    (y : KLRWAlg θ P₂) : KLRWAlg.baseChange φ θ (β.tmul θ x y) =
      β.tmul (θ.map φ) (KLRWAlg.baseChange φ θ x) (KLRWAlg.baseChange φ θ y) := by
  simp only [tmul_apply, homFst_apply, homSnd_apply, map_mul, map_sum, Placement.hom_baseChange]

end BiPlacement

end KLRW
