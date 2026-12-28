/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip
public import KLRW.Minuscule.FarWord
public import KLRW.Minuscule.Vanishing

/-! # The class of states reached by far crossings

Two objects of a KLRW structure are in the same *far class* if a word of far crossings leads from
one to the other. Far crossings are invertible, and a word of far crossings is determined by its
endpoints as an element of the KLRW algebra. So any two objects `Y` and `X` of a class are
connected by a canonical isomorphism, the morphism `farMorph θ X Y` from `Y` to `X`.

## Main definitions

* `KLRW.KLRWObject.IsFarReachable X Y`: a word of far crossings leads from `Y` to `X`.
* `KLRW.farMorph θ X Y`: the morphism from `Y` to `X` of a word of far crossings, or `0` if there
  is no such word.
* `KLRW.KLRWObject.farSetoid P`: being in one far class, as an equivalence relation.
* `KLRW.KLRWObject.farRep Y`: a chosen state of the far class of `Y`. It depends only on the class.

## Main statements

* `KLRW.KLRWObject.IsFarReachable.refl`, `KLRW.KLRWObject.IsFarReachable.symm`,
  `KLRW.KLRWObject.IsFarReachable.trans`, `KLRW.KLRWObject.IsFarReachable.afterCross`: the relation
  is reflexive, symmetric, transitive and stable under far crossings.
* `KLRW.KLRWObject.IsFarReachable.of_forall_afterCross`: a property that far crossings preserve
  passes to all states of a far class.
* `KLRW.KLRWObject.IsFarReachable.isMinuscule`: the class of a minuscule state consists of
  minuscule states.
* `KLRW.KLRWObject.IsFarReachable.isRightViolated_iff`: the last strand is red for all states of a
  class or for none.
* `KLRW.farMorph_eq_wordMorph`: `farMorph θ X Y` is the morphism of every word of far crossings
  from `Y` to `X`.
* `KLRW.farMorph_mul_wordMorph_cross`: the composite of a far crossing with a far morphism is a
  far morphism.
* `KLRW.farMorph_mul_farMorph`: the composite of two far morphisms is a far morphism;
  `KLRW.farMorph_mul_farMorph_symm`: the far morphisms in the two directions are inverse to each
  other.
* `KLRW.unop_flip_farMorph`: the reflection of the algebra exchanges the far morphisms in the two
  directions.

## Proof

The statements about the relation follow by reversing and extending words. The statements about
`farMorph` follow from `KLRW.wordMorph_map_cross_eq_of_isFarWord`, because in each case both sides
are words of far crossings with the same endpoints.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## The far class of an object -/

namespace KLRWObject

variable {X Y Z : KLRWObject P}

/-- The object `X` is reached from `Y` by a word of far crossings. This is an equivalence
relation, and its classes are the *far classes*. -/
def IsFarReachable (X Y : KLRWObject P) : Prop :=
  ∃ w, Y.IsFarWord w ∧ strandGenSeqEnd Y (w.map .cross) = X

/-- The empty word leads from `X` to `X`. -/
@[refl] lemma IsFarReachable.refl (X : KLRWObject P) : X.IsFarReachable X :=
  ⟨[], trivial, rfl⟩

/-- The reverse of a word of far crossings from `Y` to `X` leads from `X` to `Y`. -/
@[symm] lemma IsFarReachable.symm (h : X.IsFarReachable Y) : Y.IsFarReachable X := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w.reverse, hw.reverse, hw.strandGenSeqEnd_reverse⟩

/-- Two far words can be composed. -/
@[trans] lemma IsFarReachable.trans (h : X.IsFarReachable Y) (h' : Y.IsFarReachable Z) :
    X.IsFarReachable Z := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨w ++ w', (isFarWord_append _ _ _).2 ⟨hw', hw⟩, by
    rw [List.map_append, strandGenSeqEnd_append]⟩

/-- A word of far crossings from `Y`, preceded by the far crossing `k` back to `Y`, is a word of
far crossings. -/
lemma IsFarWord.append_singleton {w : List (Fin (P.numStrands - 1))} (hw : Y.IsFarWord w)
    {k : Fin (P.numStrands - 1)} (hk : Y.IsFarCross k) :
    (Y.afterCross k).IsFarWord (w ++ [k]) := by
  rw [isFarWord_append]
  exact ⟨⟨trivial, hk.afterCross⟩, by simpa using hw⟩

/-- The class is stable under far crossings. -/
lemma IsFarReachable.afterCross (h : X.IsFarReachable Y) {k : Fin (P.numStrands - 1)}
    (hk : Y.IsFarCross k) : X.IsFarReachable (Y.afterCross k) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w ++ [k], hw.append_singleton hk, by simp⟩

/-- A property that far crossings preserve passes from a state to all states of its far class. -/
lemma IsFarReachable.of_forall_afterCross {C : KLRWObject P → Prop} (h : X.IsFarReachable Y)
    (hC : ∀ Z k, Z.IsFarCross k → C Z → C (Z.afterCross k)) (hY : C Y) : C X := by
  obtain ⟨w, hw, rfl⟩ := h
  induction w with
  | nil => exact hY
  | cons k w ih => exact hC _ k hw.2 (ih hw.1)

/-- The objects of the class of a minuscule state are minuscule. -/
lemma IsFarReachable.isMinuscule [DecidableRel Γ.Adj] (h : X.IsFarReachable Y)
    (hX : X.IsMinuscule) : Y.IsMinuscule := by
  obtain ⟨w, hw, rfl⟩ := h.symm
  exact hX.strandGenSeqEnd hw

/-- The last strand of the objects of a far class is red for all of them or for none. -/
lemma IsFarReachable.isRightViolated_iff (h : X.IsFarReachable Y) :
    IsRightViolated X ↔ IsRightViolated Y :=
  h.of_forall_afterCross (C := fun Z => IsRightViolated Z ↔ IsRightViolated Y)
    (fun _ _ hk hZ => hk.isRightViolated_afterCross_iff.trans hZ) Iff.rfl

/-! ### Representatives of the far classes -/

variable {Y₁ : KLRWObject P}

variable (P) in
/-- The equivalence relation whose classes are the far classes. -/
def farSetoid : Setoid (KLRWObject P) where
  r := IsFarReachable
  iseqv := ⟨.refl, .symm, .trans⟩

/-- A chosen state of the far class of `Y`. States of one far class have the same chosen state
(`KLRW.KLRWObject.IsFarReachable.farRep_eq`). -/
noncomputable def farRep (Y : KLRWObject P) : KLRWObject P :=
  (Quotient.mk (farSetoid P) Y).out

/-- The chosen state is in the far class. -/
lemma isFarReachable_farRep (Y : KLRWObject P) : Y.farRep.IsFarReachable Y :=
  Quotient.mk_out (s := farSetoid P) Y

/-- The chosen state depends only on the far class. -/
lemma IsFarReachable.farRep_eq (h : Y.IsFarReachable Y₁) : Y.farRep = Y₁.farRep :=
  congrArg Quotient.out (Quotient.sound (s := farSetoid P) h)

/-- The chosen state of the class of a chosen state is this state. -/
@[simp] lemma farRep_farRep (Y : KLRWObject P) : Y.farRep.farRep = Y.farRep :=
  Y.isFarReachable_farRep.farRep_eq

end KLRWObject

/-! ## The morphisms between the objects of a far class -/

section FarMorph

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {X Y : KLRWObject P}

open Classical in
/-- The canonical morphism from `Y` to `X` in a far class: the element of the KLRW algebra of a
word of far crossings from `Y` to `X`, which does not depend on the word
(`KLRW.farMorph_eq_wordMorph`). It is `0` if there is no such word. -/
noncomputable def farMorph (X Y : KLRWObject P) : KLRWAlg θ P :=
  if h : X.IsFarReachable Y then wordMorph θ Y (h.choose.map .cross) else 0

/-- The morphism `farMorph θ X Y` is the element of every word of far crossings from `Y` to
`X`. -/
lemma farMorph_eq_wordMorph {w : List (Fin (P.numStrands - 1))} (hw : Y.IsFarWord w)
    (h : strandGenSeqEnd Y (w.map .cross) = X) :
    farMorph θ X Y = wordMorph θ Y (w.map .cross) := by
  have hXY : X.IsFarReachable Y := ⟨w, hw, h⟩
  rw [farMorph, dite_eq_left hXY]
  exact wordMorph_map_cross_eq_of_isFarWord θ hXY.choose_spec.1 hw
    (hXY.choose_spec.2.trans h.symm)

/-- There is no far morphism between objects of different classes. -/
lemma farMorph_of_not_isFarReachable (h : ¬ X.IsFarReachable Y) : farMorph θ X Y = 0 :=
  dite_eq_right h

variable (X Y) in
/-- `farMorph θ X Y` is a morphism from `Y` to `X`. -/
lemma farMorph_mem_klrwHom : farMorph θ X Y ∈ klrwHom θ Y X := by
  by_cases h : X.IsFarReachable Y
  · obtain ⟨w, hw, rfl⟩ := h
    exact farMorph_eq_wordMorph θ hw rfl ▸ wordMorph_mem_klrwHom θ Y _
  · exact farMorph_of_not_isFarReachable θ h ▸ zero_mem _

variable (X) in
@[simp] lemma farMorph_self : farMorph θ X X = idemMorph θ X :=
  farMorph_eq_wordMorph θ (w := []) trivial rfl

/-- A far crossing back to `Y`, followed by the far morphism from `Y` to `X`, is the far morphism
from `Y.afterCross k` to `X`. -/
lemma farMorph_mul_wordMorph_cross (h : X.IsFarReachable Y) {k : Fin (P.numStrands - 1)}
    (hk : Y.IsFarCross k) :
    farMorph θ X Y * wordMorph θ (Y.afterCross k) [.cross k] = farMorph θ X (Y.afterCross k) := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [farMorph_eq_wordMorph θ hw rfl, wordMorph_mul_wordMorph θ _ _ (by simp),
    farMorph_eq_wordMorph θ (hw.append_singleton hk) (by simp), List.map_append]
  rfl

/-- The far morphism from `Y` to `W`, followed by a word of far crossings, is a far morphism. -/
lemma wordMorph_mul_farMorph {W : KLRWObject P} (h : W.IsFarReachable Y)
    {w : List (Fin (P.numStrands - 1))} (hw : W.IsFarWord w) :
    wordMorph θ W (w.map .cross) * farMorph θ W Y =
      farMorph θ (strandGenSeqEnd W (w.map .cross)) Y := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [farMorph_eq_wordMorph θ hu rfl, ← wordMorph_append, ← List.map_append]
  exact (farMorph_eq_wordMorph θ ((KLRWObject.isFarWord_append _ _ _).2 ⟨hu, hw⟩)
    (by rw [List.map_append, strandGenSeqEnd_append])).symm

end FarMorph

/-! ## Composites of far morphisms -/

section Composites

variable {S : Type*} [CommRing S] {U Y' Y₂ : KLRWObject P} (θ : KLRWParams S Γ)

/-- **Far morphisms compose**: the far morphism from `Y₂` to `Y'`, followed by the far morphism
from `Y'` to `U`, is the far morphism from `Y₂` to `U`. -/
theorem farMorph_mul_farMorph (hU : U.IsFarReachable Y') (h : Y'.IsFarReachable Y₂) :
    farMorph θ U Y' * farMorph θ Y' Y₂ = farMorph θ U Y₂ := by
  obtain ⟨w, hw, rfl⟩ := hU
  rw [farMorph_eq_wordMorph θ hw rfl, wordMorph_mul_farMorph θ h hw]

/-- **Far morphisms are invertible**: the far morphisms between two states of a far class, in the
two directions, are inverse to each other. -/
theorem farMorph_mul_farMorph_symm (h : Y'.IsFarReachable Y₂) :
    farMorph θ Y' Y₂ * farMorph θ Y₂ Y' = idemMorph θ Y' := by
  rw [farMorph_mul_farMorph θ h h.symm, farMorph_self]

end Composites

section CompositesOfOne

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {U Y' Y₂ : KLRWObject P}

/-- Far morphisms compose if `Y'` and `Y₂` are in one far class. If `U` is not in this class, both
sides are `0`. -/
lemma farMorph_mul_farMorph_of_right (U : KLRWObject P) (h : Y'.IsFarReachable Y₂) :
    farMorph θ U Y' * farMorph θ Y' Y₂ = farMorph θ U Y₂ := by
  by_cases hU : U.IsFarReachable Y'
  · exact farMorph_mul_farMorph θ hU h
  · rw [farMorph_of_not_isFarReachable θ hU, zero_mul, farMorph_of_not_isFarReachable θ
      fun h' => hU (h'.trans h.symm)]

/-- Far morphisms compose if `U` and `Y'` are in one far class. If `Y₂` is not in this class, both
sides are `0`. -/
lemma farMorph_mul_farMorph_of_left (hU : U.IsFarReachable Y') (Y₂ : KLRWObject P) :
    farMorph θ U Y' * farMorph θ Y' Y₂ = farMorph θ U Y₂ := by
  by_cases h : Y'.IsFarReachable Y₂
  · exact farMorph_mul_farMorph θ hU h
  · rw [farMorph_of_not_isFarReachable θ h, mul_zero, farMorph_of_not_isFarReachable θ
      fun h' => h (hU.symm.trans h')]

end CompositesOfOne

/-! ## The reflection of a far morphism -/

section Reflection

variable {S : Type*} [CommRing S] {X : KLRWObject P} (θ : KLRWParams S Γ)

/-- The reflection of the canonical morphism from `Y` to `X` is the canonical morphism from `X`
to `Y`. -/
lemma unop_flip_farMorph {Y : KLRWObject P} (h : X.IsFarReachable Y) :
    (KLRWAlg.flip θ (farMorph θ X Y)).unop = farMorph θ Y X := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [farMorph_eq_wordMorph θ hw rfl, KLRWAlg.flip_wordMorph, MulOpposite.unop_op,
    ← List.map_reverse, farMorph_eq_wordMorph θ hw.reverse hw.strandGenSeqEnd_reverse]

@[deprecated (since := "2026-12-28")]
alias KLRWObject.IsMinuscule.unop_flip_farMorph := unop_flip_farMorph

/-- The reflection takes the span of the canonical morphisms to `X` to the span of the canonical
morphisms from `X`. -/
lemma unop_flip_mem_span_farMorph {u : KLRWAlg θ P}
    (hu : u ∈ Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} => farMorph θ X Y.1)) :
    (KLRWAlg.flip θ u).unop ∈
      Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} => farMorph θ Y.1 X) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, rfl⟩ := hx
    exact Submodule.subset_span ⟨Y, (unop_flip_farMorph θ Y.2).symm⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

@[deprecated (since := "2026-12-28")]
alias KLRWObject.IsMinuscule.unop_flip_mem_span_farMorph := unop_flip_mem_span_farMorph

end Reflection

end KLRW
