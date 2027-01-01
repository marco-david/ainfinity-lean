/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.Basic

/-! # Placing the strands of two KLRW algebras in two windows

A `BiPlacement` of `P₁` and `P₂` in `P'` puts the strands of a state of `P₁` and the strands of a
state of `P₂` into two disjoint windows of a state of `P'`, the first window to the left of the
second one. To the left of the windows, between them and to the right there are fixed strands, black
or red. If one of the two states is fixed, this is a placement (`KLRW/Placement/Basic.lean`) of the
other one.

This file is about states only. The product of a diagram in the first window and a diagram in the
second one is in `KLRW/Placement/TensorProduct.lean`.

## Main definitions

* `KLRW.BiPlacement`: two disjoint windows.
* `KLRW.BiPlacement.fst`, `KLRW.BiPlacement.snd`: the placement in one window, for a fixed state in
  the other one.
* `KLRW.BiPlacement.compFst`, `KLRW.BiPlacement.compSnd`: a smaller window inside the first or the
  second window.
* `KLRW.Placement.compBi`: two windows inside a window.
* `KLRW.Placement.ofEmptyFst`: a placement, with an empty window to the left.

## Main statements

* `KLRW.BiPlacement.obj_inj`: different pairs of states give different states.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n₁ n₂ n₃ n' n'' : ℕ}

/-- Two disjoint windows in the strands of `P'`, for the strands of `P₁` and of `P₂`. The first
window is to the left of the second one. To the left, between and to the right there are fixed
strands, black or red. -/
structure BiPlacement (P₁ : KLRWStructure Γ n₁) (P₂ : KLRWStructure Γ n₂)
    (P' : KLRWStructure Γ n') where
  /-- The number of strands to the left of the first window. -/
  shift₁ : ℕ
  /-- The number of strands to the left of the second window. -/
  shift₂ : ℕ
  /-- The first window is to the left of the second one. -/
  shift₁_add_le : shift₁ + P₁.numStrands ≤ shift₂
  /-- The second window fits. -/
  shift₂_add_le : shift₂ + P₂.numStrands ≤ P'.numStrands
  /-- The new names of the red strands of the first window. -/
  redMap₁ : Fin n₁ → Fin n'
  /-- The new names of the red strands of the second window. -/
  redMap₂ : Fin n₂ → Fin n'
  /-- The labels of the red strands of the first window are the same. -/
  redStrands_redMap₁ : ∀ m, P'.redStrands (redMap₁ m) = P₁.redStrands m
  /-- The labels of the red strands of the second window are the same. -/
  redStrands_redMap₂ : ∀ m, P'.redStrands (redMap₂ m) = P₂.redStrands m
  /-- The state of `P'` made from a state for each window. -/
  obj : KLRWObject P₁ → KLRWObject P₂ → KLRWObject P'
  /-- The strands of the first window. -/
  strandSeq_obj₁ : ∀ X₁ X₂ (p : Fin P₁.numStrands),
    (obj X₁ X₂).strandSeq ((p.natAdd shift₁).castLE (by omega)) = (X₁.strandSeq p).mapRed redMap₁
  /-- The strands of the second window. -/
  strandSeq_obj₂ : ∀ X₁ X₂ (p : Fin P₂.numStrands),
    (obj X₁ X₂).strandSeq ((p.natAdd shift₂).castLE shift₂_add_le) =
      (X₂.strandSeq p).mapRed redMap₂
  /-- Outside of both windows the strands are fixed. -/
  strandSeq_obj_eq : ∀ X₁ X₂ X₁' X₂' (q : Fin P'.numStrands),
    q.1 < shift₁ ∨ shift₁ + P₁.numStrands ≤ q.1 → q.1 < shift₂ ∨ shift₂ + P₂.numStrands ≤ q.1 →
      (obj X₁ X₂).strandSeq q = (obj X₁' X₂').strandSeq q

namespace BiPlacement

variable {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂} {P₃ : KLRWStructure Γ n₃}
variable {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''} (β : BiPlacement P₁ P₂ P')

/-! ### The placements of one window -/

/-- The placement in the first window, for a fixed state `X₂` in the second one. -/
@[simps]
def fst (X₂ : KLRWObject P₂) : Placement P₁ P' where
  shift := β.shift₁
  shift_add_le := by have := β.shift₁_add_le; have := β.shift₂_add_le; omega
  redMap := β.redMap₁
  redStrands_redMap := β.redStrands_redMap₁
  obj X₁ := β.obj X₁ X₂
  strandSeq_obj X₁ p := β.strandSeq_obj₁ X₁ X₂ p
  strandSeq_obj_eq X X' q hq := by
    by_cases h : q.1 < β.shift₂ ∨ β.shift₂ + P₂.numStrands ≤ q.1
    · exact β.strandSeq_obj_eq _ _ _ _ q hq h
    · obtain ⟨p, rfl⟩ : ∃ p : Fin P₂.numStrands, (p.natAdd β.shift₂).castLE β.shift₂_add_le = q :=
        ⟨⟨q.1 - β.shift₂, by omega⟩,
          Fin.ext (by simp only [Fin.val_castLE, Fin.val_natAdd]; omega)⟩
      rw [β.strandSeq_obj₂, β.strandSeq_obj₂]

/-- The placement in the second window, for a fixed state `X₁` in the first one. -/
@[simps]
def snd (X₁ : KLRWObject P₁) : Placement P₂ P' where
  shift := β.shift₂
  shift_add_le := β.shift₂_add_le
  redMap := β.redMap₂
  redStrands_redMap := β.redStrands_redMap₂
  obj X₂ := β.obj X₁ X₂
  strandSeq_obj X₂ p := β.strandSeq_obj₂ X₁ X₂ p
  strandSeq_obj_eq X X' q hq := by
    by_cases h : q.1 < β.shift₁ ∨ β.shift₁ + P₁.numStrands ≤ q.1
    · exact β.strandSeq_obj_eq _ _ _ _ q h hq
    · obtain ⟨p, rfl⟩ : ∃ p, (β.fst X).pos p = q := by
        simpa [h] using (β.fst X).exists_pos_eq_or q
      exact (β.strandSeq_obj₁ _ _ p).trans (β.strandSeq_obj₁ _ _ p).symm

/-- **Different pairs of states give different states.** -/
@[simp] theorem obj_inj {X₁ Y₁ : KLRWObject P₁} {X₂ Y₂ : KLRWObject P₂} :
    β.obj X₁ X₂ = β.obj Y₁ Y₂ ↔ X₁ = Y₁ ∧ X₂ = Y₂ := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain rfl : X₁ = Y₁ := KLRWObject.ext <| funext fun p =>
    StrandData.mapRed_injective ((β.fst X₂).redMap_injective X₁) <|
      (β.strandSeq_obj₁ X₁ X₂ p).symm.trans (h ▸ β.strandSeq_obj₁ Y₁ Y₂ p)
  exact ⟨rfl, (β.snd X₁).obj_injective h⟩

/-! ### Windows inside windows -/

/-- A smaller window inside the first window. The strands of the first window outside of the smaller
one are fixed. -/
@[simps]
def compFst (β : BiPlacement P₃ P₂ P') (κ : Placement P₁ P₃) : BiPlacement P₁ P₂ P' where
  shift₁ := β.shift₁ + κ.shift
  shift₂ := β.shift₂
  shift₁_add_le := by have := β.shift₁_add_le; have := κ.shift_add_le; omega
  shift₂_add_le := β.shift₂_add_le
  redMap₁ := β.redMap₁ ∘ κ.redMap
  redMap₂ := β.redMap₂
  redStrands_redMap₁ m := (β.redStrands_redMap₁ _).trans (κ.redStrands_redMap m)
  redStrands_redMap₂ := β.redStrands_redMap₂
  obj X₁ X₂ := β.obj (κ.obj X₁) X₂
  strandSeq_obj₁ X₁ X₂ p := ((β.fst X₂).comp κ).strandSeq_obj X₁ p
  strandSeq_obj₂ X₁ X₂ p := β.strandSeq_obj₂ _ X₂ p
  strandSeq_obj_eq X₁ X₂ X₁' X₂' q h₁ h₂ :=
    (((β.fst X₂).comp κ).strandSeq_obj_eq X₁ X₁' q h₁).trans
      ((β.snd (κ.obj X₁')).strandSeq_obj_eq X₂ X₂' q h₂)

/-- A smaller window inside the second window. The strands of the second window outside of the
smaller one are fixed. -/
@[simps]
def compSnd (β : BiPlacement P₁ P₃ P') (κ : Placement P₂ P₃) : BiPlacement P₁ P₂ P' where
  shift₁ := β.shift₁
  shift₂ := β.shift₂ + κ.shift
  shift₁_add_le := by have := β.shift₁_add_le; omega
  shift₂_add_le := by have := β.shift₂_add_le; have := κ.shift_add_le; omega
  redMap₁ := β.redMap₁
  redMap₂ := β.redMap₂ ∘ κ.redMap
  redStrands_redMap₁ := β.redStrands_redMap₁
  redStrands_redMap₂ m := (β.redStrands_redMap₂ _).trans (κ.redStrands_redMap m)
  obj X₁ X₂ := β.obj X₁ (κ.obj X₂)
  strandSeq_obj₁ X₁ X₂ p := β.strandSeq_obj₁ X₁ _ p
  strandSeq_obj₂ X₁ X₂ p := ((β.snd X₁).comp κ).strandSeq_obj X₂ p
  strandSeq_obj_eq X₁ X₂ X₁' X₂' q h₁ h₂ :=
    (((β.snd X₁).comp κ).strandSeq_obj_eq X₂ X₂' q h₂).trans
      ((β.fst (κ.obj X₂')).strandSeq_obj_eq X₁ X₁' q h₁)

lemma snd_compSnd (β : BiPlacement P₁ P₃ P') (κ : Placement P₂ P₃) (X₁ : KLRWObject P₁) :
    (β.compSnd κ).snd X₁ = (β.snd X₁).comp κ := rfl

lemma fst_compSnd (β : BiPlacement P₁ P₃ P') (κ : Placement P₂ P₃) (X₂ : KLRWObject P₂) :
    (β.compSnd κ).fst X₂ = β.fst (κ.obj X₂) := rfl

lemma fst_compFst (β : BiPlacement P₃ P₂ P') (κ : Placement P₁ P₃) (X₂ : KLRWObject P₂) :
    (β.compFst κ).fst X₂ = (β.fst X₂).comp κ := rfl

lemma snd_compFst (β : BiPlacement P₃ P₂ P') (κ : Placement P₁ P₃) (X₁ : KLRWObject P₁) :
    (β.compFst κ).snd X₁ = β.snd (κ.obj X₁) := rfl

end BiPlacement

namespace Placement

variable {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''}

/-- Two windows inside a window: the strands of `P₁` and `P₂` are placed in `P'`, and those of `P'`
in `P''`. -/
@[simps]
def compBi (κ : Placement P' P'') (β : BiPlacement P₁ P₂ P') : BiPlacement P₁ P₂ P'' where
  shift₁ := κ.shift + β.shift₁
  shift₂ := κ.shift + β.shift₂
  shift₁_add_le := by have := β.shift₁_add_le; omega
  shift₂_add_le := by have := β.shift₂_add_le; have := κ.shift_add_le; omega
  redMap₁ := κ.redMap ∘ β.redMap₁
  redMap₂ := κ.redMap ∘ β.redMap₂
  redStrands_redMap₁ m := (κ.redStrands_redMap _).trans (β.redStrands_redMap₁ m)
  redStrands_redMap₂ m := (κ.redStrands_redMap _).trans (β.redStrands_redMap₂ m)
  obj X₁ X₂ := κ.obj (β.obj X₁ X₂)
  strandSeq_obj₁ X₁ X₂ p := (κ.comp (β.fst X₂)).strandSeq_obj X₁ p
  strandSeq_obj₂ X₁ X₂ p := (κ.comp (β.snd X₁)).strandSeq_obj X₂ p
  strandSeq_obj_eq X₁ X₂ X₁' X₂' q h₁ h₂ :=
    ((κ.comp (β.fst X₂)).strandSeq_obj_eq X₁ X₁' q h₁).trans
      ((κ.comp (β.snd X₁')).strandSeq_obj_eq X₂ X₂' q h₂)

/-- A placement as a placement in two windows, with an empty first window: `P₁` has no strands. -/
@[simps]
def ofEmptyFst (h : P₁.numStrands = 0) (κ : Placement P₂ P') : BiPlacement P₁ P₂ P' where
  shift₁ := 0
  shift₂ := κ.shift
  shift₁_add_le := by omega
  shift₂_add_le := κ.shift_add_le
  redMap₁ m := absurd m.2 (by have : n₁ ≤ P₁.numStrands := Nat.le_add_left _ _; omega)
  redMap₂ := κ.redMap
  redStrands_redMap₁ m :=
    absurd m.2 (by have : n₁ ≤ P₁.numStrands := Nat.le_add_left _ _; omega)
  redStrands_redMap₂ := κ.redStrands_redMap
  obj _ X₂ := κ.obj X₂
  strandSeq_obj₁ _ _ p := absurd p.2 (by omega)
  strandSeq_obj₂ _ X₂ p := κ.strandSeq_obj X₂ p
  strandSeq_obj_eq _ X₂ _ X₂' q _ hq := κ.strandSeq_obj_eq X₂ X₂' q hq

lemma snd_ofEmptyFst (h : P₁.numStrands = 0) (κ : Placement P₂ P') (X₁ : KLRWObject P₁) :
    (κ.ofEmptyFst h).snd X₁ = κ := rfl

lemma fst_compBi (κ : Placement P' P'') (β : BiPlacement P₁ P₂ P') (X₂ : KLRWObject P₂) :
    (κ.compBi β).fst X₂ = κ.comp (β.fst X₂) := rfl

lemma snd_compBi (κ : Placement P' P'') (β : BiPlacement P₁ P₂ P') (X₁ : KLRWObject P₁) :
    (κ.compBi β).snd X₁ = κ.comp (β.snd X₁) := rfl

end Placement

end KLRW
