/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.StrandTower
public import KLRW.Placement.OfList

/-! # States with one red strand that are built from a word

For a word `l` of labels this file defines the state with one red strand at the left end and black
strands with the labels of `l` to its right. The word lists the strands from right to left, so a
strand that is added at the right end is put in front of the word.

The state for the word `l` can be placed to the left and to the right of a new black strand `i`. The
second state is obtained from the first one by moving the last strand to the left end. This is the
data of the states in one step of the construction of a block (`KLRW.AugmentedBlock.StrandStep`).

## Main definitions

* `KLRW.KLRWStructure.ofWord ω l`, `KLRW.KLRWObject.ofWord ω l`: one red strand with the label `ω`
  and the black strands of `l`, and the state.
* `KLRW.Placement.addRight`, `KLRW.Placement.addLeft`: the placements next to a new strand.

## Main statements

* `KLRW.Placement.addLeft_obj`: the new strand on the left, from the new strand on the right.
* `KLRW.Placement.image_addRight_crossing`, `KLRW.Placement.image_addLeft_crossing`: the crossings
  of the smaller state are all but the last one, and all but the first one.
-/

@[expose] public section

namespace KLRW

open Straightening

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}

/-- One red strand with the label `ω`, and black strands with the labels of the word `l`. -/
def KLRWStructure.ofWord (ω : DominantWeight Γ) (l : List V) : KLRWStructure Γ 1 where
  blackStrands := ⟨fun i => l.count i⟩
  redStrands _ := ω

variable [Fintype V] (ω : DominantWeight Γ) (i : V) (l : List V)

lemma KLRWStructure.numStrands_ofWord : (ofWord ω l).numStrands = l.length + 1 := by
  have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (l : Multiset V)) fun _ _ =>
    Finset.mem_univ _
  rw [Multiset.coe_card] at this
  rw [numStrands_eq_sum_add, ← this]
  exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ => (Multiset.coe_count j l).symm)

/-- The state with the red strand at the left end and the black strands of `l` to its right. The
first letter of `l` is the last strand. -/
def KLRWObject.ofWord : KLRWObject (.ofWord ω l) :=
  .ofList (.red 0 :: l.reverse.map .black) <| (RawState.isValid_iff _).2 ⟨fun i => by
    rw [List.count_cons_of_ne (by simp), List.count_map_of_injective _ _ fun _ _ => by simp,
      List.count_reverse]
    rfl, by simp [redIndex?]⟩

@[simp] lemma KLRWObject.toList_ofWord :
    (ofWord ω l).toList = .red 0 :: l.reverse.map .black :=
  toList_ofList _ _

namespace Placement

/-- The placement to the left of a new strand `i`. -/
def addRight : Placement (.ofWord ω l) (.ofWord ω (i :: l)) :=
  .ofList [] [.black i] id (fun _ => rfl) (fun j => by
    simp [KLRWStructure.ofWord, List.count_cons]) rfl

/-- The placement to the right of a new strand `i`. -/
def addLeft : Placement (.ofWord ω l) (.ofWord ω (i :: l)) :=
  .ofList [.black i] [] id (fun _ => rfl) (fun j => by
    simp [KLRWStructure.ofWord, List.count_cons, add_comm]) rfl

@[simp] lemma addRight_shift : (addRight ω i l).shift = 0 := rfl

@[simp] lemma addLeft_shift : (addLeft ω i l).shift = 1 := rfl

@[simp] lemma toList_addRight_obj (X : KLRWObject (.ofWord ω l)) :
    ((addRight ω i l).obj X).toList = X.toList.map (StrandData.mapRed id) ++ [.black i] :=
  toList_ofList_obj _ _ _ X

@[simp] lemma toList_addLeft_obj (X : KLRWObject (.ofWord ω l)) :
    ((addLeft ω i l).obj X).toList = .black i :: X.toList.map (StrandData.mapRed id) :=
  (toList_ofList_obj _ _ _ X).trans (List.append_nil _)

/-- With the new strand to the right, the state of `l` becomes the state of `i :: l`. -/
lemma addRight_obj_ofWord : (addRight ω i l).obj (.ofWord ω l) = .ofWord ω (i :: l) :=
  KLRWObject.toList_injective <| by simp

/-- The state with the new strand on the left is obtained from the state with the new strand on the
right by moving the last strand to the left end. -/
lemma addLeft_obj (X : KLRWObject (.ofWord ω l)) :
    (addLeft ω i l).obj X = ((addRight ω i l).obj X).pullLeft 0 (l.length + 1) := by
  have hX : X.toList.length = l.length + 1 :=
    X.length_toList.trans (KLRWStructure.numStrands_ofWord ω l)
  have hn : (KLRWStructure.ofWord ω (i :: l)).numStrands = l.length + 2 :=
    KLRWStructure.numStrands_ofWord ω _
  have hq : ((addRight ω i l).obj X).strandSeq ⟨l.length + 1, by omega⟩ = .black i := by
    rw [← KLRWObject.getElem_toList _ _ (by rw [KLRWObject.length_toList]; omega)]
    simp [hX]
  have hb := congrArg StrandData.color hq
  refine KLRWObject.ext (funext fun ⟨p, hp⟩ => ?_)
  rw [← KLRWObject.getElem_toList _ _ (by rwa [KLRWObject.length_toList])]
  cases p with
  | zero =>
    rw [KLRWObject.strandSeq_pullLeft_of_eq hb (Nat.zero_le _) rfl, hq]
    simp
  | succ p =>
    rw [KLRWObject.strandSeq_pullLeft_of_mem hb (p := ⟨p, by omega⟩) (Nat.zero_le _)
      (Nat.lt_of_succ_lt_succ (hn ▸ hp)) rfl,
      ← KLRWObject.getElem_toList _ _ (by rw [KLRWObject.length_toList]; omega)]
    simp only [toList_addRight_obj, toList_addLeft_obj, List.getElem_cons_succ]
    exact (List.getElem_append_left _).symm

/-! ## The crossings -/

section Crossings

variable {ω i l} {B : Finset (Fin ((KLRWStructure.ofWord ω (i :: l)).numStrands - 1))}
variable (hB : B = Finset.univ) (h : B.Nonempty)
include hB

omit h in
/-- A word with at least one letter has a crossing. -/
lemma nonempty_of_eq_univ : B.Nonempty := by
  have hn : (KLRWStructure.ofWord ω (i :: l)).numStrands = l.length + 2 :=
    KLRWStructure.numStrands_ofWord ω _
  exact ⟨⟨0, by omega⟩, hB ▸ Finset.mem_univ _⟩

/-- The first crossing of a state of a word. -/
lemma val_lastBlockFirst_of_eq_univ : (lastBlockFirst B h).val = 0 := by
  subst hB
  have hn : (KLRWStructure.ofWord ω (i :: l)).numStrands = l.length + 2 :=
    KLRWStructure.numStrands_ofWord ω _
  exact Nat.le_zero.1 <|
    lastBlockFirst_le h (k := ⟨0, by omega⟩) fun _ _ _ => Finset.mem_univ _

/-- The last crossing of a state of a word. -/
lemma val_max'_of_eq_univ : (B.max' h).val = l.length := by
  subst hB
  have hn : (KLRWStructure.ofWord ω (i :: l)).numStrands = l.length + 2 :=
    KLRWStructure.numStrands_ofWord ω _
  let k : Fin ((KLRWStructure.ofWord ω (i :: l)).numStrands - 1) := ⟨l.length, by omega⟩
  have hk : l.length ≤ _ := Fin.le_def.1 (Finset.univ.le_max' k (Finset.mem_univ _))
  omega

/-- The crossings of the smaller state that is placed on the left are all but the last one. -/
lemma image_addRight_crossing :
    Finset.univ.image (addRight ω i l).crossing = B.erase (B.max' h) := by
  have hn := KLRWStructure.numStrands_ofWord ω l
  have hn' : (KLRWStructure.ofWord ω (i :: l)).numStrands = l.length + 2 :=
    KLRWStructure.numStrands_ofWord ω _
  have hk (k) : k ∈ B := hB ▸ Finset.mem_univ k
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
    val_max'_of_eq_univ hB, val_crossing, addRight_shift, zero_add, hk, and_true]
  exact ⟨fun ⟨j, hj⟩ => by omega, fun hk => ⟨⟨k, by omega⟩, rfl⟩⟩

/-- The crossings of the smaller state that is placed on the right are all but the first one. -/
lemma image_addLeft_crossing :
    Finset.univ.image (addLeft ω i l).crossing = B.erase (lastBlockFirst B h) := by
  have hn := KLRWStructure.numStrands_ofWord ω l
  have hn' : (KLRWStructure.ofWord ω (i :: l)).numStrands = l.length + 2 :=
    KLRWStructure.numStrands_ofWord ω _
  have hk (k) : k ∈ B := hB ▸ Finset.mem_univ k
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
    val_lastBlockFirst_of_eq_univ hB, val_crossing, addLeft_shift, hk, and_true]
  exact ⟨fun ⟨j, hj⟩ => by omega, fun hk => ⟨⟨k - 1, by omega⟩, by dsimp only; omega⟩⟩

end Crossings

end Placement

/-- All crossings of the state of a word have a black strand to the right. -/
lemma KLRWObject.blackCrossings_ofWord : (ofWord ω l).blackCrossings = Finset.univ := by
  refine Finset.eq_univ_of_forall fun k => mem_blackCrossings.2 ?_
  rw [← getElem_toList _ _ (by rw [length_toList]; exact (adjRight k).isLt)]
  simp [StrandData.color]

end KLRW
