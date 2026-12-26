/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.Cube
public import KLRW.Standard.GradedExact

/-! # The list of the summands of the resolution of the cup modules

The resolution of the cup modules (`KLRW/FreeStrand/CupResolution.lean`) consists of one cube
(`KLRW.KLRWObject.cubeStates`) for every class `i : BlockRep P` of states whose blocks are minuscule
words, with the degrees raised by the number of black strands of the last block of `i`. This file
lists its summands, computes the positions of the cubes in this list, and counts the summands of
each degree. No ring and no parameters are involved.

## Main definitions

* `KLRW.blockRepList P`: the classes, in the order of increasing degree.
* `KLRW.cupStates P`: the list of the summands of the resolution, with their degrees.
* `KLRW.cupStart i`, `KLRW.cupFirst i`: the position of the first entry of the cube of `i` in this
  list, as a number and as a summand.

## Main statements

* `KLRW.cupStates_eq`: the cube of `i` is a part of the list.
* `KLRW.cupStart_add_le`, `KLRW.exists_cupStart_le`: the cubes follow each other in the order of the
  classes, and they cover the list.
* `KLRW.countP_cupStates`: the number of entries of each degree.
-/

@[expose] public section

namespace KLRW

open KLRWObject

/-- Every position in `l.flatMap f` lies in the part that comes from one element of `l`. -/
lemma exists_length_flatMap_take_le {α β : Type*} {f : α → List β} {l : List α} {m : ℕ}
    (hm : m < (l.flatMap f).length) : ∃ n < l.length,
      ((l.take n).flatMap f).length ≤ m ∧ m < ((l.take (n + 1)).flatMap f).length := by
  classical
  have hex : ∃ n, m < ((l.take n).flatMap f).length := ⟨l.length, by rwa [List.take_length]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero fun h : Nat.find hex = 0 =>
    Nat.not_lt_zero m (h ▸ Nat.find_spec hex :)
  have h₁ := not_lt.1 (Nat.find_min hex (hn ▸ n.lt_succ_self))
  have h₂ := hn ▸ Nat.find_spec hex
  refine ⟨n, not_le.1 fun hle => ?_, h₁, h₂⟩
  rw [List.take_of_length_le hle] at h₁
  exact (h₁.trans_lt hm).false

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The states of the cube of the class `i`, with their degrees raised by the degree of `i`. The
cube is the one of all crossings with a black right strand. -/
def BlockRep.cubeStates (i : BlockRep P) : List (KLRWObject P × ℕ) :=
  (i.1.cubeStates i.1.blackCrossings).map fun e => (e.1, e.2 + i.1.lastBlockLength)

@[simp] lemma BlockRep.length_cubeStates (i : BlockRep P) :
    i.cubeStates.length = 2 ^ i.1.blackCrossings.card := by
  rw [BlockRep.cubeStates, List.length_map, KLRWObject.length_cubeStates]

variable (P) in
/-- The classes of the states whose blocks are minuscule words, in the order of increasing
degree. -/
noncomputable def blockRepList : List (BlockRep P) :=
  Finset.univ.toList.mergeSort fun i j => i.1.lastBlockLength ≤ j.1.lastBlockLength

lemma blockRepList_perm : (blockRepList P).Perm Finset.univ.toList :=
  List.mergeSort_perm _ _

@[simp] lemma mem_blockRepList (i : BlockRep P) : i ∈ blockRepList P :=
  blockRepList_perm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ i))

lemma nodup_blockRepList : (blockRepList P).Nodup :=
  blockRepList_perm.nodup_iff.2 (Finset.nodup_toList _)

lemma pairwise_blockRepList :
    (blockRepList P).Pairwise fun i j => i.1.lastBlockLength ≤ j.1.lastBlockLength := by
  refine (List.pairwise_mergeSort (fun i j l h h' => ?_) (fun i j => ?_) _).imp of_decide_eq_true
  · exact decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true h'))
  · simpa using le_total _ _

variable (P) in
/-- **The summands of the resolution of the cup modules**, with their degrees: the cubes of the
classes, in the order of increasing degree of the classes. -/
noncomputable def cupStates : List (KLRWObject P × ℕ) :=
  (blockRepList P).flatMap BlockRep.cubeStates

open Classical in
/-- The position of the class `i` in the list of all classes. -/
noncomputable def BlockRep.index (i : BlockRep P) : ℕ :=
  (blockRepList P).idxOf i

/-- The number of entries of `cupStates P` before the cube of the class `i`. -/
noncomputable def cupStart (i : BlockRep P) : ℕ :=
  (((blockRepList P).take i.index).flatMap BlockRep.cubeStates).length

lemma BlockRep.index_lt (i : BlockRep P) : i.index < (blockRepList P).length := by
  classical
  exact List.idxOf_lt_length_iff.2 (mem_blockRepList i)

lemma BlockRep.getElem_index (i : BlockRep P) : (blockRepList P)[i.index]'i.index_lt = i := by
  classical
  exact List.getElem_idxOf _

lemma BlockRep.index_getElem {m : ℕ} (hm : m < (blockRepList P).length) :
    ((blockRepList P)[m]).index = m := by
  classical
  exact nodup_blockRepList.idxOf_getElem m hm

lemma BlockRep.index_injective : Function.Injective (BlockRep.index (P := P)) := fun i j h => by
  rw [← i.getElem_index, ← j.getElem_index]
  simp only [h]

/-- The first `i.index + 1` classes are the classes before `i` and `i`. -/
lemma BlockRep.take_index_add_one (i : BlockRep P) :
    (blockRepList P).take (i.index + 1) = (blockRepList P).take i.index ++ [i] := by
  rw [← List.take_concat_get' _ _ i.index_lt, i.getElem_index]

/-- The cube of `i` ends where the entries of the first `i.index + 1` classes end. -/
lemma length_flatMap_take_index_add_one (i : BlockRep P) :
    (((blockRepList P).take (i.index + 1)).flatMap BlockRep.cubeStates).length =
      cupStart i + 2 ^ i.1.blackCrossings.card := by
  rw [i.take_index_add_one, List.flatMap_append, List.length_append, List.flatMap_singleton,
    i.length_cubeStates, cupStart]

/-- The cube of `i` is a part of the list of the summands. -/
lemma cupStates_eq (i : BlockRep P) :
    cupStates P = ((blockRepList P).take i.index).flatMap BlockRep.cubeStates ++
      (i.1.cubeStates i.1.blackCrossings).map (fun e => (e.1, e.2 + i.1.lastBlockLength)) ++
        ((blockRepList P).drop (i.index + 1)).flatMap BlockRep.cubeStates := by
  rw [cupStates]
  conv_lhs => rw [← List.take_append_drop (i.index + 1) (blockRepList P)]
  rw [i.take_index_add_one, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    BlockRep.cubeStates]

lemma length_flatMap_take_mono : Monotone fun m =>
    (((blockRepList P).take m).flatMap BlockRep.cubeStates).length := fun _ _ h =>
  ((List.take_sublist_take_left h).flatMap BlockRep.cubeStates).length_le

/-- The cube of an earlier class ends before the cube of a later class starts. -/
lemma cupStart_add_le {i j : BlockRep P} (h : i.index < j.index) :
    cupStart i + 2 ^ i.1.blackCrossings.card ≤ cupStart j :=
  (length_flatMap_take_index_add_one i).ge.trans (length_flatMap_take_mono h)

lemma cupStart_add_le_length (i : BlockRep P) :
    cupStart i + 2 ^ i.1.blackCrossings.card ≤ (cupStates P).length := by
  have h := congrArg List.length (cupStates_eq i)
  rw [List.length_append, List.length_append, List.length_map,
    KLRWObject.length_cubeStates] at h
  rw [cupStart]
  omega

/-- A class of smaller degree has a smaller index. -/
lemma BlockRep.index_lt_index {i j : BlockRep P}
    (h : i.1.lastBlockLength < j.1.lastBlockLength) : i.index < j.index := by
  by_contra! hle
  obtain heq | hlt := hle.eq_or_lt
  · exact h.ne (congrArg (fun i => i.1.lastBlockLength) (index_injective heq)).symm
  · have := List.pairwise_iff_getElem.1 pairwise_blockRepList _ _ j.index_lt i.index_lt hlt
    rw [i.getElem_index, j.getElem_index] at this
    exact this.not_gt h

/-- Every position in the list of the summands lies in the cube of a class. -/
lemma exists_cupStart_le {m : ℕ} (hm : m < (cupStates P).length) :
    ∃ i : BlockRep P, cupStart i ≤ m ∧ m < cupStart i + 2 ^ i.1.blackCrossings.card := by
  obtain ⟨n, hlt, h₁, h₂⟩ := exists_length_flatMap_take_le hm
  have hi := BlockRep.index_getElem hlt
  refine ⟨(blockRepList P)[n], by rwa [cupStart, hi], ?_⟩
  rwa [← length_flatMap_take_index_add_one, hi]

/-- The first entry of the cube of the class `i` in the list of the summands. -/
noncomputable def cupFirst (i : BlockRep P) : Fin (cupStates P).length :=
  ⟨cupStart i, (Nat.lt_add_of_pos_right (by positivity)).trans_le (cupStart_add_le_length i)⟩

/-- The number of entries of degree `d` of the cube of the class `i`. -/
lemma BlockRep.countP_cubeStates (i : BlockRep P) (d : ℕ) :
    i.cubeStates.countP (fun e => e.2 = d) =
      if i.1.lastBlockLength ≤ d then
        i.1.blackCrossings.card.choose (d - i.1.lastBlockLength) else 0 := by
  rw [BlockRep.cubeStates, List.countP_map]
  split_ifs with h
  · rw [← KLRWObject.countP_cubeStates]
    refine List.countP_congr fun e _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    omega
  · refine List.countP_eq_zero.2 fun e _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    omega

/-- The number of entries of degree `d` of the list of the summands. -/
theorem countP_cupStates (d : ℕ) :
    (cupStates P).countP (fun e => e.2 = d) =
      ∑ i : BlockRep P with i.1.lastBlockLength ≤ d,
        i.1.blackCrossings.card.choose (d - i.1.lastBlockLength) := by
  rw [cupStates, List.countP_flatMap, (blockRepList_perm.map _).sum_eq, Finset.sum_map_toList,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => i.countP_cubeStates d

end KLRW
