/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.NormalWord
public import KLRW.Straightening.BasisWords
public import KLRW.Straightening.Interpretation

/-! # Correctness of the enumeration of normal words

`KLRW/Straightening/BasisWords.lean` lists the normal words on raw states by computable
functions. This file proves that these lists are the ones of the basis theorem.

## Main statements

* `KLRW.isNormalWordNat_iff_mem`: the test `isNormalWordNat` is membership in `normalWordsNat`.
* `KLRW.map_val_mem_normalWordsNat_iff`: the words of `normalWordsNat m` are the normal words on
  the first `m` strands (`KLRW.IsNormalWord`), with positions as natural numbers.
* `KLRW.isCrossableRaw_toList_iff`: `isCrossableRaw` is `KLRW.KLRWObject.IsCrossable`.
* `KLRW.mem_basisWords_toList_iff`: the words of `basisWords X Y` are the crossing words of the
  indices of the basis of the morphisms from `X` to `Y` (`KLRW.normalIndexSet`).
* `KLRW.isBasisWord_iff_mem`: the test `isBasisWord` is membership in `basisWords`.
-/

@[expose] public section

namespace KLRW

open Straightening

/-! ## Normal words -/

/-- The positions of a cycle word, as natural numbers. -/
lemma map_val_cycleWord {n j m : ℕ} (hm : m < n) :
    (cycleWord j m : List (Fin (n - 1))).map (·.val) = List.range' j (m - j) := by
  refine List.Pairwise.eq_of_mem_iff ?_ List.pairwise_lt_range' fun k => ?_
  · exact List.pairwise_map.2 ((pairwise_lt_cycleWord j m).imp fun h => h)
  · simp only [List.mem_map, mem_cycleWord, List.mem_range'_1]
    constructor
    · rintro ⟨l, hl, rfl⟩
      omega
    · intro hk
      exact ⟨⟨k, by omega⟩, by simp only; omega, rfl⟩

/-- The test `isNormalWordNat` is membership in `normalWordsNat`. -/
theorem isNormalWordNat_iff_mem (m : ℕ) (w : List ℕ) :
    isNormalWordNat m w = true ↔ w ∈ normalWordsNat m := by
  induction m generalizing w with
  | zero => cases w <;> simp [isNormalWordNat, normalWordsNat]
  | succ m ih =>
    simp only [isNormalWordNat, normalWordsNat, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, List.isPrefixOf_iff_prefix, ih, List.mem_flatMap, List.mem_map]
    refine exists_congr fun j => and_congr_right fun _ => ⟨fun ⟨hp, hd⟩ => ?_, ?_⟩
    · have he := List.prefix_iff_eq_append.1 hp
      rw [List.length_range'] at he
      exact ⟨_, hd, he⟩
    · rintro ⟨v, hv, rfl⟩
      simpa using hv

lemma map_val_injective {n : ℕ} :
    Function.Injective (List.map (·.val) : List (Fin n) → List ℕ) :=
  List.map_injective_iff.2 Fin.val_injective

/-- The words of `normalWordsNat m` are the normal words on the first `m` strands. -/
theorem map_val_mem_normalWordsNat_iff {n m : ℕ} (hm : m ≤ n) (v : List (Fin (n - 1))) :
    v.map (·.val) ∈ normalWordsNat m ↔ IsNormalWord m v := by
  induction m generalizing v with
  | zero =>
    simp only [normalWordsNat, List.mem_singleton, List.map_eq_nil_iff]
    exact ⟨fun h => h ▸ .zero, fun h => by cases h; rfl⟩
  | succ m ih =>
    simp only [normalWordsNat, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨j, hj, u, hu, he⟩
      obtain ⟨v₁, v₂, rfl, h₁, rfl⟩ := List.map_eq_append_iff.1 he.symm
      rw [← map_val_cycleWord (n := n) (j := j) (by omega)] at h₁
      rw [map_val_injective h₁]
      exact .succ j (by omega) (by omega) ((ih (by omega) v₂).1 hu)
    · rintro (_ | ⟨j, hj, hmn, hv⟩)
      exact ⟨j, by omega, _, (ih (by omega) _).2 hv, by
        rw [List.map_append, map_val_cycleWord hmn]⟩

/-- Every word of `normalWordsNat m`, for `m ≤ n`, is a word of crossings of `n` strands. -/
theorem exists_map_val_eq_of_mem_normalWordsNat {n m : ℕ} (hm : m ≤ n) {w : List ℕ}
    (hw : w ∈ normalWordsNat m) : ∃ v : List (Fin (n - 1)), v.map (·.val) = w := by
  induction m generalizing w with
  | zero => exact ⟨[], by simp_all [normalWordsNat]⟩
  | succ m ih =>
    simp only [normalWordsNat, List.mem_flatMap, List.mem_range, List.mem_map] at hw
    obtain ⟨j, -, u, hu, rfl⟩ := hw
    obtain ⟨v, rfl⟩ := ih (by omega) hu
    exact ⟨cycleWord j m ++ v, by rw [List.map_append, map_val_cycleWord (by omega)]⟩

/-! ## Words at objects -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed}

omit [DecidableEq V] in
/-- The raw crossings of a word of crossings name its moves. -/
lemma toOps?_map_cross (v : List (Fin (P.numStrands - 1))) :
    toOps? P ((v.map (·.val)).map RawGen.cross) = some (v.map .cross) := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    simp only [List.map_cons, toOps?_cons, RawGen.toOp?_cross_val, ih]
    rfl

omit [DecidableEq V] in
/-- The raw dots of a list of positions name its moves. -/
lemma toOps?_map_dot (ds : List (Fin P.numStrands)) :
    toOps? P ((ds.map (·.val)).map RawGen.dot) = some (ds.map .dot) := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    simp only [List.map_cons, toOps?_cons, RawGen.toOp?_dot_val, ih]
    rfl

/-- The end state of a word of crossings, run from an object. -/
lemma endState_map_cross_toList (X : KLRWObject P) (v : List (Fin (P.numStrands - 1))) :
    endState X.toList ((v.map (·.val)).map RawGen.cross) =
      (strandGenSeqEnd X (v.map .cross)).toList :=
  endState_toList X (toOps?_map_cross v)

/-- `isCrossableRaw` is `KLRW.KLRWObject.IsCrossable`. -/
lemma isCrossableRaw_toList_iff (X : KLRWObject P) (v : List (Fin (P.numStrands - 1))) :
    isCrossableRaw X.toList (v.map (·.val)) = true ↔ X.IsCrossable v := by
  induction v with
  | nil => simp [isCrossableRaw]
  | cons k v ih =>
    rw [List.map_cons, isCrossableRaw, endState_map_cross_toList, KLRWObject.isCrossable_cons,
      KLRWObject.bothRed_iff_isRedAt, ← ih]
    rw [Bool.and_eq_true (isCrossableRaw _ _), Bool.not_eq_true', ← Bool.not_eq_true]

/-- The words of `basisWords X Y` are the normal words that never cross two red strands and
take `X` to `Y`: the second components of the elements of `normalIndexSet X Y`. -/
theorem mem_basisWords_toList_iff (X Y : KLRWObject P) (w : List ℕ) :
    w ∈ basisWords X.toList Y.toList ↔
      ∃ v : List (Fin (P.numStrands - 1)), v.map (·.val) = w ∧ IsNormalWord P.numStrands v ∧
        X.IsCrossable v ∧ strandGenSeqEnd X (v.map .cross) = Y := by
  simp only [basisWords, List.mem_filter, KLRWObject.length_toList, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hw, hc, he⟩
    obtain ⟨v, rfl⟩ := exists_map_val_eq_of_mem_normalWordsNat le_rfl hw
    rw [endState_map_cross_toList, KLRWObject.toList_inj] at he
    exact ⟨v, rfl, (map_val_mem_normalWordsNat_iff le_rfl v).1 hw,
      (isCrossableRaw_toList_iff X v).1 hc, he⟩
  · rintro ⟨v, rfl, hn, hc, he⟩
    exact ⟨(map_val_mem_normalWordsNat_iff le_rfl v).2 hn, (isCrossableRaw_toList_iff X v).2 hc,
      by rw [endState_map_cross_toList, he]⟩

omit [Fintype V] in
/-- The test `isBasisWord` is membership in `basisWords`. -/
theorem isBasisWord_iff_mem (X Y : List (StrandData V numRed)) (w : List ℕ) :
    isBasisWord X Y w = true ↔ w ∈ basisWords X Y := by
  simp only [isBasisWord, basisWords, List.mem_filter, Bool.and_eq_true, isNormalWordNat_iff_mem,
    and_assoc]

end KLRW
