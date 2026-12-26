/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.List
public import KLRW.Straightening.RawWord

/-! # Normal words on raw states

The basis theorem (`KLRW.normalBasis`) indexes a basis of the morphisms between two objects by
normal words of crossings. This file lists these words for raw states, by computable functions
that the kernel can evaluate. Words are lists of crossing positions in the list order of
`KLRW.strandGenSeq` (head applied last).

## Main definitions

* `normalWordsNat m`: all normal words on the first `m` strands (`KLRW.IsNormalWord`), one for
  each permutation of `m` strands.
* `isNormalWordNat m w`: whether `w` is one of them.
* `isCrossableRaw st w`: whether the word `w`, run from the state `st`, never crosses two red
  strands.
* `basisWords X Y`: the normal words that take the state `X` to the state `Y` without crossing
  two red strands. `isBasisWord X Y w` tests membership.
* `normalWordsTo X m Y`: the same words on the first `m` strands, by a search that does not list
  all normal words. Compiled code uses it for `basisWords` (`basisWords_eq_basisWordsImpl`, a
  `csimp` lemma): there are `m!` normal words, but a basis has few of them.

## Main statements

* `isNormalWordNat_succ_iff`: the recursion of `isNormalWordNat`.
* `runGens_braid`: the two sides of a braid that crosses no two red strands end at the same state.
* `filter_normalWordsNat_eq_normalWordsTo`: the search `normalWordsTo` finds the words of
  `basisWords`, in the same order.
* `KLRW.isNormalWordNat_iff_mem`: the test `isNormalWordNat` is membership in `normalWordsNat`.
* `KLRW.isBasisWord_iff_mem`: the test `isBasisWord` is membership in `basisWords`.

`KLRW/Basis/Enumeration.lean` proves that these definitions agree with `KLRW.IsNormalWord`,
`KLRW.KLRWObject.IsCrossable` and `KLRW.normalIndexSet`.
-/

@[expose] public section

namespace KLRW.Straightening

/-- All normal words on the first `m` strands. Those on the first `m + 1` strands are the lists
`[j, …, m - 1] ++ v` with `j ≤ m` and `v` a normal word on the first `m` strands: first `v`, then
the cycle that moves the strand at position `m` to position `j`. -/
def normalWordsNat : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range (m + 1)).flatMap fun j =>
      (normalWordsNat m).map fun v => List.range' j (m - j) ++ v

/-- Whether `w` is a normal word on the first `m` strands. -/
def isNormalWordNat : ℕ → List ℕ → Bool
  | 0, w => w.isEmpty
  | m + 1, w => (List.range (m + 1)).any fun j =>
      (List.range' j (m - j)).isPrefixOf w && isNormalWordNat m (w.drop (m - j))

/-- A normal word on the first `m + 1` strands is, in list order, a cycle word followed by a normal
word on the first `m` strands. -/
lemma isNormalWordNat_succ_iff {m : ℕ} {w : List ℕ} :
    isNormalWordNat (m + 1) w = true ↔
      ∃ j ≤ m, List.range' j (m - j) <+: w ∧ isNormalWordNat m (w.drop (m - j)) = true := by
  simp only [isNormalWordNat, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true,
    List.isPrefixOf_iff_prefix]

lemma isNormalWordNat_nil : ∀ m : ℕ, isNormalWordNat m [] = true
  | 0 => rfl
  | m + 1 => isNormalWordNat_succ_iff.2
      ⟨m, le_rfl, by simp, by simpa using isNormalWordNat_nil m⟩

lemma isNormalWordNat_succ {m : ℕ} {w : List ℕ}
    (h : isNormalWordNat m w = true) : isNormalWordNat (m + 1) w = true :=
  isNormalWordNat_succ_iff.2 ⟨m, le_rfl, by simp, by simpa using h⟩

lemma isNormalWordNat_mono {m n : ℕ} {w : List ℕ} (hmn : m ≤ n)
    (h : isNormalWordNat m w = true) : isNormalWordNat n w = true := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact isNormalWordNat_succ ih

/-- A cycle word `[e, …, t]` followed by a normal word on `t + 1` strands is a normal word on
`t + 2` strands. -/
lemma isNormalWordNat_range'_append {e t : ℕ} {w : List ℕ} (het : e ≤ t)
    (h : isNormalWordNat (t + 1) w = true) :
    isNormalWordNat (t + 2) (List.range' e (t + 1 - e) ++ w) = true :=
  isNormalWordNat_succ_iff.2
    ⟨e, by omega, List.prefix_append _ _, by rwa [List.drop_left' (by simp)]⟩

variable {V : Type*} {numRed : ℕ}

/-- Whether the crossing word `w` (head applied last), run from the state `st`, never crosses
two red strands. -/
def isCrossableRaw (st : List (StrandData V numRed)) : List ℕ → Bool
  | [] => true
  | k :: w =>
    let st' := endState st (w.map .cross)
    isCrossableRaw st w && !(isRedAt st' k && isRedAt st' (k + 1))

lemma isCrossableRaw_append (st : List (StrandData V numRed)) (u v : List ℕ) :
    isCrossableRaw st (u ++ v) =
      (isCrossableRaw st v && isCrossableRaw (endState st (v.map .cross)) u) := by
  induction u with
  | nil => simp [isCrossableRaw]
  | cons k u ih =>
    simp only [List.cons_append, isCrossableRaw, ih, List.map_append, endState_append,
      Bool.and_assoc]

/-- **The braid move on states.** A braid that crosses no two red strands ends where the other
side of the braid relation ends; if its outer strands are equal, it ends where it starts. -/
lemma runGens_braid {st tgt : List (StrandData V numRed)} {k : ℕ}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt)
    (hc : isCrossableRaw st [k + 1, k, k + 1] = true) :
    runGens st [.cross k, .cross (k + 1), .cross k] = some tgt ∧
      (st[k]? = st[k + 2]? → tgt = st) := by
  have hlen := add_two_lt_length_of_runGens_braid h
  obtain ⟨L, x, y, z, R, rfl, rfl⟩ := List.exists_eq_append_cons_cons_cons hlen
  simp only [List.length_append, List.length_cons] at hlen
  have h₁ : L.length + 1 < L.length + (R.length + 1 + 1 + 1) := by omega
  have h₂ : L.length + 1 + 1 < L.length + (R.length + 1 + 1 + 1) := by omega
  have h₀ := swapAdj_add (α := StrandData V numRed) 0 L.length
  rw [Nat.add_zero] at h₀
  cases x <;> cases y <;> cases z <;>
    simp only [runGens, RawGen.inRange, Nat.add_assoc, Nat.reduceAdd, List.length_append,
      List.length_cons, h₂, decide_true, ↓reduceIte, RawGen.apply, isRedAt_append_length_add,
      isRedAt_cons_succ, isRedAt_black_cons_zero, Bool.and_self, Bool.false_eq_true,
      swapAdj_add _ L.length, List.take_left', List.drop_left', swapAdj, h₁,
      isRedAt_append_length, h₀, Option.some.injEq, isCrossableRaw, endState, List.map_nil,
      List.foldr_nil, Bool.not_false, List.map_cons, List.foldr_cons, lt_add_iff_pos_right,
      add_pos_iff, Nat.ofNat_pos, or_true, getElem?_pos, Std.le_refl,
      List.getElem_append_right, tsub_self, List.getElem_cons_zero, le_add_iff_nonneg_right,
      zero_le, add_tsub_cancel_left, List.getElem_cons_succ, StrandData.black.injEq,
      isRedAt_red_cons_zero, Bool.and_true, reduceCtorEq, IsEmpty.forall_iff, and_true,
      Bool.and_false, Bool.not_true] at h hc ⊢
  all_goals subst h; first | rfl | exact ⟨rfl, by rintro rfl; rfl⟩

variable [DecidableEq V]

/-- Whether `w` is a normal word that takes the state `X` to the state `Y` without crossing two
red strands. -/
def isBasisWord (X Y : List (StrandData V numRed)) (w : List ℕ) : Bool :=
  isNormalWordNat X.length w && isCrossableRaw X w && endState X (w.map .cross) = Y

/-- The normal words that take the state `X` to the state `Y` without crossing two red strands:
the crossing words of the basis of the morphisms from `X` to `Y`. -/
def basisWords (X Y : List (StrandData V numRed)) : List (List ℕ) :=
  (normalWordsNat X.length).filter fun w =>
    isCrossableRaw X w && endState X (w.map .cross) = Y

/-! ## A search for the words of the basis -/

/-- The crossings of a normal word on the first `m` strands are among these strands. -/
lemma succ_lt_of_mem_of_mem_normalWordsNat :
    ∀ {m : ℕ} {w : List ℕ}, w ∈ normalWordsNat m → ∀ k ∈ w, k + 1 < m
  | 0, w, hw, k, hk => by
    simp only [normalWordsNat, List.mem_singleton] at hw
    simp [hw] at hk
  | m + 1, w, hw, k, hk => by
    simp only [normalWordsNat, List.mem_flatMap, List.mem_range, List.mem_map] at hw
    obtain ⟨j, hj, v, hv, rfl⟩ := hw
    rcases List.mem_append.1 hk with h | h
    · have := List.mem_range'_1.1 h
      omega
    · have := succ_lt_of_mem_of_mem_normalWordsNat hv k h
      omega

/-- The normal words on the first `m` strands that take the state `X` to the state `Y` without
crossing two red strands, found without listing all normal words. On `m + 1` strands such a word
is `[j, …, m - 1] ++ v`, with `v` a normal word on the first `m` strands. As `v` does not move the
strand at position `m` of `X`, undoing the cycle word from `Y` must put that strand back: only
these `j` are searched further. -/
def normalWordsTo (X : List (StrandData V numRed)) :
    ℕ → List (StrandData V numRed) → List (List ℕ)
  | 0, Y => if X = Y then [[]] else []
  | m + 1, Y => (List.range (m + 1)).flatMap fun j =>
      let Z := endState Y ((List.range' j (m - j)).reverse.map .cross)
      if Z[m]? = X[m]? && isCrossableRaw Z (List.range' j (m - j)) then
        (normalWordsTo X m Z).map fun v => List.range' j (m - j) ++ v
      else []

/-- The test of `basisWords` on a word `c` followed by a normal word on the first `m` strands:
the normal word takes `X` to the state `Z` reached from `Y` by the reverse of `c`, and `Z` passes
the tests of `normalWordsTo`. -/
lemma isCrossableRaw_append_and_endState_eq {X Y : List (StrandData V numRed)} {m : ℕ}
    {v : List ℕ} (hv : v ∈ normalWordsNat m) (c : List ℕ) :
    (isCrossableRaw X (c ++ v) && decide (endState X ((c ++ v).map .cross) = Y)) =
      ((decide ((endState Y (c.reverse.map .cross))[m]? = X[m]?) &&
          isCrossableRaw (endState Y (c.reverse.map .cross)) c) &&
        (isCrossableRaw X v &&
          decide (endState X (v.map .cross) = endState Y (c.reverse.map .cross)))) := by
  have hm := getElem?_endState_of_forall_succ_lt X (succ_lt_of_mem_of_mem_normalWordsNat hv)
  rw [isCrossableRaw_append, List.map_append, endState_append]
  by_cases h : endState X (v.map .cross) = endState Y (c.reverse.map .cross)
  · rw [← h, (endState_eq_iff_eq_endState_reverse _ Y c).2 h, hm]
    simp [Bool.and_comm]
  · rw [decide_eq_false h, decide_eq_false (mt (endState_eq_iff_eq_endState_reverse _ Y c).1 h)]
    simp only [Bool.and_false]

/-- The search `normalWordsTo` finds the normal words on the first `m` strands that pass the
tests of `basisWords`, in the same order. -/
theorem filter_normalWordsNat_eq_normalWordsTo (X : List (StrandData V numRed)) :
    ∀ (m : ℕ) (Y : List (StrandData V numRed)),
      ((normalWordsNat m).filter fun w =>
        isCrossableRaw X w && endState X (w.map .cross) = Y) = normalWordsTo X m Y
  | 0, Y => by
    by_cases h : X = Y <;> simp [normalWordsNat, normalWordsTo, isCrossableRaw, endState, h]
  | m + 1, Y => by
    simp only [normalWordsNat, normalWordsTo, List.filter_flatMap, List.filter_map]
    congr 1
    funext j
    rw [← filter_normalWordsNat_eq_normalWordsTo X m]
    split_ifs with hc
    · congr 1
      refine List.filter_congr fun v hv => ?_
      simp only [Function.comp_apply]
      rw [isCrossableRaw_append_and_endState_eq hv, hc, Bool.true_and]
    · rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro v hv
      simp only [Function.comp_apply]
      rw [isCrossableRaw_append_and_endState_eq hv, Bool.eq_false_iff.2 hc, Bool.false_and]
      simp

/-- The words of `basisWords X Y`, by the search `normalWordsTo`: the implementation of
`basisWords` in compiled code. -/
def basisWordsImpl (X Y : List (StrandData V numRed)) : List (List ℕ) :=
  normalWordsTo X X.length Y

/-- In compiled code, `basisWords` is computed by the search `normalWordsTo`. -/
@[csimp]
theorem basisWords_eq_basisWordsImpl : @basisWords = @basisWordsImpl := by
  funext V numRed _ X Y
  exact filter_normalWordsNat_eq_normalWordsTo X X.length Y

end KLRW.Straightening

/-! ## The membership tests -/

namespace KLRW

open Straightening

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

/-- The test `isBasisWord` is membership in `basisWords`. -/
theorem isBasisWord_iff_mem {V : Type*} [DecidableEq V] {numRed : ℕ}
    (X Y : List (StrandData V numRed)) (w : List ℕ) :
    isBasisWord X Y w = true ↔ w ∈ basisWords X Y := by
  simp only [isBasisWord, basisWords, List.mem_filter, Bool.and_eq_true, isNormalWordNat_iff_mem,
    and_assoc]

end KLRW
