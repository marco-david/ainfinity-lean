/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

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

`KLRW/Basis/Enumeration.lean` proves that these agree with `KLRW.IsNormalWord`,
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

variable {V : Type*} {numRed : ℕ}

/-- Whether the crossing word `w` (head applied last), run from the state `st`, never crosses
two red strands. -/
def isCrossableRaw (st : List (StrandData V numRed)) : List ℕ → Bool
  | [] => true
  | k :: w =>
    let st' := endState st (w.map .cross)
    isCrossableRaw st w && !(isRedAt st' k && isRedAt st' (k + 1))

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

omit [DecidableEq V] in
lemma isCrossableRaw_append (st : List (StrandData V numRed)) (u v : List ℕ) :
    isCrossableRaw st (u ++ v) =
      (isCrossableRaw st v && isCrossableRaw (endState st (v.map .cross)) u) := by
  induction u with
  | nil => simp [isCrossableRaw]
  | cons k u ih =>
    simp only [List.cons_append, isCrossableRaw, ih, List.map_append, endState_append,
      Bool.and_assoc]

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
