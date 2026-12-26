/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.SplitIfs

/-! # Swapping two consecutive entries of a list

`swapAdj k l` swaps the entries at the positions `k` and `k + 1` of the list `l`. It is the effect
of a crossing on a raw state (`KLRW.Straightening.RawGen.apply`).

## Main statements

* `getElem?_swapAdj`: the entries of `swapAdj k l`.
* `swapAdj_perm`: `swapAdj k l` is a rearrangement of `l`.
* `swapAdj_comm`: swaps at distant positions commute.
* `swapAdj_add`, `swapAdj_eq_of_lt`: a swap acts on one side of a split of the list.
-/

@[expose] public section

namespace KLRW.Straightening

/-- Swap the entries at positions `k` and `k + 1` of a list (the identity if `k + 1` is out of
range). This is the effect of a crossing on a state. -/
def swapAdj {α : Type*} : ℕ → List α → List α
  | 0, a :: b :: l => b :: a :: l
  | k + 1, a :: l => a :: swapAdj k l
  | _, l => l

/-- Entries of `swapAdj k l`, when the positions `k` and `k + 1` exist. -/
lemma getElem?_swapAdj {α : Type*} (k : ℕ) (l : List α) (i : ℕ) (h : k + 1 < l.length) :
    (swapAdj k l)[i]? = if i = k then l[k + 1]? else if i = k + 1 then l[k]? else l[i]? := by
  induction k generalizing l i with
  | zero =>
    match l, h with
    | a :: b :: t, _ => rcases i with _ | _ | i <;> simp [swapAdj]
  | succ k ih =>
    match l, h with
    | a :: t, h =>
      rcases i with _ | i
      · simp [swapAdj]
      · simp only [swapAdj, List.getElem?_cons_succ, ih t i (Nat.lt_of_succ_lt_succ h)]
        simp

/-- `swapAdj k` is the identity on a list without the position `k + 1`. -/
lemma swapAdj_of_length_le {α : Type*} :
    ∀ {k : ℕ} {l : List α}, l.length ≤ k + 1 → swapAdj k l = l
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | k + 1, a :: l, h => by
    simp only [swapAdj, List.cons.injEq, true_and]
    exact swapAdj_of_length_le (by simpa using h)

lemma swapAdj_nil {α : Type*} (k : ℕ) : swapAdj (α := α) k [] = [] := by
  cases k <;> rfl

lemma swapAdj_perm {α : Type*} : ∀ (k : ℕ) (l : List α), (swapAdj k l).Perm l
  | 0, a :: b :: l => List.Perm.swap a b l
  | k + 1, a :: l => (swapAdj_perm k l).cons a
  | 0, [] => .refl _
  | 0, [_] => .refl _
  | _ + 1, [] => .refl _

lemma length_swapAdj {α : Type*} (k : ℕ) (l : List α) : (swapAdj k l).length = l.length :=
  (swapAdj_perm k l).length_eq

lemma swapAdj_swapAdj {α : Type*} : ∀ (k : ℕ) (l : List α), swapAdj k (swapAdj k l) = l
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: l => by simp only [swapAdj, swapAdj_swapAdj k l]

/-- `swapAdj k` does not move the entries after the position `k + 1`. -/
lemma getElem?_swapAdj_of_lt {α : Type*} {k p : ℕ} (l : List α) (h : k + 1 < p) :
    (swapAdj k l)[p]? = l[p]? := by
  by_cases hk : k + 1 < l.length
  · rw [getElem?_swapAdj k l p hk]
    split_ifs <;> first | omega | rfl
  · rw [swapAdj_of_length_le (by omega)]

/-- `swapAdj k` does not move the entries before the position `k`. -/
lemma getElem?_swapAdj_of_lt_left {α : Type*} {k p : ℕ} (l : List α) (h : p < k) :
    (swapAdj k l)[p]? = l[p]? := by
  by_cases hk : k + 1 < l.length
  · rw [getElem?_swapAdj k l p hk]
    split_ifs <;> first | omega | rfl
  · rw [swapAdj_of_length_le (by omega)]

/-- A swap after the first `b` entries does not change them. -/
lemma swapAdj_add {α : Type*} (k : ℕ) : ∀ (b : ℕ) (l : List α),
    swapAdj (b + k) l = l.take b ++ swapAdj k (l.drop b)
  | 0, l => by simp
  | b + 1, [] => by simp [swapAdj_nil]
  | b + 1, a :: l => by
    rw [show b + 1 + k = (b + k) + 1 by omega]
    simp only [swapAdj, swapAdj_add k b l, List.take_succ_cons, List.drop_succ_cons,
      List.cons_append]

/-- A swap among the first `b` entries does not change the entries after them. -/
lemma swapAdj_eq_of_lt {α : Type*} : ∀ (k b : ℕ) (l : List α), k + 1 < b →
    swapAdj k l = swapAdj k (l.take b) ++ l.drop b
  | 0, b + 2, a :: c :: l, _ => by simp [swapAdj]
  | 0, _, [], _ => by simp [swapAdj]
  | 0, b, [a], h => by
    rw [List.take_of_length_le (by rw [List.length_singleton]; omega),
      List.drop_eq_nil_of_le (by rw [List.length_singleton]; omega)]
    rfl
  | k + 1, b + 1, a :: l, h => by
    simp only [swapAdj, swapAdj_eq_of_lt k b l (by omega), List.take_succ_cons,
      List.drop_succ_cons, List.cons_append]
  | _ + 1, _, [], _ => by simp [swapAdj_nil]

lemma swapAdj_comm {α : Type*} : ∀ {k l : ℕ} (st : List α), k + 1 < l →
    swapAdj k (swapAdj l st) = swapAdj l (swapAdj k st)
  | 0, l + 2, a :: b :: st, _ => by simp [swapAdj]
  | 0, _, [], _ => by simp [swapAdj_nil]
  | 0, _ + 2, [_], _ => rfl
  | k + 1, l + 1, a :: st, h => by
    simp only [swapAdj, swapAdj_comm st (by omega : k + 1 < l)]
  | _ + 1, _ + 1, [], _ => rfl

end KLRW.Straightening
