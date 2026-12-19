/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.ReduceOption
public import Mathlib.Data.List.TakeDrop

/-! # General lemmas on lists

General lemmas on lists that the straightening engine and the certificate checks use. They do not
mention anything specific to KLRW algebras and are candidates for Mathlib.

* Sub-lists given by `take` and `drop`: `List.take_append_take_drop_append_drop` splits a list
  around the sub-list of length `len` at the position `pos`, and the lemmas after it describe the
  list in which that sub-list is replaced.
* `List.reverse_range'_eq_append_of_le`: splitting a reversed range.
* Boolean tests of all elements: `List.foldl_and_eq_and_all`, `List.all_and`,
  `List.all_any_eq_all_isSome_and_all_reduceOption`, `List.all_dedup_map_filter`.
-/

@[expose] public section

namespace List

variable {α : Type*}

/-! ## Sub-lists given by `take` and `drop` -/

/-- A list is the part before the position `pos`, the sub-list of length `len` at `pos`, and the
part after it. -/
lemma take_append_take_drop_append_drop (l : List α) (pos len : ℕ) :
    l.take pos ++ (l.drop pos).take len ++ l.drop (pos + len) = l := by
  rw [append_assoc, drop_take_append_drop, take_append_drop]

/-- Lists that agree after two prefixes of the same length agree after any position beyond the
prefixes. -/
lemma drop_append_eq_drop_append_of_length_eq {A B D : List α} {q : ℕ}
    (hl : A.length = B.length) (hq : A.length ≤ q) : (A ++ D).drop q = (B ++ D).drop q := by
  have h1 : A.drop q = [] := drop_eq_nil_of_le hq
  have h2 : B.drop q = [] := drop_eq_nil_of_le (hl ▸ hq)
  rw [drop_append, drop_append, h1, h2, hl]

/-- Replacing the sub-list of length `len` at `pos` by `e` changes the number of elements that
satisfy `p` by the difference of the counts of `e` and of the sub-list. -/
lemma countP_take_append_append_drop_add_countP (p : α → Bool) (l e : List α) (pos len : ℕ) :
    (l.take pos ++ e ++ l.drop (pos + len)).countP p + ((l.drop pos).take len).countP p =
      l.countP p + e.countP p := by
  conv_rhs => rw [← take_append_take_drop_append_drop l pos len]
  simp only [countP_append]
  omega

/-- If the sub-list of length `len` at `pos` ends with `a`, then the list from the position
`pos + len - 1` on is `a` followed by the list after the sub-list. -/
lemma drop_add_sub_one_eq_cons {l A : List α} {a : α} {pos len : ℕ}
    (hs : (l.drop pos).take len = A ++ [a]) (hA : A.length + 1 = len) :
    l.drop (pos + len - 1) = a :: l.drop (pos + len) := by
  have hl := congrArg length hs
  simp only [length_take, length_drop, length_append, length_singleton] at hl
  conv_lhs => rw [← take_append_take_drop_append_drop l pos len, hs, append_assoc,
    append_assoc, singleton_append, ← append_assoc]
  exact drop_left' (by simp; omega)

/-- Two elements at the position `i` of the reverse of a list are the sub-list of length `2` at
the position `l.length - i - 2` of the list, in the other order. -/
lemma take_drop_eq_of_drop_reverse_eq_cons_cons {l rest : List α} {i : ℕ} {x y : α}
    (h : l.reverse.drop i = x :: y :: rest) : (l.drop (l.length - i - 2)).take 2 = [y, x] := by
  rw [drop_reverse, reverse_eq_iff] at h
  have hl := congrArg length h
  simp only [length_take, reverse_cons, length_append, length_reverse, length_singleton] at hl
  have ht : (l.take (l.length - i)).drop (l.length - i - 2) =
      (l.drop (l.length - i - 2)).take 2 := by
    rw [drop_take, show l.length - i - (l.length - i - 2) = 2 by omega]
  rw [← ht, h, show l.length - i - 2 = rest.reverse.length by simp; omega]
  simp

/-- A list with the position `k + 2` is `L ++ x :: y :: z :: R` with `L` of length `k`. -/
lemma exists_eq_append_cons_cons_cons {l : List α} {k : ℕ} (h : k + 2 < l.length) :
    ∃ L x y z R, l = L ++ x :: y :: z :: R ∧ L.length = k := by
  obtain ⟨x, y, z, R, hR⟩ : ∃ x y z R, l.drop k = x :: y :: z :: R := by
    match hd : l.drop k with
    | x :: y :: z :: R => exact ⟨x, y, z, R, rfl⟩
    | [] | [_] | [_, _] => have := congrArg length hd; simp at this; omega
  exact ⟨l.take k, x, y, z, R, by rw [← hR, take_append_drop], by simp; omega⟩

/-! ## Ranges -/

/-- The reverse of the range from `e` to `t` is the reverse of the range from `a + 1` to `t`
followed by the reverse of the range from `e` to `a`. -/
lemma reverse_range'_eq_append_of_le {e a t : ℕ} (hea : e ≤ a) (hat : a ≤ t) :
    (range' e (t + 1 - e)).reverse =
      (range' (a + 1) (t - a)).reverse ++ (range' e (a + 1 - e)).reverse := by
  have h := range'_append_1 (s := e) (m := a + 1 - e) (n := t - a)
  rw [show e + (a + 1 - e) = a + 1 by omega, show a + 1 - e + (t - a) = t + 1 - e by omega] at h
  rw [← reverse_append, h]

/-! ## Boolean tests of all elements -/

/-- Folding `&&` over the values of a test is the conjunction of the test over the list. -/
lemma foldl_and_eq_and_all (g : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun b a => b && g a) b = (b && l.all g) := by
  induction l generalizing b <;> simp [*, Bool.and_assoc]

/-- A test of both of two conditions on all elements is the two tests. -/
lemma all_and (p q : α → Bool) (l : List α) :
    (l.all fun a => p a && q a) = (l.all p && l.all q) := by
  rw [Bool.eq_iff_iff]
  simp [forall_and]

/-- A test of a list of options that fails on `none`: all are `some`, and the values pass. -/
lemma all_any_eq_all_isSome_and_all_reduceOption (q : α → Bool) (l : List (Option α)) :
    (l.all fun o => o.any q) = (l.all (·.isSome) && l.reduceOption.all q) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o <;>
      simp [reduceOption_cons_of_some, reduceOption_cons_of_none, ih, Bool.and_left_comm]

/-- A test of all elements of a list can be made group by group, for the groups of the elements
with the same key. -/
lemma all_dedup_map_filter {κ : Type*} [DecidableEq κ] (key : α → κ) (p : α → Bool)
    (l : List α) :
    ((l.map key).dedup.all fun k => (l.filter fun x => key x = k).all p) = l.all p := by
  rw [Bool.eq_iff_iff]
  simp only [all_eq_true, mem_dedup, mem_map, mem_filter, decide_eq_true_eq]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩ x ⟨hx, rfl⟩, fun h _ _ x hx => h x hx.1⟩

end List
