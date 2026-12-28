/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.ReduceOption
public import Mathlib.Data.List.Sort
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
* Cuts, ranges and `List.ofFn`: `List.take_drop_append_of_length_eq`,
  `List.Pairwise.sublist_range`, `List.drop_range`, `List.getD_ofFn`,
  `List.exists_length_flatMap_take_le`.
* `List.map_foldl_eq_sum_add`: the value of a fold whose steps add something to the value.
* Filters and `List.flatMap`: `List.filter_flatMap_filter` and `List.flatMap_replicate_filter`
  leave out the keys that contribute nothing.
* `List.find?_finRange_eq_some_iff`: the search for the only position with a property.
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
  exact drop_left' (by simp only [length_append, length_take]; omega)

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
  rw [← ht, h, show l.length - i - 2 = rest.reverse.length by simp only [length_reverse]; omega]
  simp

/-- A list with the position `k + 2` is `L ++ x :: y :: z :: R` with `L` of length `k`. -/
lemma exists_eq_append_cons_cons_cons {l : List α} {k : ℕ} (h : k + 2 < l.length) :
    ∃ L x y z R, l = L ++ x :: y :: z :: R ∧ L.length = k := by
  refine ⟨l.take k, l[k], l[k + 1], l[k + 2], l.drop (k + 3), ?_, by
    simp only [length_take]; omega⟩
  rw [← drop_eq_getElem_cons, ← drop_eq_getElem_cons, ← drop_eq_getElem_cons, take_append_drop]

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

/-! ## Cuts, ranges and `List.ofFn` -/

/-- If `A` and `R` have the lengths of the two parts of `l` cut after `b` entries, then cutting
`A ++ R` after `b` entries gives back `A` and `R`. -/
lemma take_drop_append_of_length_eq {A R l : List α} {b : ℕ} (hA : A.length = (l.take b).length)
    (hR : R.length = (l.drop b).length) : (A ++ R).take b = A ∧ (A ++ R).drop b = R := by
  by_cases hb : b ≤ l.length
  · rw [List.length_take, min_eq_left hb] at hA
    exact ⟨List.take_left' hA, List.drop_left' hA⟩
  · rw [List.length_drop, show l.length - b = 0 by omega, List.length_eq_zero_iff] at hR
    subst hR
    rw [List.length_take, min_eq_right (by omega)] at hA
    simp [List.take_of_length_le (show A.length ≤ b by omega),
      List.drop_eq_nil_of_le (show A.length ≤ b by omega)]

/-- A strictly increasing list of numbers below `N` is a sublist of `List.range N`. -/
lemma Pairwise.sublist_range {l : List ℕ} {N : ℕ} (hl : l.Pairwise (· < ·))
    (hN : ∀ x ∈ l, x < N) : l.Sublist (List.range N) :=
  List.sublist_of_subperm_of_pairwise
    (hl.nodup.subperm fun x hx => List.mem_range.2 (hN x hx)) hl List.pairwise_lt_range

lemma drop_range (b m : ℕ) : (List.range m).drop b = (List.range (m - b)).map (b + ·) := by
  rw [List.range_eq_range', List.drop_range', List.range_eq_range', List.map_add_range']
  simp

lemma range_eq_ofFn_val (n : ℕ) : List.range n = List.ofFn fun p : Fin n => p.val := by
  rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range]

lemma getD_ofFn {n : ℕ} (f : Fin n → α) (d : α) {p : ℕ} (hp : p < n) :
    (List.ofFn f).getD p d = f ⟨p, hp⟩ := by
  simp [List.getD_eq_getElem?_getD, hp]

lemma map_some_eq_map_range_getElem? (l : List α) :
    l.map some = (List.range l.length).map (l[·]?) :=
  List.ext_getElem? fun p => by by_cases hp : p < l.length <;> simp [hp]

/-- Every position in `l.flatMap f` lies in the part that comes from one element of `l`. -/
lemma exists_length_flatMap_take_le {β : Type*} {f : α → List β} {l : List α} {m : ℕ}
    (hm : m < (l.flatMap f).length) : ∃ n < l.length,
      ((l.take n).flatMap f).length ≤ m ∧ m < ((l.take (n + 1)).flatMap f).length := by
  have hex : ∃ n, m < ((l.take n).flatMap f).length := ⟨l.length, by rwa [List.take_length]⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero fun h : Nat.find hex = 0 =>
    Nat.not_lt_zero m (h ▸ Nat.find_spec hex :)
  have h₁ := not_lt.1 (Nat.find_min hex (hn ▸ n.lt_succ_self))
  have h₂ := hn ▸ Nat.find_spec hex
  refine ⟨n, not_le.1 fun hle => ?_, h₁, h₂⟩
  rw [List.take_of_length_le hle] at h₁
  exact (h₁.trans_lt hm).false

/-! ## Folds -/

/-- If every step of a fold adds `g a` to the value `φ`, the fold adds the sum of the `g a`. -/
lemma map_foldl_eq_sum_add {β M : Type*} [AddCommMonoid M] (φ : β → M) {f : β → α → β}
    {g : α → M} {l : List α} (h : ∀ a ∈ l, ∀ b, φ (f b a) = g a + φ b) (b : β) :
    φ (l.foldl f b) = (l.map g).sum + φ b := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [foldl_cons, ih fun a ha => h a (mem_cons_of_mem _ ha), h a mem_cons_self, map_cons,
      sum_cons, add_assoc, add_left_comm]

end List

/-! ## Filters, `List.flatMap` and `List.find?` -/

namespace List

/-- If only the lists `f k` with the property `p` have elements with the property `q`, the other
lists can be left out before a filter by `q`. -/
lemma filter_flatMap_filter {κ : Type*} {keys : List κ} {p : κ → Bool} {α : Type*}
    {f : κ → List α} {q : α → Bool} (h : ∀ k ∈ keys, ∀ x ∈ f k, q x = true → p k = true) :
    ((keys.filter p).flatMap f).filter q = (keys.flatMap f).filter q := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    have ih := ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    rw [List.flatMap_cons, List.filter_append, ← ih, List.filter_cons]
    split_ifs with hk
    · rw [List.flatMap_cons, List.filter_append]
    · rw [List.filter_eq_nil_iff.2 fun x hx hq => hk (h k List.mem_cons_self x hx hq),
        List.nil_append]

@[deprecated (since := "2026-12-28")]
alias _root_.KLRW.Certificate.filter_flatMap_filter := List.filter_flatMap_filter

/-- Entries that are repeated `0` times can be left out. -/
lemma flatMap_replicate_filter {f : ℕ → ℕ} {q : ℕ → Bool} : ∀ {l : List ℕ},
    (∀ p ∈ l, q p = false → f p = 0) →
      ((l.filter q).flatMap fun p => List.replicate (f p) p) =
        l.flatMap fun p => List.replicate (f p) p
  | [], _ => rfl
  | p :: l, h => by
    have ih := flatMap_replicate_filter fun p' hp' => h p' (List.mem_cons_of_mem p hp')
    cases hq : q p
    · rw [List.filter_cons_of_neg (by simp [hq]), ih, List.flatMap_cons,
        h p List.mem_cons_self hq, List.replicate_zero, List.nil_append]
    · rw [List.filter_cons_of_pos hq, List.flatMap_cons, List.flatMap_cons, ih]

@[deprecated (since := "2026-12-28")]
alias _root_.KLRW.Certificate.flatMap_replicate_filter := List.flatMap_replicate_filter

/-- The search for a position with a property that at most one position has. -/
lemma find?_finRange_eq_some_iff {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ {a b}, p a → p b → a = b) {a : Fin n} :
    ((List.finRange n).find? fun a => p a) = some a ↔ p a := by
  have hs {b : Fin n} (h : ((List.finRange n).find? fun a => p a) = some b) : p b := by
    simpa using List.find?_some h
  refine ⟨hs, fun ha => ?_⟩
  cases h : (List.finRange n).find? fun a => p a with
  | none => simpa [ha] using List.find?_eq_none.1 h a (List.mem_finRange a)
  | some b => rw [hp (hs h) ha]

@[deprecated (since := "2026-12-28")]
alias _root_.KLRW.Certificate.find?_finRange_eq_some_iff := List.find?_finRange_eq_some_iff

end List
