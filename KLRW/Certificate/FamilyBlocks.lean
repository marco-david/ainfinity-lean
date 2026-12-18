/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Family
public import KLRW.Basis.ReducedWord
public import KLRW.Straightening.Interpretation
public import Mathlib.Data.List.Sort

/-! # Lists cut into blocks

The combinatorics of lists behind the check of a family witness
(`KLRW/Certificate/Family.lean`): the consecutive blocks of positions (`blockOf`), the test
`blocksPerm` of having the same entries in each block, the enumeration `blockCandidates`, and the
list `invPermList` of the inverse of the permutation of a crossing word. It begins with general
lemmas about lists (`List.Pairwise.sublist_range`, `List.drop_range`, `List.getD_ofFn`, …) and
about `KLRW.Straightening.swapAdj` (`KLRW.Straightening.swapAdj_perm`, ...).

## Main results

* `KLRW.Certificate.blockOf_mono`: the blocks are consecutive.
* `KLRW.Certificate.blocksPerm_endState_map_cross`: crossings inside the blocks do not change the
  entries of a block.
* `KLRW.Certificate.mem_blockCandidates`: completeness of the enumeration `blockCandidates`.
* `KLRW.Certificate.blocksSublist_map_range`: if `g` is increasing on each block, the blocks of
  `(F ∘ g) 0, (F ∘ g) 1, …` are sublists of `F 0, F 1, …`.
* `KLRW.Certificate.invPermList_map_val`: `invPermList` is the list of the values of the inverse
  of `KLRW.wordPerm`.
-/

@[expose] public section

namespace List

variable {α : Type*}

/-- A list cut after `b` entries, with both parts replaced by lists of the same lengths. -/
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

end List

namespace KLRW.Straightening

/-! ## Swapping neighbouring entries -/

variable {α : Type*}

lemma swapAdj_nil (k : ℕ) : swapAdj k ([] : List α) = [] := by
  cases k <;> rfl

lemma swapAdj_perm : ∀ (k : ℕ) (l : List α), (swapAdj k l).Perm l
  | 0, a :: b :: l => List.Perm.swap a b l
  | k + 1, a :: l => (swapAdj_perm k l).cons a
  | 0, [] => .refl _
  | 0, [_] => .refl _
  | _ + 1, [] => .refl _

lemma length_swapAdj (k : ℕ) (l : List α) : (swapAdj k l).length = l.length :=
  (swapAdj_perm k l).length_eq

/-- A swap after the first `b` entries does not change them. -/
lemma swapAdj_add (k : ℕ) : ∀ (b : ℕ) (l : List α),
    swapAdj (b + k) l = l.take b ++ swapAdj k (l.drop b)
  | 0, l => by simp
  | b + 1, [] => by simp [swapAdj_nil]
  | b + 1, a :: l => by
    rw [show b + 1 + k = (b + k) + 1 by omega]
    simp only [swapAdj, swapAdj_add k b l, List.take_succ_cons, List.drop_succ_cons,
      List.cons_append]

/-- A swap among the first `b` entries does not change the entries after them. -/
lemma swapAdj_eq_of_lt : ∀ (k b : ℕ) (l : List α), k + 1 < b →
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

end KLRW.Straightening

namespace KLRW.Certificate

open KLRW.Straightening

/-! ## Blocks of positions -/

lemma blockOf_cons (b : ℕ) (bs : List ℕ) (p : ℕ) :
    blockOf (b :: bs) p = if p < b then 0 else blockOf bs (p - b) + 1 :=
  rfl

lemma blockOf_add_cons (b : ℕ) (bs : List ℕ) (p : ℕ) :
    blockOf (b :: bs) (b + p) = blockOf bs p + 1 := by
  simp only [blockOf_cons, show ¬b + p < b by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- **The blocks are consecutive**: the block of a position is monotone in the position. -/
theorem blockOf_mono : ∀ blocks : List ℕ, Monotone (blockOf blocks)
  | [], _, _, _ => le_rfl
  | b :: bs, p, q, hpq => by
    rw [blockOf_cons, blockOf_cons]
    split_ifs with hp hq
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact Nat.succ_le_succ (blockOf_mono bs (Nat.sub_le_sub_right hpq b))


/-! ## The same entries in each block -/

section BlocksPerm

variable {α : Type*} [DecidableEq α]

lemma blocksPerm_cons (b : ℕ) (bs : List ℕ) (l l' : List α) :
    blocksPerm (b :: bs) l l' = true ↔
      (l.take b).Perm (l'.take b) ∧ blocksPerm bs (l.drop b) (l'.drop b) = true := by
  simp [blocksPerm, List.isPerm_iff]

lemma blocksPerm_refl : ∀ (blocks : List ℕ) (l : List α), blocksPerm blocks l l = true
  | [], _ => rfl
  | b :: bs, l => (blocksPerm_cons b bs l l).2 ⟨.refl _, blocksPerm_refl bs _⟩

lemma blocksPerm_symm : ∀ {blocks : List ℕ} {l l' : List α}, blocksPerm blocks l l' = true →
    blocksPerm blocks l' l = true
  | [], _, _, _ => rfl
  | b :: bs, _, _, h => by
    rw [blocksPerm_cons] at h ⊢
    exact ⟨h.1.symm, blocksPerm_symm h.2⟩

lemma blocksPerm_trans : ∀ {blocks : List ℕ} {l l' l'' : List α}, blocksPerm blocks l l' = true →
    blocksPerm blocks l' l'' = true → blocksPerm blocks l l'' = true
  | [], _, _, _, _, _ => rfl
  | b :: bs, _, _, _, h, h' => by
    rw [blocksPerm_cons] at h h' ⊢
    exact ⟨h.1.trans h'.1, blocksPerm_trans h.2 h'.2⟩

/-- Swapping two neighbouring entries in the same block does not change the entries of a
block. -/
theorem blocksPerm_swapAdj : ∀ {blocks : List ℕ} {k : ℕ} (l : List α),
    blockOf blocks k = blockOf blocks (k + 1) → blocksPerm blocks (swapAdj k l) l = true
  | [], _, _, _ => rfl
  | b :: bs, k, l, hk => by
    rw [blocksPerm_cons]
    by_cases hkb : k + 1 < b
    · obtain ⟨h1, h2⟩ := List.take_drop_append_of_length_eq (A := swapAdj k (l.take b))
        (R := l.drop b) (length_swapAdj _ _) rfl
      rw [swapAdj_eq_of_lt k b l hkb, h1, h2]
      exact ⟨swapAdj_perm _ _, blocksPerm_refl _ _⟩
    · have hbk : b ≤ k := by
        by_contra h
        simp only [blockOf_cons, show k < b by omega, hkb, ↓reduceIte] at hk
        omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbk
      obtain ⟨h1, h2⟩ := List.take_drop_append_of_length_eq (A := l.take b)
        (R := swapAdj k (l.drop b)) rfl (length_swapAdj _ _)
      rw [swapAdj_add, h1, h2]
      refine ⟨.refl _, blocksPerm_swapAdj _ ?_⟩
      rwa [show b + k + 1 = b + (k + 1) by omega, blockOf_add_cons, blockOf_add_cons,
        Nat.add_right_cancel_iff] at hk

variable {V : Type*} [DecidableEq V] {numRed : ℕ}

/-- **Crossings inside the blocks do not change the strands of a block.** -/
theorem blocksPerm_endState_map_cross {blocks : List ℕ} (st : List (StrandData V numRed))
    {w : List ℕ} (hw : ∀ k ∈ w, blockOf blocks k = blockOf blocks (k + 1)) :
    blocksPerm blocks (endState st (w.map .cross)) st = true := by
  induction w with
  | nil => exact blocksPerm_refl _ _
  | cons k w ih =>
    rw [List.map_cons, endState_cons]
    have ih' := ih fun l hl => hw l (List.mem_cons_of_mem k hl)
    simp only [RawGen.apply]
    split_ifs
    · exact ih'
    · exact blocksPerm_trans (blocksPerm_swapAdj _ (hw k List.mem_cons_self)) ih'

end BlocksPerm

/-! ## The enumeration of the candidates -/

section Candidates

variable {α : Type*}

/-- The consecutive blocks of the sizes `blocks` of the list `l` are sublists of `X`. -/
def BlocksSublist : List ℕ → List α → List α → Prop
  | [], _, _ => True
  | b :: bs, l, X => List.Sublist (l.take b) X ∧ BlocksSublist bs (l.drop b) X

/-- **Completeness of the candidates.** A list whose blocks are sublists of `X` with the same
entries as the blocks of `l` is a candidate. -/
theorem mem_blockCandidates [DecidableEq α] (X : List α) : ∀ (blocks : List ℕ) (l st : List α),
    st.length = blocks.sum → blocksPerm blocks st l = true → BlocksSublist blocks st X →
      st ∈ blockCandidates X blocks l
  | [], _, st, hst, _, _ => by
    rw [List.length_eq_zero_iff.1 hst]
    exact List.mem_singleton_self _
  | b :: bs, l, st, hst, hp, hs => by
    rw [blocksPerm_cons] at hp
    rw [List.sum_cons] at hst
    simp only [blockCandidates, List.mem_flatMap, List.mem_filter, List.mem_sublistsLen,
      List.mem_map, List.isPerm_iff]
    refine ⟨st.take b, ⟨⟨hs.1, ?_⟩, hp.1⟩, st.drop b, mem_blockCandidates X bs _ _ ?_ hp.2 hs.2,
      List.take_append_drop _ _⟩
    · rw [List.length_take]
      omega
    · rw [List.length_drop]
      omega

/-- Blocks that are sublists after an injective map are sublists. -/
lemma blocksSublist_of_map {β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {blocks : List ℕ} {l X : List α}, BlocksSublist blocks (l.map f) (X.map f) →
      BlocksSublist blocks l X
  | [], _, _, _ => trivial
  | b :: bs, l, X, h => by
    refine ⟨?_, blocksSublist_of_map hf (by rw [List.map_drop]; exact h.2)⟩
    obtain ⟨l', hl', he⟩ := List.sublist_map_iff.1 h.1
    rw [← List.map_take] at he
    rwa [List.map_injective_iff.2 hf he]

/-- **The blocks of a map that is increasing on each block are sublists.** If `g` is increasing
on each block of the positions below `m` and has values below `N`, the blocks of the list
`(F ∘ g) 0, …, (F ∘ g) (m - 1)` are sublists of `F 0, …, F (N - 1)`. -/
theorem blocksSublist_map_range {β : Type*} (F : ℕ → β) : ∀ (blocks : List ℕ) (g : ℕ → ℕ)
    (m N : ℕ), (∀ p q, p < q → q < m → blockOf blocks p = blockOf blocks q → g p < g q) →
      (∀ p < m, g p < N) →
        BlocksSublist blocks ((List.range m).map (F ∘ g)) ((List.range N).map F)
  | [], _, _, _, _, _ => trivial
  | b :: bs, g, m, N, hg, hN => by
    refine ⟨?_, ?_⟩
    · rw [← List.map_take, List.take_range, ← List.map_map]
      refine (List.Pairwise.sublist_range ?_ fun x hx => ?_).map F
      · refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {p q} hp hq hpq => ?_)
        rw [List.mem_range] at hp hq
        exact hg _ _ hpq (by omega) (by simp only [blockOf_cons, show p < b by omega,
          show q < b by omega, ↓reduceIte])
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact hN p (by rw [List.mem_range] at hp; omega)
    · rw [← List.map_drop, List.drop_range, List.map_map]
      refine blocksSublist_map_range F bs (g ∘ (b + ·)) (m - b) N (fun p q hpq hq h => ?_)
        fun p hp => hN (b + p) (by omega)
      refine hg (b + p) (b + q) (by omega) (by omega) ?_
      rw [blockOf_add_cons, blockOf_add_cons, h]

end Candidates

/-! ## The inverse permutation of a crossing word -/

/-- `invPermList` is the list of the values of the inverse of the permutation of the word. -/
theorem invPermList_map_val {n : ℕ} (w : List (Fin (n - 1))) :
    invPermList n (w.map (·.val)) = List.ofFn fun p => ((wordPerm w)⁻¹ p).val := by
  induction w with
  | nil => exact List.range_eq_ofFn_val n
  | cons k w ih =>
    change swapAdj k.val (invPermList n (w.map (·.val))) = _
    rw [ih, swapAdj_ofFn]
    congr 1

end KLRW.Certificate
