/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.WordPerm

/-! # Reduced crossing words

A crossing word `v : List (Fin (n - 1))` (read from right to left, as in `NormalWord.lean`) is
reduced if no two strands cross twice in it. This file defines the reduced words by the permutation
`KLRW.wordPerm v` of the positions of the strands (`WordPerm.lean`), and proves the combinatorial
facts about the normal words that the change of reduced words needs.

## Main definitions

* `KLRW.IsLeftAscent π k`: the strands that `π` brings to the positions `k` and `k + 1` are in
  their original order, so that a crossing at `k` on top of a word of permutation `π` crosses two
  strands that have not crossed yet.
* `KLRW.IsReducedWord v`: no two strands cross twice in `v`.

## Main results

* `KLRW.isLeftAscent_cyclePerm_mul_iff_of_lt`, `KLRW.isLeftAscent_cyclePerm_mul_of_succ_eq`,
  `KLRW.not_isLeftAscent_cyclePerm_mul_self`, `KLRW.isLeftAscent_cyclePerm_mul_iff_of_gt`: how
  a crossing at `k` on top of a normal word `cycleWord j m ++ w` meets the cycle word, in the four
  cases `k + 1 < j`, `k + 1 = j`, `k = j` and `j < k`.
* `KLRW.isReducedWord_append_of_blocks`: for a decomposition of the positions into consecutive
  blocks, a reduced word of a shuffle that keeps the order inside the blocks, on top of a reduced
  word of a permutation that preserves the blocks, is reduced.
* `KLRW.IsNormalWord.eq_of_wordPerm_eq`: a normal word is determined by its permutation (the
  Lehmer code of a permutation determines it).
-/

@[expose] public section

namespace KLRW

/-! ## Left ascents and reduced words -/

section Reduced

variable {n : ℕ}

/-- The crossing at `k` is a left ascent of the permutation `π`: the strands that `π` brings to
the positions `k` and `k + 1` started in this order, `π⁻¹ k < π⁻¹ (k + 1)`. A crossing at `k` on
top of a word of permutation `π` then crosses two strands that have not crossed yet. -/
def IsLeftAscent (π : Equiv.Perm (Fin n)) (k : Fin (n - 1)) : Prop :=
  π⁻¹ (adjLeft k) < π⁻¹ (adjRight k)

/-- `IsReducedWord v`: no two strands cross twice in the crossing word `v`. Read from the first
crossing applied (the end of the list), each crossing crosses two strands that have not crossed
yet. -/
def IsReducedWord : List (Fin (n - 1)) → Prop
  | [] => True
  | k :: w => IsReducedWord w ∧ IsLeftAscent (wordPerm w) k

@[simp] lemma isReducedWord_nil : IsReducedWord ([] : List (Fin (n - 1))) :=
  trivial

@[simp] lemma isReducedWord_cons (k : Fin (n - 1)) (w : List (Fin (n - 1))) :
    IsReducedWord (k :: w) ↔ IsReducedWord w ∧ IsLeftAscent (wordPerm w) k :=
  Iff.rfl

variable {π : Equiv.Perm (Fin n)} {m : ℕ}

/-- **A crossing to the left of a cycle word** commutes with it: it is a left ascent on top of
the cycle word if and only if it is one below it. -/
lemma isLeftAscent_cyclePerm_mul_iff_of_lt {j : ℕ} {k : Fin (n - 1)} (hkj : k.val + 1 < j) :
    IsLeftAscent (cyclePerm j m * π) k ↔ IsLeftAscent π k := by
  rw [IsLeftAscent, IsLeftAscent, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    cyclePerm_inv_apply_of_lt_left (by simp only [val_adjLeft]; omega),
    cyclePerm_inv_apply_of_lt_left (by simp only [val_adjRight]; omega)]

/-- **A crossing just left of a cycle word** extends it: it crosses the strand that the cycle
word moved, which has not crossed the strand at its left. -/
lemma isLeftAscent_cyclePerm_mul_of_succ_eq (hπ : ∀ p : Fin n, m ≤ p.val → π p = p) {j : ℕ}
    (hjm : j ≤ m) (hm : m < n) {k : Fin (n - 1)} (hkj : k.val + 1 = j) :
    IsLeftAscent (cyclePerm j m * π) k := by
  rw [IsLeftAscent, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    cyclePerm_inv_apply_of_lt_left (by simp only [val_adjLeft]; omega),
    cyclePerm_inv_apply_of_eq hjm hm (by simpa),
    π.inv_apply_eq_self_of_forall_le hπ (q := ⟨m, hm⟩) le_rfl, Fin.lt_def]
  exact val_inv_apply_lt hπ (by simp only [val_adjLeft]; omega)

/-- **A crossing at the first position of a cycle word** crosses the strand that the cycle word
moved a second time. -/
lemma not_isLeftAscent_cyclePerm_mul_self (hπ : ∀ p : Fin n, m ≤ p.val → π p = p) (hm : m < n)
    {k : Fin (n - 1)} (hkm : k.val < m) : ¬ IsLeftAscent (cyclePerm k.val m * π) k := by
  rw [IsLeftAscent, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    cyclePerm_inv_apply_of_eq hkm.le hm (by simp),
    cyclePerm_inv_apply_of_lt hm (j := k.val) (p := adjLeft k) le_rfl hkm (by simp),
    π.inv_apply_eq_self_of_forall_le hπ (q := ⟨m, hm⟩) le_rfl, Fin.lt_def, not_lt]
  exact (val_inv_apply_lt hπ hkm).le

/-- **A crossing inside a cycle word** passes it, becoming the crossing at the position to its
left. -/
lemma isLeftAscent_cyclePerm_mul_iff_of_gt {j : ℕ} (hm : m < n) {k' k : Fin (n - 1)}
    (hk : k'.val + 1 = k.val) (hjk : j ≤ k'.val) (hkm : k.val < m) :
    IsLeftAscent (cyclePerm j m * π) k ↔ IsLeftAscent π k' := by
  rw [IsLeftAscent, IsLeftAscent, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    cyclePerm_inv_apply_of_lt hm (p := adjLeft k') hjk (by simp only [val_adjLeft]; omega)
      (by simp [hk]),
    cyclePerm_inv_apply_of_lt hm (p := adjRight k') (by simp only [val_adjRight]; omega)
      (by simp only [val_adjRight]; omega) (by simp [hk])]

end Reduced

/-! ## Block decompositions

Let the positions be cut into consecutive blocks, given by a monotone function `blk` that sends
each position to its block. A permutation `β` that preserves the blocks, followed by a shuffle `τ`
that keeps the order inside each block, has a reduced word: a reduced word of `τ` on top of a
reduced word of `β`. Indeed `β` only crosses strands in the same block and `τ` only strands in
different blocks, so no two strands cross twice. -/

section Blocks

variable {n : ℕ} {α : Type*} [PartialOrder α] {blk : Fin n → α}

omit [PartialOrder α] in
/-- The inverse of a permutation that preserves the blocks preserves them. -/
lemma blk_inv_apply {β : Equiv.Perm (Fin n)} (hβ : ∀ p, blk (β p) = blk p) (p : Fin n) :
    blk (β⁻¹ p) = blk p := by
  simpa using (hβ (β⁻¹ p)).symm

omit [PartialOrder α] in
/-- If `s_k ∘ τ` keeps the order inside the blocks and `k` is a left ascent of `τ`, then `τ` keeps
the order inside the blocks: the crossing at `k` does not undo an inversion. -/
lemma lt_of_adjSwap_mul_lt {τ : Equiv.Perm (Fin n)} {k : Fin (n - 1)} (hasc : IsLeftAscent τ k)
    (hτ : ∀ p q, p < q → blk p = blk q → (adjSwap k * τ) p < (adjSwap k * τ) q) {p q : Fin n}
    (hpq : p < q) (hb : blk p = blk q) : τ p < τ q := by
  have h := hτ p q hpq hb
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
  by_cases hk : τ p = adjRight k ∧ τ q = adjLeft k
  · refine absurd hasc (not_lt.mpr (le_of_lt ?_))
    rw [← hk.1, ← hk.2]
    simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hpq
  · rw [Fin.lt_def, adjSwap_val, adjSwap_val] at h
    rw [Fin.lt_def]
    simp only [Fin.ext_iff, val_adjLeft, val_adjRight] at hk
    split_ifs at h <;> omega

/-- If `k` is a left ascent of `τ` and `s_k ∘ τ` still keeps the order inside the blocks, the
crossing at `k` crosses two strands of different blocks, whose order a permutation `β` that
preserves the blocks does not change: `k` is a left ascent of `τ ∘ β`. -/
lemma isLeftAscent_mul_of_blocks (hblk : Monotone blk) {τ β : Equiv.Perm (Fin n)}
    {k : Fin (n - 1)} (hasc : IsLeftAscent τ k)
    (hτ : ∀ p q, p < q → blk p = blk q → (adjSwap k * τ) p < (adjSwap k * τ) q)
    (hβ : ∀ p, blk (β p) = blk p) : IsLeftAscent (τ * β) k := by
  rw [IsLeftAscent, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hb : blk (τ⁻¹ (adjLeft k)) = blk (τ⁻¹ (adjRight k))
  · have h := hτ _ _ hasc hb
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, adjSwap_adjLeft,
      adjSwap_adjRight, Fin.lt_def, val_adjLeft, val_adjRight] at h
    omega
  · refine hblk.reflect_lt ?_
    rw [blk_inv_apply hβ, blk_inv_apply hβ]
    exact lt_of_le_of_ne (hblk hasc.le) hb

/-- **Shuffles on top of permutations of the blocks are reduced.** If `u` is a reduced word whose
permutation keeps the order inside each block and `u'` a reduced word whose permutation preserves
the blocks, then `u ++ u'` is reduced. -/
theorem isReducedWord_append_of_blocks (hblk : Monotone blk) {u u' : List (Fin (n - 1))}
    (hu : IsReducedWord u) (hu' : IsReducedWord u')
    (hτ : ∀ p q, p < q → blk p = blk q → wordPerm u p < wordPerm u q)
    (hβ : ∀ p, blk (wordPerm u' p) = blk p) : IsReducedWord (u ++ u') := by
  induction u with
  | nil => exact hu'
  | cons k u ih =>
    rw [wordPerm_cons] at hτ
    rw [List.cons_append, isReducedWord_cons, wordPerm_append]
    exact ⟨ih hu.1 fun p q hpq hb => lt_of_adjSwap_mul_lt hu.2 hτ hpq hb,
      isLeftAscent_mul_of_blocks hblk hu.2 hτ hβ⟩

end Blocks

/-! ## Normal words are determined by their permutations -/

namespace IsNormalWord

variable {n m : ℕ} {v : List (Fin (n - 1))}

/-- **A normal word is determined by its permutation.** The last cycle word of a normal word on
`m + 1` strands is determined by where the permutation sends position `m`; this is the
injectivity of the Lehmer code. -/
theorem eq_of_wordPerm_eq {v' : List (Fin (n - 1))} (hv : IsNormalWord m v)
    (hv' : IsNormalWord m v') (h : wordPerm v = wordPerm v') : v = v' := by
  induction hv generalizing v' with
  | zero => exact hv'.eq_nil_of_zero.symm
  | succ j hj hm hw ih =>
    obtain ⟨j', w', hj', -, hw', rfl⟩ := hv'.exists_cycleWord_append
    have hval := congrArg (fun π => (π ⟨_, hm⟩).val) h
    simp only [wordPerm_append, Equiv.Perm.mul_apply,
      hw.wordPerm_apply_of_le (p := ⟨_, hm⟩) le_rfl, hw'.wordPerm_apply_of_le (p := ⟨_, hm⟩) le_rfl,
      wordPerm_cycleWord, val_cyclePerm_apply hj hm, val_cyclePerm_apply hj' hm] at hval
    subst hval
    rw [ih hw' (mul_left_cancel (by simpa only [wordPerm_append] using h))]

end IsNormalWord

end KLRW
