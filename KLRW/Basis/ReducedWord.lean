/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Independence

/-! # Reduced crossing words

A crossing word `v : List (Fin (n - 1))` (read from right to left, as in `NormalWord.lean`)
permutes the positions of the strands. This file defines this permutation and the reduced words,
in which no two strands cross twice, and proves the combinatorial facts about the normal words
that the change of reduced words needs.

## Main definitions

* `KLRW.wordPerm v`: the permutation of the positions of the strands by the crossing word `v`:
  the strand that starts at position `p` ends at position `wordPerm v p`.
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
* `KLRW.strandSeq_strandGenSeqEnd_map_cross`: a word of crossings that never crosses two red
  strands permutes the strands of the object by its permutation.
-/

@[expose] public section

namespace KLRW

/-! ## The permutation of a crossing word -/

section WordPerm

variable {n : ℕ}

/-- The permutation `adjSwap k` determines the crossing `k`. -/
lemma adjSwap_injective : Function.Injective (adjSwap (n := n)) := by
  intro k l h
  have := congrArg Fin.val (Equiv.congr_fun h (adjLeft k))
  rw [adjSwap_adjLeft, adjSwap_val, val_adjRight, val_adjLeft] at this
  split_ifs at this <;> exact Fin.ext (by omega)

/-- The permutation of the positions of the strands by the crossing word `v`: the strand that
starts at position `p` ends at position `wordPerm v p`. It is the product $s_{k_1} ⋯ s_{k_r}$ of
the transpositions of the crossings `v = [k₁, …, k_r]`. -/
def wordPerm (v : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (v.map adjSwap).prod

@[simp] lemma wordPerm_nil : wordPerm ([] : List (Fin (n - 1))) = 1 :=
  rfl

@[simp] lemma wordPerm_cons (k : Fin (n - 1)) (v : List (Fin (n - 1))) :
    wordPerm (k :: v) = adjSwap k * wordPerm v :=
  List.prod_cons

@[simp] lemma wordPerm_append (u v : List (Fin (n - 1))) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm]

lemma wordPerm_cycleWord (j m : ℕ) :
    wordPerm (cycleWord j m : List (Fin (n - 1))) = cyclePerm j m :=
  rfl

/-- A crossing word fixes the positions that none of its crossings involves. -/
lemma wordPerm_apply_of_forall {v : List (Fin (n - 1))} {p : Fin n}
    (h : ∀ l ∈ v, p.val < l.val ∨ l.val + 1 < p.val) : wordPerm v p = p := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    have hl := h l List.mem_cons_self
    rw [wordPerm_cons, Equiv.Perm.mul_apply, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]
    exact adjSwap_apply_of_ne l (by rw [ne_eq, Fin.ext_iff, val_adjLeft]; omega)
      (by rw [ne_eq, Fin.ext_iff, val_adjRight]; omega)

/-- A swap commutes with a crossing word all of whose crossings are far from it. -/
lemma adjSwap_mul_wordPerm_comm {k : Fin (n - 1)} {v : List (Fin (n - 1))}
    (h : ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    adjSwap k * wordPerm v = wordPerm v * adjSwap k := by
  induction v with
  | nil => simp
  | cons l v ih =>
    have hkl : adjSwap k * adjSwap l = adjSwap l * adjSwap k :=
      Equiv.ext fun p => adjSwap_comm_of_far (h l List.mem_cons_self) p
    rw [wordPerm_cons, ← mul_assoc, hkl, mul_assoc,
      ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'), mul_assoc]

/-- The braid relation for the swaps at two adjacent positions `k'` and `k = k' + 1`. -/
lemma adjSwap_mul_adjSwap_mul_adjSwap {k' k : Fin (n - 1)} (hk : k'.val + 1 = k.val) :
    adjSwap k * adjSwap k' * adjSwap k = adjSwap k' * adjSwap k * adjSwap k' := by
  have := k.isLt
  have hL : braidCrossLeft (⟨k'.val, by omega⟩ : Fin (n - 2)) = k' := Fin.ext rfl
  have hR : braidCrossRight (⟨k'.val, by omega⟩ : Fin (n - 2)) = k := Fin.ext (by simp [hk])
  ext1 p
  simpa only [Equiv.Perm.mul_apply, hL, hR] using (adjSwap_braid ⟨k'.val, by omega⟩ p).symm

/-- A swap to the left of a cycle word commutes with it. -/
lemma adjSwap_mul_cyclePerm_of_lt {j m : ℕ} {k : Fin (n - 1)} (hkj : k.val + 1 < j) :
    adjSwap k * cyclePerm j m = cyclePerm j m * adjSwap k :=
  adjSwap_mul_wordPerm_comm fun _ hl => .inl (by have := (mem_cycleWord.mp hl).1; omega)

/-- A swap inside a cycle word passes it with one braid relation, becoming the swap one position
to the left. -/
lemma adjSwap_mul_cyclePerm_of_gt {j m : ℕ} {k' k : Fin (n - 1)} (hk : k'.val + 1 = k.val)
    (hjk : j ≤ k'.val) (hkm : k.val < m) :
    adjSwap k * cyclePerm j m = cyclePerm j m * adjSwap k' := by
  have hB : wordPerm (cycleWord (k.val + 1) m) * adjSwap k' =
      adjSwap k' * wordPerm (cycleWord (k.val + 1) m) :=
    (adjSwap_mul_wordPerm_comm fun _ hl => .inl (by have := (mem_cycleWord.mp hl).1; omega)).symm
  rw [← wordPerm_cycleWord, cycleWord_eq_append_cons_cons hk hjk hkm, wordPerm_append,
    wordPerm_cons, wordPerm_cons, ← mul_assoc, adjSwap_mul_wordPerm_comm fun _ hl => .inr (by
      have := (mem_cycleWord.mp hl).2; omega)]
  simp only [mul_assoc, hB]
  rw [← mul_assoc (adjSwap k), ← mul_assoc (adjSwap k * adjSwap k'),
    adjSwap_mul_adjSwap_mul_adjSwap hk]
  simp only [mul_assoc]

/-- A cycle permutation fixes the positions to the left of its cycle. -/
lemma cyclePerm_apply_of_lt {j m : ℕ} {p : Fin n} (hp : p.val < j) : cyclePerm j m p = p :=
  wordPerm_apply_of_forall fun l hl => .inl (by have := (mem_cycleWord.mp hl).1; omega)

/-- `cyclePerm j m` moves each position `p` with `j ≤ p < m` one step to the right. -/
lemma val_cyclePerm_apply_of_lt {j m : ℕ} (hm : m < n) {p : Fin n} (hjp : j ≤ p.val)
    (hpm : p.val < m) : (cyclePerm j m p).val = p.val + 1 := by
  have hcyc : (cycleWord j m : List (Fin (n - 1))) =
      cycleWord j p.val ++ ⟨p.val, by omega⟩ :: cycleWord (p.val + 1) m := by
    rw [← cycleWord_eq_cons (k := ⟨p.val, by omega⟩) hpm, cycleWord_append hjp hpm.le]
  have hs : adjSwap (⟨p.val, by omega⟩ : Fin (n - 1)) p = ⟨p.val + 1, by omega⟩ :=
    Fin.ext (by rw [adjSwap_val]; simp)
  rw [← wordPerm_cycleWord, hcyc, wordPerm_append, wordPerm_cons, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, wordPerm_cycleWord (n := n) (p.val + 1) m,
    cyclePerm_apply_of_lt (Nat.lt_succ_self _), hs,
    wordPerm_apply_of_forall fun l hl => .inr (by
      have := (mem_cycleWord.mp hl).2
      dsimp only
      omega)]

end WordPerm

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

/-- A permutation that fixes the positions `≥ m` maps the positions `< m` to positions `< m`. -/
lemma _root_.Equiv.Perm.val_apply_lt_of_forall_le (hπ : ∀ p : Fin n, m ≤ p.val → π p = p)
    {q : Fin n} (hq : q.val < m) : (π q).val < m := by
  by_contra h
  rw [π.injective (hπ _ (not_lt.mp h))] at h
  exact h hq

/-- The inverse of a permutation that fixes the positions `≥ m` fixes them. -/
lemma _root_.Equiv.Perm.inv_apply_eq_self_of_forall_le
    (hπ : ∀ p : Fin n, m ≤ p.val → π p = p) {q : Fin n} (hq : m ≤ q.val) : π⁻¹ q = q :=
  Equiv.Perm.inv_eq_iff_eq.mpr (hπ q hq).symm

/-- The inverse of a permutation that fixes the positions `≥ m` maps the positions `< m` to
positions `< m`. -/
lemma val_inv_apply_lt (hπ : ∀ p : Fin n, m ≤ p.val → π p = p) {q : Fin n} (hq : q.val < m) :
    (π⁻¹ q).val < m :=
  π⁻¹.val_apply_lt_of_forall_le (fun _ => π.inv_apply_eq_self_of_forall_le hπ) hq

/-- The inverse of `cyclePerm j m` maps `j` to `m`. -/
lemma cyclePerm_inv_apply_of_eq {j : ℕ} (hjm : j ≤ m) (hm : m < n) {q : Fin n}
    (hq : q.val = j) : (cyclePerm j m)⁻¹ q = ⟨m, hm⟩ :=
  Equiv.Perm.inv_eq_iff_eq.mpr (Fin.ext (by rw [val_cyclePerm_apply hjm hm, hq]))

/-- The inverse of `cyclePerm j m` maps `p + 1` to `p` for `j ≤ p < m`. -/
lemma cyclePerm_inv_apply_of_lt {j : ℕ} (hm : m < n) {p q : Fin n} (hjp : j ≤ p.val)
    (hpm : p.val < m) (hq : q.val = p.val + 1) : (cyclePerm j m)⁻¹ q = p :=
  Equiv.Perm.inv_eq_iff_eq.mpr (Fin.ext (by rw [val_cyclePerm_apply_of_lt hm hjp hpm, hq]))

lemma cyclePerm_inv_apply_of_lt_left {j : ℕ} {q : Fin n} (hq : q.val < j) :
    (cyclePerm j m)⁻¹ q = q :=
  Equiv.Perm.inv_eq_iff_eq.mpr (cyclePerm_apply_of_lt hq).symm

/-- The inverse of `cyclePerm a m` keeps the positions `p < a` and moves the positions `a < p ≤ m`
one step to the left. -/
lemma val_cyclePerm_inv_apply_of_ne {a : ℕ} (hm : m < n) {p : Fin n} (hpa : p.val ≠ a)
    (hpm : p.val ≤ m) :
    ((cyclePerm a m)⁻¹ p).val = if p.val < a then p.val else p.val - 1 := by
  split_ifs with h
  · rw [cyclePerm_inv_apply_of_lt_left h]
  · rw [cyclePerm_inv_apply_of_lt (p := ⟨p.val - 1, by omega⟩) hm (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)]

/-- For the last position `ℓ`, the inverse of `cyclePerm a ℓ` keeps the order of the positions
other than `a`. -/
lemma cyclePerm_inv_lt_iff {a : ℕ} {ℓ : Fin n} (hℓ : ℓ.val + 1 = n) {p q : Fin n}
    (hp : p.val ≠ a) (hq : q.val ≠ a) :
    (cyclePerm a ℓ.val)⁻¹ p < (cyclePerm a ℓ.val)⁻¹ q ↔ p < q := by
  rw [Fin.lt_def, Fin.lt_def, val_cyclePerm_inv_apply_of_ne ℓ.isLt hp (by omega),
    val_cyclePerm_inv_apply_of_ne ℓ.isLt hq (by omega)]
  split_ifs <;> omega

/-- If `σ` fixes the last position `ℓ`, its inverse maps the other positions to the left
of `ℓ`. -/
lemma inv_apply_lt_last {ℓ : Fin n} {σ : Equiv.Perm (Fin n)} (hℓ : ℓ.val + 1 = n)
    (hσ : σ ℓ = ℓ) {p : Fin n} (hp : p ≠ ℓ) : σ⁻¹ p < ℓ := by
  have h : σ⁻¹ p ≠ ℓ := fun h => hp ((Equiv.Perm.inv_eq_iff_eq.1 h).trans hσ)
  rw [ne_eq, Fin.ext_iff] at h
  exact Fin.lt_def.2 (by omega)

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

/-- A normal word on the first `m` strands fixes the positions `≥ m`. -/
lemma wordPerm_apply_of_le (hv : IsNormalWord m v) {p : Fin n} (hp : m ≤ p.val) :
    wordPerm v p = p :=
  wordPerm_apply_of_forall fun _ hl => .inr (by have := hv.val_add_one_lt hl; omega)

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

/-! ## The strands at the top of a word of crossings -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- A word of crossings that never crosses two red strands permutes the strands of `X` by its
permutation: the strand at position `p` at the top is the strand of `X` at the position
`(wordPerm u)⁻¹ p`. -/
lemma strandSeq_strandGenSeqEnd_map_cross {X : KLRWObject P} {u : List (Fin (P.numStrands - 1))}
    (h : X.IsCrossable u) :
    (strandGenSeqEnd X (u.map .cross)).strandSeq = X.strandSeq ∘ ⇑(wordPerm u)⁻¹ := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    rw [List.map_cons, strandGenSeqEnd_cons, StrandGenOp.apply_cross,
      KLRWObject.afterCross_strandSeq _ h.2, ih h.1]
    funext p
    simp [adjSwap, Equiv.swap_inv]

/-- Two words of crossings with the same permutation that never cross two red strands take `X` to
the same object. -/
lemma strandGenSeqEnd_map_cross_congr {X : KLRWObject P} {v w : List (Fin (P.numStrands - 1))}
    (hv : X.IsCrossable v) (hw : X.IsCrossable w) (h : wordPerm v = wordPerm w) :
    strandGenSeqEnd X (v.map .cross) = strandGenSeqEnd X (w.map .cross) := by
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross hv, strandSeq_strandGenSeqEnd_map_cross hw, h]

variable {W : KLRWObject P} {q : Fin P.numStrands} in
/-- A black strand can move left across all strands. -/
lemma KLRWObject.isCrossable_cycleWord (hq : (W.strandSeq q).color = .black) (a : ℕ) :
    W.IsCrossable (cycleWord a q.val) := by
  obtain h | h := le_total q.val a
  · simp [cycleWord_eq_nil_of_le h]
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ a ha ih =>
    have ha' : a < P.numStrands - 1 := by omega
    rw [cycleWord_eq_cons (k := ⟨a, ha'⟩) ha, KLRWObject.isCrossable_cons]
    refine ⟨ih, fun hr => ?_⟩
    have hr' := hr.2
    rw [strandSeq_strandGenSeqEnd_map_cross ih, Function.comp_apply, wordPerm_cycleWord,
      cyclePerm_inv_apply_of_eq ha q.isLt (by simp), hq] at hr'
    exact absurd hr' (by simp)

end KLRW
