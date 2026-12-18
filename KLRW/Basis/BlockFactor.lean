/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Inversions
public import KLRW.Basis.LehmerCode

/-! # Permutations of blocks and shuffles

Let the positions be cut into consecutive blocks, given by a monotone function `blk` that sends
each position to its block. Every permutation `π` factors uniquely as `π = β * σ`, where `β`
preserves the blocks and `σ⁻¹` is increasing on each block: `σ` is a shuffle that brings the
strands into the blocks of the target without changing their order inside a block, and `β` then
permutes the strands inside each block. A reduced word of `β` on top of a reduced word of `σ` is
reduced, and the normal word of `β` only crosses strands inside a block.

## Main definitions

* `KLRW.blockFactor hblk π`, `KLRW.shuffleFactor hblk π`: the factors `β` and `σ` of `π`.

## Main results

* `KLRW.exists_blocks_mul`, `KLRW.eq_of_mul_eq_mul_of_blocks`: existence and uniqueness of the
  factorization.
* `KLRW.IsNormalWord.blk_adjLeft_eq_blk_adjRight`, `KLRW.blk_adjLeft_eq_of_mem_normalWord`,
  `KLRW.blk_adjLeft_eq_of_mem_normalWord_blockFactor`: the normal word of a permutation that
  preserves the blocks only crosses strands inside a block.
* `KLRW.isReducedWord_append_of_target_blocks`: a reduced word of `β` on top of a reduced word of
  `σ` is reduced.
-/

@[expose] public section

namespace KLRW

variable {n : ℕ} {α : Type*} [PartialOrder α] {blk : Fin n → α}

/-! ## Permutations that preserve the blocks -/

omit [PartialOrder α] in
lemma blk_inv_apply {β : Equiv.Perm (Fin n)} (hβ : ∀ p, blk (β p) = blk p) (p : Fin n) :
    blk (β⁻¹ p) = blk p := by
  simpa using (hβ (β⁻¹ p)).symm

omit [PartialOrder α] in
/-- A swap of two positions in the same block preserves the blocks. -/
lemma blk_adjSwap_apply {k : Fin (n - 1)} (hk : blk (adjLeft k) = blk (adjRight k)) (p : Fin n) :
    blk (adjSwap k p) = blk p := by
  by_cases hl : p = adjLeft k
  · rw [hl, adjSwap_adjLeft, hk]
  by_cases hr : p = adjRight k
  · rw [hr, adjSwap_adjRight, hk]
  rw [adjSwap_apply_of_ne k hl hr]

omit [PartialOrder α] in
/-- A word that only crosses strands inside a block preserves the blocks. -/
lemma blk_wordPerm_apply {v : List (Fin (n - 1))}
    (hv : ∀ k ∈ v, blk (adjLeft k) = blk (adjRight k)) (p : Fin n) :
    blk (wordPerm v p) = blk p := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    rw [wordPerm_cons, Equiv.Perm.mul_apply, blk_adjSwap_apply (hv k List.mem_cons_self),
      ih fun l hl => hv l (List.mem_cons_of_mem _ hl)]

omit [PartialOrder α] in
/-- A permutation that preserves the blocks and is increasing on each block is the identity. -/
lemma eq_one_of_blocks {δ : Equiv.Perm (Fin n)} (hδb : ∀ p, blk (δ p) = blk p)
    (hδ : ∀ p q, p < q → blk p = blk q → δ p < δ q) : δ = 1 := by
  ext1 p
  induction p using WellFoundedLT.induction with
  | ind p ih =>
  rcases lt_trichotomy (δ p) p with h | h | h
  · exact absurd (δ.injective (ih _ h)) h.ne
  · exact h
  · have hr : δ⁻¹ p ≠ p := fun h' => h.ne' (by rw [← Equiv.Perm.eq_inv_iff_eq, h'])
    rcases lt_or_gt_of_ne hr with hr' | hr'
    · have := ih _ hr'
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
      exact absurd this.symm hr
    · have := hδ p _ hr' (blk_inv_apply hδb p).symm
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
      exact absurd h (lt_asymm this)

/-! ## Shuffles -/

omit [PartialOrder α] in
/-- If every crossing inside a block is a left ascent of `σ`, then `σ⁻¹` is increasing on pairs
of adjacent positions in a block. -/
lemma inv_lt_inv_of_succ {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ k : Fin (n - 1), blk (adjLeft k) = blk (adjRight k) → IsLeftAscent σ k)
    {r q : Fin n} (h : q.val = r.val + 1) (hb : blk r = blk q) : σ⁻¹ r < σ⁻¹ q := by
  have hL : adjLeft (⟨r.val, by omega⟩ : Fin (n - 1)) = r := Fin.ext rfl
  have hR : adjRight (⟨r.val, by omega⟩ : Fin (n - 1)) = q := Fin.ext h.symm
  have := hσ ⟨r.val, by omega⟩ (by rw [hL, hR]; exact hb)
  rwa [IsLeftAscent, hL, hR] at this

/-- If every crossing inside a block is a left ascent of `σ`, then `σ⁻¹` is increasing on each
block. -/
lemma inv_lt_inv_of_forall_isLeftAscent (hblk : Monotone blk) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ k : Fin (n - 1), blk (adjLeft k) = blk (adjRight k) → IsLeftAscent σ k)
    {p q : Fin n} (hpq : p < q) (hb : blk p = blk q) : σ⁻¹ p < σ⁻¹ q := by
  obtain ⟨d, hd⟩ : ∃ d, q.val = p.val + d + 1 :=
    ⟨q.val - p.val - 1, by rw [Fin.lt_def] at hpq; omega⟩
  induction d generalizing q with
  | zero => exact inv_lt_inv_of_succ hσ hd hb
  | succ d ih =>
    let r : Fin n := ⟨p.val + d + 1, by omega⟩
    have hpr : p ≤ r := Fin.le_def.mpr (show p.val ≤ p.val + d + 1 by omega)
    have hrq : r ≤ q := Fin.le_def.mpr (show p.val + d + 1 ≤ q.val by omega)
    have hbr := hblk.eq_of_ge_of_le hb hpr hrq
    exact (ih (Fin.lt_def.mpr (show p.val < p.val + d + 1 by omega)) hbr.symm rfl).trans
      (inv_lt_inv_of_succ hσ (show q.val = p.val + d + 1 + 1 by omega) (hbr.trans hb))

/-! ## The factorization -/

/-- **Existence of the factorization.** Every permutation `π` is `β * σ` with `β` preserving the
blocks and `σ⁻¹` increasing on each block. -/
theorem exists_blocks_mul (hblk : Monotone blk) (π : Equiv.Perm (Fin n)) :
    ∃ β σ : Equiv.Perm (Fin n), π = β * σ ∧ (∀ p, blk (β p) = blk p) ∧
      ∀ p q, p < q → blk p = blk q → σ⁻¹ p < σ⁻¹ q := by
  induction h : (inversions π).card using Nat.strong_induction_on generalizing π with
  | _ N ih =>
  by_cases hσ : ∀ k : Fin (n - 1), blk (adjLeft k) = blk (adjRight k) → IsLeftAscent π k
  · exact ⟨1, π, (one_mul π).symm, fun _ => rfl,
      fun p q hpq hb => inv_lt_inv_of_forall_isLeftAscent hblk hσ hpq hb⟩
  push Not at hσ
  obtain ⟨k, hk, hasc⟩ := hσ
  have hcard := card_inversions_adjSwap_mul_of_not hasc
  obtain ⟨β, σ, h₁, hβ, hσ'⟩ := ih _ (by omega) (adjSwap k * π) rfl
  refine ⟨adjSwap k * β, σ, ?_, fun p => ?_, hσ'⟩
  · rw [mul_assoc, ← h₁, ← mul_assoc, adjSwap_mul_self, one_mul]
  · rw [Equiv.Perm.mul_apply, blk_adjSwap_apply hk, hβ]

omit [PartialOrder α] in
/-- If `δ` preserves the blocks and both `σ⁻¹` and `σ⁻¹ * δ` are increasing on each block, then so
is `δ`. -/
lemma lt_of_blocks_of_inv_mul {δ σ : Equiv.Perm (Fin n)} (hδb : ∀ p, blk (δ p) = blk p)
    (hσ : ∀ p q, p < q → blk p = blk q → σ⁻¹ p < σ⁻¹ q)
    (hσδ : ∀ p q, p < q → blk p = blk q → (σ⁻¹ * δ) p < (σ⁻¹ * δ) q) {p q : Fin n}
    (hpq : p < q) (hb : blk p = blk q) : δ p < δ q := by
  rcases lt_trichotomy (δ p) (δ q) with h | h | h
  · exact h
  · exact absurd (δ.injective h) hpq.ne
  · exact absurd (hσδ p q hpq hb) (lt_asymm (hσ _ _ h (by rw [hδb, hδb, hb])))

omit [PartialOrder α] in
/-- **Uniqueness of the factorization.** -/
theorem eq_of_mul_eq_mul_of_blocks {β σ β' σ' : Equiv.Perm (Fin n)} (h : β * σ = β' * σ')
    (hβ : ∀ p, blk (β p) = blk p) (hσ : ∀ p q, p < q → blk p = blk q → σ⁻¹ p < σ⁻¹ q)
    (hβ' : ∀ p, blk (β' p) = blk p) (hσ' : ∀ p q, p < q → blk p = blk q → σ'⁻¹ p < σ'⁻¹ q) :
    β = β' ∧ σ = σ' := by
  have hδb : ∀ p, blk ((β⁻¹ * β') p) = blk p := fun p => by
    rw [Equiv.Perm.mul_apply, blk_inv_apply hβ, hβ']
  have he : σ'⁻¹ = σ⁻¹ * (β⁻¹ * β') := by
    rw [show σ' = β'⁻¹ * β * σ by rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul],
      mul_inv_rev, mul_inv_rev, inv_inv]
  rw [he] at hσ'
  have hδ : β⁻¹ * β' = 1 := eq_one_of_blocks hδb fun _ _ => lt_of_blocks_of_inv_mul hδb hσ hσ'
  have hββ' : β = β' := by rw [← mul_inv_cancel_left β β', hδ, mul_one]
  exact ⟨hββ', mul_left_cancel (h.trans (by rw [hββ']))⟩

/-- The factor of `π` that preserves the blocks: `π = blockFactor hblk π * shuffleFactor hblk π`,
where `blockFactor hblk π` permutes the strands inside each block of the target. -/
noncomputable def blockFactor (hblk : Monotone blk) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  (exists_blocks_mul hblk π).choose

/-- The shuffle factor of `π`: `π = blockFactor hblk π * shuffleFactor hblk π`, where
`shuffleFactor hblk π` brings the strands into the blocks of the target without changing their
order inside a block. -/
noncomputable def shuffleFactor (hblk : Monotone blk) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  (exists_blocks_mul hblk π).choose_spec.choose

section Factors

variable (hblk : Monotone blk) (π : Equiv.Perm (Fin n))

lemma blockFactor_mul_shuffleFactor : blockFactor hblk π * shuffleFactor hblk π = π :=
  (exists_blocks_mul hblk π).choose_spec.choose_spec.1.symm

lemma blk_blockFactor_apply (p : Fin n) : blk (blockFactor hblk π p) = blk p :=
  (exists_blocks_mul hblk π).choose_spec.choose_spec.2.1 p

lemma shuffleFactor_inv_lt {p q : Fin n} (hpq : p < q) (hb : blk p = blk q) :
    (shuffleFactor hblk π)⁻¹ p < (shuffleFactor hblk π)⁻¹ q :=
  (exists_blocks_mul hblk π).choose_spec.choose_spec.2.2 p q hpq hb

variable {hblk π} in
/-- The factors of `π` are the only factorization of this kind. -/
lemma blockFactor_eq {β σ : Equiv.Perm (Fin n)} (h : π = β * σ) (hβ : ∀ p, blk (β p) = blk p)
    (hσ : ∀ p q, p < q → blk p = blk q → σ⁻¹ p < σ⁻¹ q) :
    blockFactor hblk π = β ∧ shuffleFactor hblk π = σ :=
  eq_of_mul_eq_mul_of_blocks ((blockFactor_mul_shuffleFactor hblk π).trans h)
    (blk_blockFactor_apply hblk π) (fun _ _ => shuffleFactor_inv_lt hblk π) hβ hσ

end Factors

/-! ## Words -/

/-- If the positions `j` and `m` are in the same block, every crossing of the cycle word
`cycleWord j m` crosses two positions of this block. -/
lemma blk_adjLeft_eq_of_mem_cycleWord (hblk : Monotone blk) {j m : ℕ} {x y : Fin n}
    (hx : x.val = j) (hy : y.val = m) (hxy : blk x = blk y) {k : Fin (n - 1)}
    (hk : k ∈ (cycleWord j m : List (Fin (n - 1)))) : blk (adjLeft k) = blk (adjRight k) := by
  have := mem_cycleWord.mp hk
  rw [hblk.eq_of_ge_of_le hxy (i := adjLeft k) (Fin.le_def.mpr (by rw [val_adjLeft]; omega))
      (Fin.le_def.mpr (by rw [val_adjLeft]; omega)),
    hblk.eq_of_ge_of_le hxy (i := adjRight k) (Fin.le_def.mpr (by rw [val_adjRight]; omega))
      (Fin.le_def.mpr (by rw [val_adjRight]; omega))]

/-- **The normal word of a permutation of the blocks stays inside the blocks.** If the
permutation of a normal word preserves the blocks, each of its crossings crosses two strands of
the same block. -/
theorem IsNormalWord.blk_adjLeft_eq_blk_adjRight {m : ℕ} {v : List (Fin (n - 1))}
    (hv : IsNormalWord m v) (hblk : Monotone blk) (hβ : ∀ p, blk (wordPerm v p) = blk p) :
    ∀ k ∈ v, blk (adjLeft k) = blk (adjRight k) := by
  induction hv with
  | zero => simp
  | @succ m w j hj hm hw ih =>
    have hx : (wordPerm (cycleWord j m ++ w) ⟨m, hm⟩).val = j := by
      rw [wordPerm_append, Equiv.Perm.mul_apply, hw.wordPerm_apply_of_le (p := ⟨m, hm⟩) le_rfl,
        wordPerm_cycleWord, val_cyclePerm_apply hj hm]
    have hcyc : ∀ k ∈ (cycleWord j m : List (Fin (n - 1))), blk (adjLeft k) = blk (adjRight k) :=
      fun k hk => blk_adjLeft_eq_of_mem_cycleWord hblk hx rfl (hβ ⟨m, hm⟩) hk
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hcyc k hk
    refine ih (fun p => ?_) k hk
    have hw' : wordPerm w = (wordPerm (cycleWord j m))⁻¹ * wordPerm (cycleWord j m ++ w) := by
      rw [wordPerm_append, inv_mul_cancel_left]
    rw [hw', Equiv.Perm.mul_apply, blk_inv_apply (blk_wordPerm_apply hcyc), hβ]

/-- The normal word of a permutation that preserves the blocks only crosses strands inside a
block. -/
lemma blk_adjLeft_eq_of_mem_normalWord (hblk : Monotone blk) {β : Equiv.Perm (Fin n)}
    (hβ : ∀ p, blk (β p) = blk p) : ∀ k ∈ normalWord β, blk (adjLeft k) = blk (adjRight k) :=
  (isNormalWord_normalWord β).blk_adjLeft_eq_blk_adjRight hblk (by simpa using hβ)

/-- The crossings of the normal word of the block factor of `π` are inside the blocks. -/
lemma blk_adjLeft_eq_of_mem_normalWord_blockFactor (hblk : Monotone blk)
    (π : Equiv.Perm (Fin n)) :
    ∀ k ∈ normalWord (blockFactor hblk π), blk (adjLeft k) = blk (adjRight k) :=
  blk_adjLeft_eq_of_mem_normalWord hblk (blk_blockFactor_apply hblk π)

/-- **Permutations of the blocks on top of shuffles are reduced.** A reduced word `b` of a
permutation that preserves the blocks, on top of a reduced word `s` of a permutation `σ` with
`σ⁻¹` increasing on each block, is reduced. -/
theorem isReducedWord_append_of_target_blocks (hblk : Monotone blk) {b s : List (Fin (n - 1))}
    (hb : IsReducedWord b) (hs : IsReducedWord s) (hβ : ∀ p, blk (wordPerm b p) = blk p)
    (hσ : ∀ p q, p < q → blk p = blk q → (wordPerm s)⁻¹ p < (wordPerm s)⁻¹ q) :
    IsReducedWord (b ++ s) := by
  rw [← isReducedWord_reverse_iff, List.reverse_append]
  exact isReducedWord_append_of_blocks hblk hs.reverse hb.reverse (by simpa using hσ)
    fun p => by rw [wordPerm_reverse]; exact blk_inv_apply hβ p

/-- The normal word of the block factor on top of the normal word of the shuffle factor of `π`
is a reduced word of `π`. -/
lemma isReducedWord_normalWord_blockFactor_append (hblk : Monotone blk)
    (π : Equiv.Perm (Fin n)) :
    IsReducedWord (normalWord (blockFactor hblk π) ++ normalWord (shuffleFactor hblk π)) :=
  isReducedWord_append_of_target_blocks hblk (isReducedWord_normalWord _)
    (isReducedWord_normalWord _) (by simpa using blk_blockFactor_apply hblk π)
    (by simpa using fun p q => shuffleFactor_inv_lt hblk π (p := p) (q := q))

lemma wordPerm_normalWord_blockFactor_append (hblk : Monotone blk) (π : Equiv.Perm (Fin n)) :
    wordPerm (normalWord (blockFactor hblk π) ++ normalWord (shuffleFactor hblk π)) = π := by
  rw [wordPerm_append, wordPerm_normalWord, wordPerm_normalWord, blockFactor_mul_shuffleFactor]

end KLRW
