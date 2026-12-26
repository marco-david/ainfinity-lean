/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.FarUnique
public import KLRW.Standard.BlockMove
public import KLRW.Standard.LastBlockLength

/-! # The far class of a state whose blocks are minuscule words

A minuscule word is determined, up to commutations, by its starting weight and its content
(`KLRW.KLRWObject.IsMinuscule.isFarReachable`). This file proves the version for blocks: two states
whose blocks are minuscule words are in one far class if and only if, for every block and every
label `i`, they have the same number of black strands with label `i` in this block. The number of
red strands and the weight of the structure are arbitrary.

It is not necessary to assume that the red strands are at the same positions. The red strand `m`
is the first strand of the block `m + 1`, so its position is determined by the numbers of black
strands in the blocks `0, …, m`.

## Main definitions

* `KLRW.KLRWObject.blockCount Y b i`: the number of black strands with label `i` in the block `b`.

## Main statements

* `KLRW.KLRWObject.IsFarReachable.blockCount_eq`: the states of a far class have the same numbers.
* `KLRW.KLRWObject.strandSeq_eq_red_of_blockCount_eq`: if two states have the same numbers, their
  red strands are at the same positions.
* `KLRW.KLRWObject.IsBlockMinuscule.isFarReachable_of_blockCount_eq`: if the blocks of two states
  are minuscule words and the states have the same numbers, they are in one far class.
* `KLRW.KLRWObject.IsBlockMinuscule.isFarReachable_of_blockCount_two_eq`: for two red strands it is
  sufficient to compare the numbers for the last block.

## Proof

The induction is the one of `KLRW/Minuscule/FarUnique.lean`, with the weight of the block of `p` to
the left of `p` in the place of the weight of all strands to the left of `p`. Let `Y` agree with `X`
to the right of `p`, and let `X` have the label `i` at `p`. Since the states have the same strands
in the block of `p`, they have the same strands of this block up to `p`. So the last position
`q ≤ p` at which `Y` has the label `i` is in the block of `p`, and the weights of the block after
`q` and after `p` both have pairing `-1` with the coroot of `i`. Hence the strands of `Y` between
them are far from the strand at `q`, which moves to `p` by far crossings.
-/

@[expose] public section

namespace KLRW

namespace KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

section Blocks

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {X Y : KLRWObject P} {p q : Fin P.numStrands} {i : V}

/-! ## The number of strands of a block with a given label -/

/-- The number of black strands with label `i` in the block `b` of `Y`: the coefficient of the
simple root of `i` in the content of the block. -/
def blockCount (Y : KLRWObject P) (b : ℕ) (i : V) : ℕ :=
  (Finset.univ.filter fun p => Y.redBlock p = b ∧ Y.strandSeq p = .black i).card

/-- A crossing of two black strands does not change the content of the blocks. -/
lemma blockCount_afterCross {k : Fin (P.numStrands - 1)}
    (hl : (Y.strandSeq (adjLeft k)).color = .black)
    (hr : (Y.strandSeq (adjRight k)).color = .black) :
    (Y.afterCross k).blockCount = Y.blockCount := by
  funext b i
  refine Finset.card_equiv (adjSwap k) fun q => ?_
  simp [redBlock_afterCross_of_color_eq (hl.trans hr.symm), redBlock_adjSwap hr,
    Y.afterCross_strandSeq (k := k) (by simp [BothRed, hl])]

/-- **The states of a far class have the same content in every block.** -/
theorem IsFarReachable.blockCount_eq (h : X.IsFarReachable Y) : X.blockCount = Y.blockCount :=
  h.of_forall_afterCross (C := fun Z => Z.blockCount = Y.blockCount)
    (fun _ _ hk hZ => (blockCount_afterCross hk.color_adjLeft hk.color_adjRight).trans hZ) rfl

/-- The number of black strands of a block is the sum over the labels. -/
lemma card_black_redBlock_eq (Y : KLRWObject P) (b : ℕ) :
    (Finset.univ.filter fun p => (Y.strandSeq p).color = .black ∧ Y.redBlock p = b).card =
      ∑ i, Y.blockCount b i := by
  simp only [blockCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hb : Y.redBlock p = b <;> cases Y.strandSeq p <;> simp [hb]

/-- The degree of a state is the number of black strands in the block `numRed`. -/
lemma lastBlockLength_eq_sum_blockCount (Y : KLRWObject P) :
    Y.lastBlockLength = ∑ i, Y.blockCount numRed i :=
  Y.card_black_redBlock_eq numRed

/-- If the first strand is red, the block `0` is empty. -/
lemma blockCount_zero (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (i : V) : Y.blockCount 0 i = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h =>
    absurd (one_le_redBlock h0 p) (by omega))

/-- There are no blocks after the block `numRed`. -/
lemma blockCount_of_lt (Y : KLRWObject P) {b : ℕ} (hb : numRed < b) (i : V) :
    Y.blockCount b i = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h =>
    ((Y.redBlock_le p).trans_lt hb).ne h.1)

/-- If two states have the same content in the blocks up to `numRed`, they have the same content in
every block. -/
lemma blockCount_eq_of_forall_le (h : ∀ b ≤ numRed, ∀ i, X.blockCount b i = Y.blockCount b i)
    (b : ℕ) (i : V) : X.blockCount b i = Y.blockCount b i := by
  obtain hb | hb := le_or_gt b numRed
  · exact h b hb i
  · rw [X.blockCount_of_lt hb, Y.blockCount_of_lt hb]

/-- The number of black strands with label `i` of a state is the one of the structure. -/
lemma card_strandSeq_eq_black (Y : KLRWObject P) (i : V) :
    (Finset.univ.filter fun p => Y.strandSeq p = .black i).card = P.blackStrands i := by
  rw [← Nat.cast_inj (R := ℤ), ← Y.sum_content_apply i, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : Y.strandSeq p = .black i
  · simp [hp, simpleRoot, BasisSpan.single_apply]
  · simp [hp, StrandData.content_apply_eq_zero_of_ne hp]

/-- The contents of the blocks add up to the content of the structure. -/
lemma sum_blockCount (Y : KLRWObject P) (i : V) :
    ∑ b ∈ Finset.range (numRed + 1), Y.blockCount b i = P.blackStrands i := by
  rw [← Y.card_strandSeq_eq_black i, Finset.card_eq_sum_card_fiberwise (f := Y.redBlock)
    (t := Finset.range (numRed + 1))
    fun p _ => Finset.mem_coe.2 (Finset.mem_range_succ_iff.2 (Y.redBlock_le p))]
  simp only [blockCount, Finset.filter_filter, and_comm]

/-- The number of strands of a block with a given label is at most the one of the structure. -/
lemma blockCount_le (Y : KLRWObject P) (b : ℕ) (i : V) : Y.blockCount b i ≤ P.blackStrands i :=
  (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.2)).trans_eq
    (Y.card_strandSeq_eq_black i)

/-! ## The positions of the red strands -/

/-- The red strand `m` is in the block `m + 1`. -/
lemma redBlock_of_strandSeq_eq_red {m : Fin numRed} (hp : Y.strandSeq p = .red m) :
    Y.redBlock p = m + 1 := by
  choose f hf using Y.red_mem
  have hinj : Function.Injective f := fun a b h =>
    StrandData.red.inj ((hf a).symm.trans (h ▸ hf b))
  rw [← Fin.card_Iic, ← Finset.card_image_of_injective _ hinj, redBlock]
  refine congrArg Finset.card (Finset.ext fun q => ?_)
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_image]
  constructor
  · rintro ⟨hqp, hq⟩
    have hq := StrandData.eq_red_redIndex _ hq
    refine ⟨_, ?_, Y.eq_of_strandSeq_eq_red (hf _) hq⟩
    obtain rfl | hlt := hqp.eq_or_lt
    · exact (StrandData.red.inj (hq.symm.trans hp)).le
    · exact (Y.red_ordered hq hp hlt).le
  · rintro ⟨m', hm, rfl⟩
    exact ⟨not_lt.1 fun h => (Y.red_ordered hp (hf m') h).not_ge hm, by rw [hf]; rfl⟩

/-- If `p` is a black strand of the block of the red strand `m`, this red strand is to the left of
`p`. -/
lemma lt_of_redBlock_eq_add_one {m : Fin numRed} (hq : Y.strandSeq q = .red m)
    (hp : (Y.strandSeq p).color = .black) (hb : Y.redBlock p = m + 1) : q < p := by
  by_contra! h
  obtain rfl | h := h.eq_or_lt
  · simp [hq] at hp
  · have := redBlock_lt_of_color_eq_red h (by rw [hq]; rfl)
    exact this.ne (hb.trans (redBlock_of_strandSeq_eq_red hq).symm)

/-- The strands up to a red strand are the red strands up to it and the black strands of the blocks
before it. -/
lemma val_add_one_eq_of_color_eq_red (hp : (Y.strandSeq p).color = .red) :
    p.val + 1 = Y.redBlock p + ∑ b ∈ Finset.range (Y.redBlock p), ∑ i, Y.blockCount b i := by
  rw [← Fin.card_Iic, ← Finset.card_filter_add_card_filter_not
    (fun q => (Y.strandSeq q).color = .red), ← redBlock]
  simp only [← card_black_redBlock_eq]
  have hlt (q : Fin P.numStrands) (hq : q < p) := redBlock_lt_of_color_eq_red hq hp
  rw [Finset.card_eq_sum_card_fiberwise (f := Y.redBlock) (t := Finset.range (Y.redBlock p))]
  · refine congrArg _ (Finset.sum_congr rfl fun b hb => congrArg _ (Finset.ext fun q => ?_))
    have hqp (h : Y.redBlock q = b) : q ≤ p :=
      not_lt.1 fun hpq => (Y.redBlock_monotone hpq.le).not_gt (h ▸ Finset.mem_range.1 hb)
    cases hq : Y.strandSeq q <;> simp +contextual [hq, hqp]
  · intro q hq
    obtain ⟨hqp, hq⟩ := Finset.mem_filter.1 hq
    refine Finset.mem_coe.2 (Finset.mem_range.2 (hlt q ((Finset.mem_Iic.1 hqp).lt_of_ne ?_)))
    exact fun h => hq (h ▸ hp)

/-- **The red strands are at the same positions** in two states that have the same content in every
block. -/
theorem strandSeq_eq_red_of_blockCount_eq (h : ∀ b i, X.blockCount b i = Y.blockCount b i)
    {m : Fin numRed} (hp : X.strandSeq p = .red m) : Y.strandSeq p = .red m := by
  obtain ⟨q, hq⟩ := Y.red_mem m
  have h1 := val_add_one_eq_of_color_eq_red (Y := X) (p := p) (by rw [hp]; rfl)
  have h2 := val_add_one_eq_of_color_eq_red (Y := Y) (p := q) (by rw [hq]; rfl)
  simp only [redBlock_of_strandSeq_eq_red hp, redBlock_of_strandSeq_eq_red hq, h] at h1 h2
  rwa [show p = q from Fin.ext (by omega)]

/-- Two states that have the same content in every block have the same blocks. -/
theorem redBlock_eq_of_blockCount_eq (h : ∀ b i, X.blockCount b i = Y.blockCount b i) :
    X.redBlock = Y.redBlock := by
  funext p
  refine congrArg Finset.card (Finset.filter_congr fun q _ => ⟨fun hq => ?_, fun hq => ?_⟩)
  · rw [strandSeq_eq_red_of_blockCount_eq h (StrandData.eq_red_redIndex _ hq)]
    rfl
  · rw [strandSeq_eq_red_of_blockCount_eq (fun b i => (h b i).symm)
      (StrandData.eq_red_redIndex _ hq)]
    rfl

/-! ## The strands of a block up to a position where the states differ -/

/-- If two states have the same content in every block, each strand occurs equally often in each
block of the two states. -/
lemma card_redBlock_strandSeq_eq (h : ∀ b i, X.blockCount b i = Y.blockCount b i) (b : ℕ)
    (d : StrandData V numRed) :
    (Finset.univ.filter fun r => X.redBlock r = b ∧ X.strandSeq r = d).card =
      (Finset.univ.filter fun r => X.redBlock r = b ∧ Y.strandSeq r = d).card := by
  cases d with
  | black i => simpa only [blockCount, redBlock_eq_of_blockCount_eq h] using h b i
  | red m =>
    refine congrArg _ (Finset.filter_congr fun r _ => and_congr_right fun _ => ?_)
    exact ⟨strandSeq_eq_red_of_blockCount_eq h,
      strandSeq_eq_red_of_blockCount_eq fun b i => (h b i).symm⟩

/-- If two states have the same content in every block, each block has the same strands in the two
states, as a multiset. -/
lemma map_strandSeq_redBlock_eq_of_blockCount_eq
    (h : ∀ b i, X.blockCount b i = Y.blockCount b i) (b : ℕ) :
    (Finset.univ.filter (X.redBlock · = b)).val.map X.strandSeq =
      (Finset.univ.filter (X.redBlock · = b)).val.map Y.strandSeq := by
  ext d
  simpa only [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.filter_filter,
    eq_comm] using card_redBlock_strandSeq_eq h b d

/-- If two states have the same content in every block, a function on the strands has the same sum
over each block. -/
lemma sum_redBlock_eq_of_blockCount_eq (h : ∀ b i, X.blockCount b i = Y.blockCount b i)
    (f : StrandData V numRed → ℤ) (b : ℕ) :
    ∑ r with X.redBlock r = b, f (X.strandSeq r) =
      ∑ r with X.redBlock r = b, f (Y.strandSeq r) := by
  simpa only [Multiset.map_map, Finset.sum, Function.comp_def] using
    congrArg (fun s => (s.map f).sum) (map_strandSeq_redBlock_eq_of_blockCount_eq h b)

/-- If two states have the same content in every block and agree to the right of `p`, a function on
the strands has the same sum over the strands up to `p` of each block. -/
lemma sum_Iic_redBlock_eq_of_forall_lt (h : ∀ b i, X.blockCount b i = Y.blockCount b i)
    (hlt : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) (f : StrandData V numRed → ℤ) (b : ℕ) :
    ∑ r ∈ Finset.Iic p with X.redBlock r = b, f (X.strandSeq r) =
      ∑ r ∈ Finset.Iic p with Y.redBlock r = b, f (Y.strandSeq r) := by
  have hsum := sum_redBlock_eq_of_blockCount_eq h f b
  simp only [← redBlock_eq_of_blockCount_eq h, Finset.sum_filter] at hsum ⊢
  rw [← Finset.sum_add_sum_compl (Finset.Iic p), ← Finset.sum_add_sum_compl (Finset.Iic p)
    fun r => if X.redBlock r = b then f (Y.strandSeq r) else 0] at hsum
  refine add_right_cancel (hsum.trans (congrArg _ (Finset.sum_congr rfl fun r hr => ?_)))
  rw [hlt r (by simpa using hr)]

/-- If two states have the same content in every block and agree to the right of `p`, and `X` has
the label `i` at `p`, then `Y` has the label `i` at a last position up to `p`, and this position is
in the block of `p`. -/
lemma exists_last_strandSeq_eq_black_redBlock (h : ∀ b i, X.blockCount b i = Y.blockCount b i)
    (hlt : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) (hp : X.strandSeq p = .black i) :
    ∃ q ≤ p, Y.strandSeq q = .black i ∧ Y.redBlock q = Y.redBlock p ∧
      ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i := by
  obtain ⟨q, hqp, hq, hne⟩ := exists_last_strandSeq_eq_black hp hlt
  refine ⟨q, hqp, hq, (Y.redBlock_monotone hqp).antisymm ?_, hne⟩
  have hsum := sum_Iic_redBlock_eq_of_forall_lt h hlt (fun d => if d = .black i then 1 else 0)
    (Y.redBlock p)
  have hpos := Finset.single_le_sum (f := fun r => if X.strandSeq r = .black i then (1 : ℤ) else 0)
    (s := {r ∈ Finset.Iic p | X.redBlock r = Y.redBlock p}) (fun r _ => by positivity)
    (a := p) (by simp [redBlock_eq_of_blockCount_eq h])
  rw [hsum, ite_eq_left hp] at hpos
  obtain ⟨r, hr, hr0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (zero_lt_one.trans_le hpos).ne'
  obtain ⟨hrp, hb⟩ := Finset.mem_filter.1 hr
  rw [← hb]
  refine Y.redBlock_monotone (not_lt.1 fun hqr => hne r hqr (Finset.mem_Iic.1 hrp) ?_)
  exact (ite_ne_right_iff.1 hr0).1

variable [DecidableRel Γ.Adj]

/-- If the blocks are minuscule words, the pairing of a block after a black strand with the label
`i` is `-1`. -/
lemma IsBlockMinuscule.sum_Iic_pairing (hX : X.IsBlockMinuscule) (hp : X.strandSeq p = .black i) :
    ∑ r ∈ Finset.Iic p with X.redBlock r = X.redBlock p, (X.strandSeq r).pairing P i = -1 := by
  rw [← Finset.Iio_insert, Finset.filter_insert, ite_eq_left rfl, Finset.sum_insert (by simp), hp,
    StrandData.pairing_black_self, ← blockPairingBefore, hX.2 p i hp]
  rfl

/-- Let the pairings of a block after the positions `q ≤ p` both be `-1`, and let the label `i`
occur at `q` and not at the positions `q + 1, …, p`. Then the strands at these positions have
pairing `0`. -/
lemma IsBlockMinuscule.pairing_eq_zero_of_mem_Ioc (hY : Y.IsBlockMinuscule)
    (hq : Y.strandSeq q = .black i) (hb : Y.redBlock q = Y.redBlock p)
    (hne : ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i)
    (hsum : ∑ r ∈ Finset.Iic p with Y.redBlock r = Y.redBlock p, (Y.strandSeq r).pairing P i = -1)
    {r : Fin P.numStrands} (hqr : q < r) (hrp : r ≤ p) : (Y.strandSeq r).pairing P i = 0 := by
  have hsub : (Finset.Iic q).filter (fun r => Y.redBlock r = Y.redBlock p) ⊆
      (Finset.Iic p).filter fun r => Y.redBlock r = Y.redBlock p :=
    Finset.filter_subset_filter _ (Finset.Iic_subset_Iic.2 (hqr.le.trans hrp))
  rw [← Finset.sum_sdiff hsub, ← hb, hY.sum_Iic_pairing hq, hb, add_eq_right] at hsum
  refine (Finset.sum_eq_zero_iff_of_nonneg fun s hs => ?_).1 hsum r ?_
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic, not_and'] at hs
    exact StrandData.pairing_nonneg_of_ne (hne s (not_le.1 (hs.2 hs.1.2)) hs.1.1)
  · have := Y.redBlock_monotone hqr.le
    have := Y.redBlock_monotone hrp
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic]
    exact ⟨⟨hrp, by omega⟩, fun h => hqr.not_ge h.1⟩

/-- **The last strand with the label `i` is free up to `p`.** Let the blocks of `X` and `Y` be
minuscule words with the same contents, and let the states agree to the right of `p`. Let `X` have
the label `i` at `p`, and let `q` be the last position up to `p` at which `Y` has the label `i`. If
`q` is in the block of `p`, the strand of `Y` at `q` is far from the strands at the positions
`q + 1, …, p`. -/
lemma IsBlockMinuscule.isFar_of_forall_lt (hX : X.IsBlockMinuscule) (hY : Y.IsBlockMinuscule)
    (h : ∀ b i, X.blockCount b i = Y.blockCount b i)
    (hlt : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) (hp : X.strandSeq p = .black i)
    (hq : Y.strandSeq q = .black i) (hb : Y.redBlock q = Y.redBlock p)
    (hne : ∀ r, q < r → r ≤ p → Y.strandSeq r ≠ .black i) {r : Fin P.numStrands}
    (hqr : q < r) (hrp : r ≤ p) : StrandData.IsFar Γ (.black i) (Y.strandSeq r) := by
  have hsum := sum_Iic_redBlock_eq_of_forall_lt h hlt (fun d => d.pairing P i) (X.redBlock p)
  rw [hX.sum_Iic_pairing hp, redBlock_eq_of_blockCount_eq h] at hsum
  have h0 := hY.pairing_eq_zero_of_mem_Ioc hq hb hne hsum.symm hqr hrp
  cases hs : Y.strandSeq r with
  | black j =>
    have hr := hne r hqr hrp
    rw [hs] at h0 hr
    exact StrandData.isFar_of_pairing_eq_zero hr h0
  | red m =>
    have h1 := redBlock_lt_of_color_eq_red hqr (by rw [hs]; rfl)
    exact absurd (Y.redBlock_monotone hrp) (hb ▸ h1).not_ge

/-! ## One far class -/

/-- **The step of the induction.** Let the blocks of `X` and `Y` be minuscule words with the same
contents. If `Y` agrees with `X` to the right of `p`, a state of the far class of `Y` agrees with
`X` at `p` as well. -/
lemma IsBlockMinuscule.exists_isFarReachable_forall_le (hX : X.IsBlockMinuscule)
    (hY : Y.IsBlockMinuscule) (h : ∀ b i, X.blockCount b i = Y.blockCount b i)
    (hlt : ∀ r, p < r → Y.strandSeq r = X.strandSeq r) :
    ∃ W : KLRWObject P, W.IsFarReachable Y ∧ ∀ r, p ≤ r → W.strandSeq r = X.strandSeq r := by
  refine exists_isFarReachable_forall_le_of_isFar hlt
    (fun _ => strandSeq_eq_red_of_blockCount_eq h) fun i hp => ?_
  obtain ⟨q, hqp, hq, hb, hne⟩ := exists_last_strandSeq_eq_black_redBlock h hlt hp
  exact ⟨q, hqp, hq, fun _ => hX.isFar_of_forall_lt hY h hlt hp hq hb hne⟩

/-- Let the blocks of `X` and `Y` be minuscule words with the same contents. A state of the far
class of `Y` agrees with `X` at the last `n` positions. -/
lemma IsBlockMinuscule.exists_isFarReachable_forall_le_add (hX : X.IsBlockMinuscule)
    (hY : Y.IsBlockMinuscule) (h : ∀ b i, X.blockCount b i = Y.blockCount b i) (n : ℕ) :
    ∃ W : KLRWObject P, W.IsFarReachable Y ∧
      ∀ r : Fin P.numStrands, P.numStrands ≤ r.val + n → W.strandSeq r = X.strandSeq r :=
  exists_isFarReachable_forall_le_add_of_forall_exists
    (C := fun W => W.IsBlockMinuscule ∧ X.blockCount = W.blockCount)
    (fun _ _ hW hY => ⟨hW.isBlockMinuscule hY.1, hY.2.trans hW.blockCount_eq.symm⟩)
    (fun _ hY _ => hX.exists_isFarReachable_forall_le hY.1 (congrFun₂ hY.2))
    ⟨hY, funext₂ h⟩ n

/-- **A state whose blocks are minuscule words is determined, up to far crossings, by the
contents of its blocks.** The hypothesis is decidable, since only the blocks up to `numRed` are
compared. -/
theorem IsBlockMinuscule.isFarReachable_of_blockCount_eq (hX : X.IsBlockMinuscule)
    (hY : Y.IsBlockMinuscule) (h : ∀ b ≤ numRed, ∀ i, X.blockCount b i = Y.blockCount b i) :
    X.IsFarReachable Y := by
  obtain ⟨W, hW, hlt⟩ :=
    hX.exists_isFarReachable_forall_le_add hY (blockCount_eq_of_forall_le h) P.numStrands
  obtain rfl : W = X := KLRWObject.ext (funext fun r => hlt r (Nat.le_add_left _ _))
  exact hW

/-- Two states whose blocks are minuscule words are in one far class if and only if they have the
same content in every block. -/
theorem IsBlockMinuscule.isFarReachable_iff_blockCount_eq (hX : X.IsBlockMinuscule)
    (hY : Y.IsBlockMinuscule) : X.IsFarReachable Y ↔ X.blockCount = Y.blockCount :=
  ⟨IsFarReachable.blockCount_eq, fun h =>
    hX.isFarReachable_of_blockCount_eq hY fun b _ i => congrFun₂ h b i⟩

end Blocks

/-! ## Two red strands -/

section TwoBlocks

variable {P : KLRWStructure Γ 2} {X Y : KLRWObject P}

variable [DecidableRel Γ.Adj]

/-- **Two red strands.** Let the blocks of `X` and `Y` be minuscule words. If, for every label, the
last blocks of the two states have the same number of black strands with this label, then `X` and
`Y` are in one far class: the contents of the first blocks agree as well, because the two states
have the same content. -/
theorem IsBlockMinuscule.isFarReachable_of_blockCount_two_eq (hX : X.IsBlockMinuscule)
    (hY : Y.IsBlockMinuscule) (h : ∀ i, X.blockCount 2 i = Y.blockCount 2 i) :
    X.IsFarReachable Y := by
  refine hX.isFarReachable_of_blockCount_eq hY fun b hb i => ?_
  have hsum := (X.sum_blockCount i).trans (Y.sum_blockCount i).symm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h, blockCount_zero hX.1,
    blockCount_zero hY.1] at hsum
  match b with
  | 0 => rw [blockCount_zero hX.1, blockCount_zero hY.1]
  | 1 => omega
  | 2 => exact h i
  | b + 3 => omega

end TwoBlocks

end KLRWObject

end KLRW
