/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.BlockVanishing
public import KLRW.FreeStrand.CyclotomicIdeal
public import KLRW.Standard.BlockMove

/-! # Block functions from a set of glued crossings

A set `B` of crossings gives blocks of consecutive positions: the two strands of a crossing are in
the same block if and only if the crossing is in `B`. We call the crossings in `B` *glued*. Every
partition of the positions into consecutive blocks has this form.

The cyclotomic ideals `KLRW.cyclotomicIdeal` of a state are compared by an induction on the number
of glued crossings. A step takes the last block `[ρ, q]` with more than one position. It splits off
the last position `q` of this block, or it moves the strand at `q` to `ρ` and splits off the first
position `ρ` (see `KLRW/FreeStrand/BindStrand.lean`). This file constructs the blocks of the step,
and shows that both smaller sets of glued crossings satisfy the hypothesis of the induction.

## Main definitions

* `KLRW.gluedBlock B p`: the number of the block of the position `p`, for the set `B` of glued
  crossings.
* `KLRW.KLRWObject.IsGluedMinuscule Y B`: every block with more than one position consists of a red
  strand of `Y` and black strands that form a minuscule word.

## Main statements

* `KLRW.gluedBlock_monotone`, `KLRW.gluedBlock_adjLeft_eq_adjRight_iff`.
* `KLRW.cyclotomicIdeal_gluedBlock_empty`: without glued crossings, the cyclotomic ideal is zero.
* `KLRW.KLRWObject.IsGluedMinuscule.exists_lastBlock`: the last block of a nonempty set of glued
  crossings, with all hypotheses of a step of the induction.
* `KLRW.KLRWObject.IsGluedMinuscule.lastBlock_of_forall_mem_iff`: the last block for given first and
  last crossings.
* `KLRW.KLRWObject.IsBlockMinuscule.isGluedMinuscule`,
  `KLRW.KLRWObject.gluedBlock_blackCrossings_eq_iff`: the blocks `KLRW.KLRWObject.redBlock` of a
  state are those of the crossings with a black right strand.

## Implementation notes

The first position of the last block is `adjLeft k₁` and its last position is `adjRight k₀`, for two
glued crossings `k₁ ≤ k₀`. The crossings of this block are the crossings from `k₁` to `k₀`. As `k₀`
is the last glued crossing, this says that a crossing `k ≥ k₁` is glued if and only if `k ≤ k₀`.
-/

@[expose] public section

namespace KLRW

/-! ## The blocks of a set of glued crossings -/

section GluedBlock

variable {n : ℕ} {α β : Type*} {B : Finset (Fin (n - 1))} {k k₀ k₁ : Fin (n - 1)} {p p' : Fin n}

/-- The number of the block of the position `p`, for the set `B` of glued crossings: the number of
crossings to the left of `p` that are not glued. -/
def gluedBlock (B : Finset (Fin (n - 1))) (p : Fin n) : ℕ :=
  (Bᶜ.filter fun k => k.val < p.val).card

/-- The blocks are consecutive, from left to right. -/
lemma gluedBlock_monotone (B : Finset (Fin (n - 1))) : Monotone (gluedBlock B) := fun _ _ h =>
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hk => hk.trans_le h)

/-- The crossings to the left of the right strand of `k` are those to the left of its left strand,
and `k`. -/
private lemma filter_val_lt_adjRight (s : Finset (Fin (n - 1))) (k : Fin (n - 1)) :
    (s.filter fun l => l.val < (adjRight k).val) =
      (s.filter fun l => l.val < (adjLeft k).val) ∪ s.filter fun l => l = k := by
  rw [← Finset.filter_or]
  exact Finset.filter_congr fun l _ => by simp only [val_adjLeft, val_adjRight]; omega

/-- A new block starts at the right strand of a crossing if and only if it is not glued. -/
lemma gluedBlock_adjRight (B : Finset (Fin (n - 1))) (k : Fin (n - 1)) :
    gluedBlock B (adjRight k) = gluedBlock B (adjLeft k) + if k ∈ B then 0 else 1 := by
  rw [gluedBlock, filter_val_lt_adjRight, Finset.card_union_of_disjoint, Finset.filter_eq',
    gluedBlock]
  · split_ifs <;> simp_all
  · exact Finset.disjoint_filter.2 fun l _ hl h => (h ▸ hl).ne rfl

/-- The two strands of a crossing are in the same block if and only if the crossing is glued. -/
@[simp] lemma gluedBlock_adjLeft_eq_adjRight_iff :
    gluedBlock B (adjLeft k) = gluedBlock B (adjRight k) ↔ k ∈ B := by
  rw [gluedBlock_adjRight]
  split_ifs with h <;> simp [h]

/-- For consecutive blocks, two positions are in the same block if and only if every crossing
between them has its two strands in the same block. -/
lemma blk_eq_iff_forall_adj [PartialOrder α] {blk : Fin n → α} (hblk : Monotone blk)
    (h : p ≤ p') : blk p = blk p' ↔
      ∀ k, p ≤ adjLeft k → adjRight k ≤ p' → blk (adjLeft k) = blk (adjRight k) := by
  refine ⟨fun he k hk hk' => ?_, fun H => ?_⟩
  · have hlr : adjLeft k ≤ adjRight k := Nat.le_succ k.val
    exact (hblk hlr).antisymm ((hblk hk').trans (he.ge.trans (hblk hk)))
  suffices hs : ∀ (m : ℕ) (hm : m < n), p.val ≤ m → m ≤ p'.val → blk p = blk ⟨m, hm⟩ from
    hs p' p'.isLt h le_rfl
  intro m hm hpm
  induction m, hpm using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ m hpm ih =>
    exact fun hm' => (ih (by omega) (by omega)).trans (H ⟨m, by omega⟩ hpm hm')

/-- Consecutive blocks are determined by the crossings whose two strands are in the same block. -/
lemma blk_eq_iff_of_forall_adj [PartialOrder α] [PartialOrder β] {blk : Fin n → α}
    {blk' : Fin n → β} (hblk : Monotone blk) (hblk' : Monotone blk')
    (h : ∀ k, blk (adjLeft k) = blk (adjRight k) ↔ blk' (adjLeft k) = blk' (adjRight k))
    (p p' : Fin n) : blk p = blk p' ↔ blk' p = blk' p' := by
  wlog hp : p ≤ p' generalizing p p'
  · rw [eq_comm, this p' p (le_of_not_ge hp), eq_comm]
  simp only [blk_eq_iff_forall_adj hblk hp, blk_eq_iff_forall_adj hblk' hp, h]

/-- Two positions are in the same block if and only if all crossings between them are glued. -/
lemma gluedBlock_eq_iff (h : p ≤ p') : gluedBlock B p = gluedBlock B p' ↔
    ∀ k, p ≤ adjLeft k → adjRight k ≤ p' → k ∈ B := by
  simp only [blk_eq_iff_forall_adj (gluedBlock_monotone B) h, gluedBlock_adjLeft_eq_adjRight_iff]

/-- Strands in one block stay in one block if more crossings are glued. -/
lemma gluedBlock_eq_of_subset {B' : Finset (Fin (n - 1))} (hB : B ⊆ B')
    (h : gluedBlock B p = gluedBlock B p') : gluedBlock B' p = gluedBlock B' p' := by
  wlog hp : p ≤ p' generalizing p p'
  · exact (this h.symm (le_of_not_ge hp)).symm
  · exact (gluedBlock_eq_iff hp).2 fun k hk hk' => hB ((gluedBlock_eq_iff hp).1 h k hk hk')

/-- Without glued crossings, every position is a block of its own. -/
lemma gluedBlock_empty_injective :
    Function.Injective (gluedBlock (∅ : Finset (Fin (n - 1)))) := by
  intro p p' h
  wlog hp : p ≤ p' generalizing p p'
  · exact (this h.symm (le_of_not_ge hp)).symm
  by_contra hne
  have hlt := hp.lt_of_ne hne
  exact Finset.notMem_empty _ ((gluedBlock_eq_iff hp).1 h ⟨p, by omega⟩ le_rfl hlt)

/-- If a glued crossing `k` is cut, the block of `k` is cut into the positions up to the left strand
of `k` and those from its right strand on. The other blocks do not change. -/
lemma gluedBlock_erase_eq_iff (hk : k ∈ B) : gluedBlock (B.erase k) p = gluedBlock (B.erase k) p' ↔
    gluedBlock B p = gluedBlock B p' ∧ (p ≤ adjLeft k ↔ p' ≤ adjLeft k) := by
  wlog hp : p ≤ p' generalizing p p'
  · rw [eq_comm, this (le_of_not_ge hp), eq_comm, iff_comm (a := p' ≤ _)]
  simp only [gluedBlock_eq_iff hp, Finset.mem_erase]
  refine ⟨fun h => ⟨fun l hl hl' => (h l hl hl').2, fun h' => ?_, hp.trans⟩, fun h l hl hl' =>
    ⟨?_, h.1 l hl hl'⟩⟩
  · by_contra hlt
    exact (h k h' (Nat.succ_le_of_lt (not_le.1 hlt))).1 rfl
  · rintro rfl
    exact absurd (h.2.1 hl) (not_le.2 (Nat.lt_of_succ_le hl'))

/-! ### The last block -/

section LastBlock

variable (hk : k₁ ≤ k₀) (hB : ∀ k, k₁ ≤ k → (k ∈ B ↔ k ≤ k₀))
  (h₁ : ∀ k ∈ B, adjRight k ≠ adjLeft k₁)

include hk hB h₁

/-- The positions of the last block are those from the left strand of `k₁` to the right strand of
`k₀`, if the crossing before `k₁` is not glued, and the glued crossings from `k₁` on are those up to
`k₀`. -/
lemma gluedBlock_eq_adjRight_iff (p : Fin n) :
    gluedBlock B p = gluedBlock B (adjRight k₀) ↔ adjLeft k₁ ≤ p ∧ p ≤ adjRight k₀ := by
  have := Fin.le_def.1 hk
  rcases le_total p (adjRight k₀) with hp | hp
  · rw [gluedBlock_eq_iff hp, and_iff_left hp]
    refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h k hpk hk' =>
      (hB k (h.trans hpk)).2 (Nat.le_of_succ_le_succ hk')⟩
    obtain ⟨k, hk'⟩ := exists_adjRight_eq (Nat.zero_lt_of_lt hlt)
    simp only [Fin.lt_def, Fin.ext_iff, val_adjLeft, val_adjRight] at hlt hk'
    exact h₁ k (h k (Fin.le_def.2 (by rw [val_adjLeft]; omega))
      (Fin.le_def.2 (by simp only [val_adjRight]; omega))) (Fin.ext hk')
  · rw [eq_comm, gluedBlock_eq_iff hp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      simp only [Fin.le_def, val_adjLeft, val_adjRight] at hp hne
      have hlt : k₀.val + 1 < n - 1 := by omega
      have := (hB ⟨k₀.val + 1, hlt⟩ (Fin.le_def.2 (by dsimp only; omega))).1
        (h _ le_rfl (Fin.le_def.2 (by simp only [val_adjRight]; omega)))
      exact absurd (Fin.le_def.1 this) (by simp)
    · obtain rfl := hp.antisymm h.2
      exact fun k h' h'' => absurd (h'.trans_lt (adjLeft_lt_adjRight k)) (not_lt.2 h'')

/-- Two positions of the same block that are separated by a crossing `k` of the last block are in
the last block. -/
lemma gluedBlock_eq_adjRight_of_le_of_lt (hk₁ : k₁ ≤ k) (hk₀ : k ≤ k₀)
    (h : gluedBlock B p = gluedBlock B p') (hp : p ≤ adjLeft k) (hp' : adjLeft k < p') :
    gluedBlock B p = gluedBlock B (adjRight k₀) := by
  rw [← (gluedBlock_eq_adjRight_iff hk hB h₁ (adjLeft k)).2 ⟨hk₁, Nat.le_succ_of_le hk₀⟩]
  exact (gluedBlock_monotone B hp).antisymm (h ▸ gluedBlock_monotone B hp'.le)

/-- Outside of the last block, two positions of the same block are on the same side of every
crossing `k` of the last block. -/
lemma le_adjLeft_iff_of_gluedBlock_ne (hk₁ : k₁ ≤ k) (hk₀ : k ≤ k₀)
    (h : gluedBlock B p = gluedBlock B p') (hne : gluedBlock B p ≠ gluedBlock B (adjRight k₀)) :
    p ≤ adjLeft k ↔ p' ≤ adjLeft k := by
  refine ⟨fun hp => le_of_not_gt fun hp' => hne ?_, fun hp' => le_of_not_gt fun hp => hne ?_⟩
  · exact gluedBlock_eq_adjRight_of_le_of_lt hk hB h₁ hk₁ hk₀ h hp hp'
  · exact h.trans (gluedBlock_eq_adjRight_of_le_of_lt hk hB h₁ hk₁ hk₀ h.symm hp' hp)

/-- **Splitting off the last position.** If the last glued crossing `k₀` is cut, the last position
of the last block becomes a block of its own, and the other blocks do not change. -/
theorem gluedBlock_erase_last_eq_iff (p p' : Fin n) :
    gluedBlock (B.erase k₀) p = gluedBlock (B.erase k₀) p' ↔
      gluedBlock B p = gluedBlock B p' ∧ (p = adjRight k₀ ↔ p' = adjRight k₀) := by
  rw [gluedBlock_erase_eq_iff ((hB k₀ hk).2 le_rfl), and_congr_right_iff]
  intro h
  by_cases hp : gluedBlock B p = gluedBlock B (adjRight k₀)
  · have h₂ := ((gluedBlock_eq_adjRight_iff hk hB h₁ p).1 hp).2
    have h₂' := ((gluedBlock_eq_adjRight_iff hk hB h₁ p').1 (h ▸ hp)).2
    simp only [Fin.le_def, Fin.ext_iff, val_adjLeft, val_adjRight] at h₂ h₂' ⊢
    omega
  · exact iff_of_true (le_adjLeft_iff_of_gluedBlock_ne hk hB h₁ hk le_rfl h hp)
      (iff_of_false (fun e => hp (e ▸ rfl)) fun e => hp (h.trans (e ▸ rfl)))

/-- **Splitting off the first position.** If the first glued crossing `k₁` of the last block is cut,
the first position of the last block becomes a block of its own, and the other blocks do not
change. -/
theorem gluedBlock_erase_first_eq_iff (p p' : Fin n) :
    gluedBlock (B.erase k₁) p = gluedBlock (B.erase k₁) p' ↔
      gluedBlock B p = gluedBlock B p' ∧ (p = adjLeft k₁ ↔ p' = adjLeft k₁) := by
  rw [gluedBlock_erase_eq_iff ((hB k₁ le_rfl).2 hk), and_congr_right_iff]
  intro h
  have hiff := gluedBlock_eq_adjRight_iff hk hB h₁
  by_cases hp : gluedBlock B p = gluedBlock B (adjRight k₀)
  · rw [((hiff p).1 hp).1.ge_iff_eq', ((hiff p').1 (h ▸ hp)).1.ge_iff_eq']
  · have hne {r} (hr : gluedBlock B r ≠ gluedBlock B (adjRight k₀)) : r ≠ adjLeft k₁ := by
      rintro rfl
      exact hr ((hiff _).2 ⟨le_rfl, Nat.le_succ_of_le hk⟩)
    exact iff_of_true (le_adjLeft_iff_of_gluedBlock_ne hk hB h₁ le_rfl hk h hp)
      (iff_of_false (hne hp) (hne (h ▸ hp)))

end LastBlock

end GluedBlock

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

/-! ## The cyclotomic ideals -/

section CyclotomicIdeal

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {α β : Type*}

/-- The cyclotomic ideal of a state depends only on the partition of the positions into blocks. -/
lemma cyclotomicIdeal_congr {blk : Fin P.numStrands → α} {blk' : Fin P.numStrands → β}
    (h : ∀ p p', blk p = blk p' ↔ blk' p = blk' p') (Y : KLRWObject P) :
    cyclotomicIdeal θ blk Y = cyclotomicIdeal θ blk' Y :=
  (cyclotomicIdeal_mono (fun p p' => (h p p').1) Y).antisymm
    (cyclotomicIdeal_mono (fun p p' => (h p p').2) Y)

/-- Without glued crossings, the cyclotomic ideal of a state is zero. -/
theorem cyclotomicIdeal_gluedBlock_empty (Y : KLRWObject P) :
    cyclotomicIdeal θ (gluedBlock ∅) Y = ⊥ :=
  cyclotomicIdeal_eq_bot (fun k h => adjLeft_ne_adjRight k (gluedBlock_empty_injective h)) Y

end CyclotomicIdeal

namespace KLRWObject

variable {Y : KLRWObject P} {k k₀ k₁ : Fin (P.numStrands - 1)}

/-! ## The blocks of a state -/

/-- The crossings of `Y` whose right strand is black. -/
def blackCrossings (Y : KLRWObject P) : Finset (Fin (P.numStrands - 1)) :=
  Finset.univ.filter fun k => (Y.strandSeq (adjRight k)).color = .black

@[simp] lemma mem_blackCrossings :
    k ∈ Y.blackCrossings ↔ (Y.strandSeq (adjRight k)).color = .black := by
  simp [blackCrossings]

/-- The blocks of a state are those of the crossings with a black right strand. -/
theorem gluedBlock_blackCrossings_eq_iff (Y : KLRWObject P) (p p' : Fin P.numStrands) :
    gluedBlock Y.blackCrossings p = gluedBlock Y.blackCrossings p' ↔
      Y.redBlock p = Y.redBlock p' :=
  blk_eq_iff_of_forall_adj (gluedBlock_monotone _) Y.redBlock_monotone (fun k => by
    rw [gluedBlock_adjLeft_eq_adjRight_iff, mem_blackCrossings, redBlock_adjLeft_eq_adjRight_iff])
    p p'

/-- There are at most as many crossings with a black right strand as black strands. -/
lemma card_blackCrossings_add_le (Y : KLRWObject P) :
    Y.blackCrossings.card + numRed ≤ P.numStrands := by
  have hle : Y.blackCrossings.card ≤
      (Finset.univ.filter fun p => ¬ (Y.strandSeq p).color = .red).card :=
    Finset.card_le_card_of_injOn adjRight (fun k hk => by simp [mem_blackCrossings.1 hk])
      adjRight_injective.injOn
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin P.numStrands))) fun p => (Y.strandSeq p).color = .red
  rw [Y.card_red, Finset.card_univ, Fintype.card_fin] at htot
  omega

/-! ## Glued crossings whose blocks are minuscule words -/

variable [DecidableRel Γ.Adj] {B : Finset (Fin (P.numStrands - 1))}

/-- The blocks of the set `B` of glued crossings are minuscule words of `Y`: every block with more
than one position consists of a red strand and black strands to its right, and each of these black
strands, with label `i`, has pairing `1` with the weight of the strands of the block to its left.

The pairing is `KLRW.KLRWObject.blockPairingBefore`, which is defined with the block
`KLRW.KLRWObject.redBlock` of the state. This is the same, because both blocks have the same first
strand, the next red strand to the left. -/
structure IsGluedMinuscule (Y : KLRWObject P) (B : Finset (Fin (P.numStrands - 1))) : Prop where
  /-- The right strand of a glued crossing is black and has pairing `1` with the strands of its
  block to its left. -/
  exists_black : ∀ k ∈ B, ∃ i, Y.strandSeq (adjRight k) = .black i ∧
    Y.blockPairingBefore (adjRight k) i = 1
  /-- The left strand of a glued crossing is red, or it is the right strand of a glued crossing. -/
  color_eq_red_or_exists : ∀ k ∈ B, (Y.strandSeq (adjLeft k)).color = .red ∨
    ∃ k' ∈ B, adjRight k' = adjLeft k

/-- If the blocks of `Y` are minuscule words, then this holds for the set of all crossings with a
black right strand, whose blocks are the blocks of `Y`. -/
theorem IsBlockMinuscule.isGluedMinuscule (hY : Y.IsBlockMinuscule) :
    Y.IsGluedMinuscule Y.blackCrossings where
  exists_black k hk := by
    rw [mem_blackCrossings] at hk
    obtain ⟨i, hi⟩ := StrandData.exists_eq_black hk
    exact ⟨i, hi, hY.2 _ i hi⟩
  color_eq_red_or_exists k _ := by
    refine (Y.strandSeq (adjLeft k)).color.eq_black_or_eq_red.symm.imp_right fun h => ?_
    obtain ⟨k', hk'⟩ := exists_adjRight_eq (p := adjLeft k)
      (Nat.pos_of_ne_zero fun h0 => by simp [hY.1 _ h0] at h)
    exact ⟨k', mem_blackCrossings.2 (hk' ▸ h), hk'⟩

namespace IsGluedMinuscule

/-- The right strand of a glued crossing is black. -/
lemma color_adjRight (h : Y.IsGluedMinuscule B) (hk : k ∈ B) :
    (Y.strandSeq (adjRight k)).color = .black := by
  obtain ⟨i, hi, -⟩ := h.exists_black k hk
  rw [hi]
  rfl

/-- The block of a glued crossing `k` starts with a red strand, the left strand of a glued crossing
`k₁`. All crossings from `k₁` to `k` are glued. -/
lemma exists_first (h : Y.IsGluedMinuscule B) (hk : k ∈ B) :
    ∃ k₁ ∈ B, k₁ ≤ k ∧ (Y.strandSeq (adjLeft k₁)).color = .red ∧
      ∀ l, k₁ ≤ l → l ≤ k → l ∈ B := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rcases h.color_eq_red_or_exists k hk with hred | ⟨k', hk', he⟩
    · exact ⟨k, hk, le_rfl, hred, fun l h₁ h₂ => h₂.antisymm h₁ ▸ hk⟩
    have hv : k'.val + 1 = k.val := congrArg Fin.val he
    obtain ⟨k₁, hk₁, hle, hred, hl⟩ := ih k' (Fin.lt_def.2 (by omega)) hk'
    refine ⟨k₁, hk₁, hle.trans (Fin.le_def.2 (by omega)), hred, fun l h₁ h₂ => ?_⟩
    rcases h₂.eq_or_lt with rfl | hlt
    · exact hk
    · exact hl l h₁ (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; omega))

/-- **The last block.** If `B` is not empty, its last block goes from a red strand, the left strand
of a glued crossing `k₁`, to the right strand of the last glued crossing `k₀`. -/
lemma exists_first_last (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    ∃ k₁ k₀, k₁ ≤ k₀ ∧ (Y.strandSeq (adjLeft k₁)).color = .red ∧
      ∀ k, k₁ ≤ k → (k ∈ B ↔ k ≤ k₀) := by
  obtain ⟨k₁, -, hle, hred, hl⟩ := h.exists_first (B.max'_mem hB)
  exact ⟨k₁, _, hle, hred, fun k hk => ⟨B.le_max' k, hl k hk⟩⟩

section LastBlock

variable (h : Y.IsGluedMinuscule B) (hk : k₁ ≤ k₀) (hB : ∀ k, k₁ ≤ k → (k ∈ B ↔ k ≤ k₀))
  (hred : (Y.strandSeq (adjLeft k₁)).color = .red)

include h hred in
/-- The crossing before a red strand is not glued. -/
lemma adjRight_ne_of_color_eq_red : ∀ k ∈ B, adjRight k ≠ adjLeft k₁ := fun k hk he => by
  have := h.color_adjRight hk
  rw [he, hred] at this
  cases this

include h hB in
/-- The strands of the last block after the first one are black and have pairing `1`. -/
lemma exists_black_of_mem_last {p : Fin P.numStrands} (h₁ : adjLeft k₁ < p)
    (h₀ : p ≤ adjRight k₀) : ∃ i, Y.strandSeq p = .black i ∧ Y.blockPairingBefore p i = 1 := by
  obtain ⟨k, rfl⟩ := exists_adjRight_eq (Nat.zero_lt_of_lt h₁)
  exact h.exists_black k ((hB k (Nat.le_of_lt_succ h₁)).2 (Nat.le_of_succ_le_succ h₀))

include h hk hB in
/-- **Splitting off the last position** keeps the blocks minuscule words. -/
theorem erase_last : Y.IsGluedMinuscule (B.erase k₀) := by
  refine ⟨fun k hk => h.exists_black k (Finset.mem_of_mem_erase hk), fun k hk' => ?_⟩
  have hkB := Finset.mem_of_mem_erase hk'
  refine (h.color_eq_red_or_exists k hkB).imp_right fun ⟨l, hl, he⟩ =>
    ⟨l, Finset.mem_erase.2 ⟨?_, hl⟩, he⟩
  rintro rfl
  have hv : l.val + 1 = k.val := congrArg Fin.val he
  have := Fin.le_def.1 ((hB k (hk.trans (Fin.le_def.2 (by omega)))).1 hkB)
  omega

include h hB hred in
/-- A glued crossing other than `k₁` is to the left of the last block, or it follows another
crossing of the last block. -/
lemma lt_or_exists_of_mem_of_ne (hkB : k ∈ B) (hne : k ≠ k₁) :
    adjRight k < adjLeft k₁ ∨
      ∃ l ∈ B, k₁ ≤ l ∧ l < k₀ ∧ k.val = l.val + 1 ∧ adjRight l = adjLeft k := by
  rcases hne.lt_or_gt with hlt | hlt
  · exact .inl (lt_of_le_of_ne hlt (h.adjRight_ne_of_color_eq_red hred k hkB))
  have hk₀ := Fin.le_def.1 ((hB k hlt.le).1 hkB)
  rw [Fin.lt_def] at hlt
  have hl₁ : k₁ ≤ ⟨k.val - 1, by omega⟩ := Fin.le_def.2 (by dsimp only; omega)
  exact .inr ⟨_, (hB _ hl₁).2 (Fin.le_def.2 (by dsimp only; omega)), hl₁,
    Fin.lt_def.2 (by dsimp only; omega), by dsimp only; omega,
    Fin.ext (by simp only [val_adjRight, val_adjLeft]; omega)⟩

include h hk hB hred

/-- After the last strand of the last block has moved to its first position, the right strands of
the glued crossings other than `k₁` are black and have pairing `1`. -/
lemma exists_black_pullLeft (hkB : k ∈ B) (hne : k ≠ k₁) :
    ∃ i, (Y.pullLeft (adjLeft k₁) (adjRight k₀)).strandSeq (adjRight k) = .black i ∧
      (Y.pullLeft (adjLeft k₁) (adjRight k₀)).blockPairingBefore (adjRight k) i = 1 := by
  have hq := h.color_adjRight ((hB k₀ hk).2 le_rfl)
  have hlt : adjLeft k₁ < adjRight k₀ := Nat.lt_succ_of_le hk
  rcases h.lt_or_exists_of_mem_of_ne hB hred hkB hne with hk' | ⟨l, hl, hl₁, hl₀, hv, -⟩
  · rw [strandSeq_pullLeft_of_far hq (.inl hk')]
    simpa only [blockPairingBefore_pullLeft_of_lt hred hq hlt hk'] using h.exists_black k hkB
  · have h₁ : adjLeft k₁ ≤ adjRight l := Nat.le_succ_of_le hl₁
    have h₀ : adjRight l < adjRight k₀ := Nat.succ_lt_succ hl₀
    have hv' : (adjRight k).val = (adjRight l).val + 1 := congrArg (· + 1) hv
    rw [strandSeq_pullLeft_of_mem hq h₁ h₀ hv']
    simpa only [blockPairingBefore_pullLeft_of_mem hred hq h₁ h₀ hv'] using h.exists_black l hl

/-- **Splitting off the first position.** If the last strand of the last block moves to the first
position of this block, and this position is split off, the blocks stay minuscule words: the other
strands of the last block move one position to the right, with the same pairings. -/
theorem pullLeft_erase_first :
    (Y.pullLeft (adjLeft k₁) (adjRight k₀)).IsGluedMinuscule (B.erase k₁) := by
  have hq := h.color_adjRight ((hB k₀ hk).2 le_rfl)
  refine ⟨fun k hk' => h.exists_black_pullLeft hk hB hred (Finset.mem_of_mem_erase hk')
    (Finset.ne_of_mem_erase hk'), fun k hk' => ?_⟩
  obtain ⟨hne, hkB⟩ := Finset.mem_erase.1 hk'
  rcases h.lt_or_exists_of_mem_of_ne hB hred hkB hne with hlt | ⟨l, hl, hl₁, hl₀, hv, he⟩
  · have hlt' : adjLeft k < adjLeft k₁ := (adjLeft_lt_adjRight k).trans hlt
    rw [strandSeq_pullLeft_of_far hq (.inl hlt')]
    refine (h.color_eq_red_or_exists k hkB).imp_right fun ⟨l, hl, he⟩ =>
      ⟨l, Finset.mem_erase.2 ⟨?_, hl⟩, he⟩
    rintro rfl
    exact hlt'.not_gt (he ▸ adjLeft_lt_adjRight l)
  · rcases hl₁.eq_or_lt with rfl | hl₁
    · refine .inl ?_
      rwa [strandSeq_pullLeft_of_mem hq le_rfl (Nat.lt_succ_of_le hk) hv]
    · exact .inr ⟨l, Finset.mem_erase.2 ⟨hl₁.ne', hl⟩, he⟩

/-- **The last block of a step of the induction.** For the crossings `k₁` and `k₀` of the last
block, the positions from `adjLeft k₁` to `adjRight k₀` are a block, a red strand followed by
black strands that form a minuscule word. Cutting `k₀` splits off its last position, and cutting
`k₁` its first position. -/
theorem lastBlock_of_forall_mem_iff :
    adjLeft k₁ < adjRight k₀ ∧
      (∀ p, gluedBlock B p = gluedBlock B (adjRight k₀) ↔ adjLeft k₁ ≤ p ∧ p ≤ adjRight k₀) ∧
      (∀ p p', gluedBlock (B.erase k₀) p = gluedBlock (B.erase k₀) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = adjRight k₀ ↔ p' = adjRight k₀)) ∧
      (∀ p p', gluedBlock (B.erase k₁) p = gluedBlock (B.erase k₁) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = adjLeft k₁ ↔ p' = adjLeft k₁)) ∧
      (Y.strandSeq (adjLeft k₁)).color = .red ∧
      (∀ p, adjLeft k₁ < p → p ≤ adjRight k₀ → (Y.strandSeq p).color = .black) ∧
      Y.IsMinusculeBetween (adjLeft k₁) (adjRight k₀) := by
  have h₁ := h.adjRight_ne_of_color_eq_red hred
  have hblack {p} := h.exists_black_of_mem_last (p := p) hB
  refine ⟨Nat.lt_succ_of_le hk, gluedBlock_eq_adjRight_iff hk hB h₁,
    gluedBlock_erase_last_eq_iff hk hB h₁, gluedBlock_erase_first_eq_iff hk hB h₁, hred,
    fun p hp hp' => ?_, hred, fun p hp hp' => hblack hp hp'.le⟩
  obtain ⟨i, hi, -⟩ := hblack hp hp'
  rw [hi]
  rfl

end LastBlock

/-- **The data of a step of the induction.** Let the blocks of `B` be minuscule words of `Y`, and
let `B` be nonempty. Then there are glued crossings `k₁`, `k₀` and positions `ρ < q` such that

* the positions from `ρ` to `q` are a block, a red strand followed by black strands that form a
  minuscule word;
* cutting `k₀` splits off the last position `q`, and cutting `k₁` splits off the first position `ρ`;
* the blocks of `B` without `k₀` are minuscule words of `Y`, and the blocks of `B` without `k₁` are
  minuscule words of the state in which the strand at `q` has moved to `ρ`.

`KLRW.KLRWObject.IsGluedMinuscule.lastBlock` (`KLRW/FreeStrand/LastBlock.lean`) is the version with
explicit crossings. -/
theorem exists_lastBlock (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    ∃ k₁ ∈ B, ∃ k₀ ∈ B, ∃ ρ q : Fin P.numStrands, ρ < q ∧
      (∀ p, gluedBlock B p = gluedBlock B q ↔ ρ ≤ p ∧ p ≤ q) ∧
      (∀ p p', gluedBlock (B.erase k₀) p = gluedBlock (B.erase k₀) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = q ↔ p' = q)) ∧
      (∀ p p', gluedBlock (B.erase k₁) p = gluedBlock (B.erase k₁) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = ρ ↔ p' = ρ)) ∧
      (Y.strandSeq ρ).color = .red ∧
      (∀ p, ρ < p → p ≤ q → (Y.strandSeq p).color = .black) ∧
      Y.IsMinusculeBetween ρ q ∧
      Y.IsGluedMinuscule (B.erase k₀) ∧
      (Y.pullLeft ρ q).IsGluedMinuscule (B.erase k₁) := by
  obtain ⟨k₁, k₀, hk, hred, hB⟩ := h.exists_first_last hB
  obtain ⟨hlt, hblock, hlast, hfirst, hρ, hblack, hmin⟩ := h.lastBlock_of_forall_mem_iff hk hB hred
  exact ⟨k₁, (hB k₁ le_rfl).2 hk, k₀, (hB k₀ hk).2 le_rfl, _, _, hlt, hblock, hlast, hfirst, hρ,
    hblack, hmin, h.erase_last hk hB, h.pullLeft_erase_first hk hB hred⟩

end IsGluedMinuscule

end KLRWObject

end KLRW
