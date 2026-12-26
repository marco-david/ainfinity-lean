/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.BlockMinuscule

/-! # The weight of a block

A block of a state `Y` is a red strand together with the black strands to its right, up to the next
red strand (`KLRW.KLRWObject.redBlock`). Its weight is the label of the red strand minus the
simple roots of the black strands. This file studies the pairings of this weight with the simple
coroots. They are the same for all states of a far class, and the weights of all blocks add up to
the weight of the structure.

If the blocks of `Y` are minuscule words and the last strand of a block is black with label `i`,
the weight of the block has pairing `-1` with the simple coroot of `i`. So if the first of two red
strands is the first strand and the structure has weight zero, the two blocks cannot end with
black strands of the same label, not even in two different states of the far class.

## Main definitions

* `KLRW.KLRWObject.blockPairing Y b j`: the pairing `⟨αⱼ^∨, μ⟩` with the weight `μ` of the block
  `b` of `Y`.

## Main statements

* `KLRW.KLRWObject.IsFarReachable.blockPairing_eq`: the states of a far class have the same block
  weights.
* `KLRW.KLRWObject.blockPairing_redBlock_eq_neg_one`: the pairing with the label of a black strand
  at the end of a block.
* `KLRW.KLRWObject.sum_blockPairing`: the weights of the blocks add up to the weight of the
  structure.
* `KLRW.KLRWObject.not_black_black_of_weight_eq_zero`: in weight zero, two blocks do not end with
  the same black label.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {X Y : KLRWObject P}

/-! ## The weight of a block -/

variable [DecidableRel Γ.Adj]

/-- The pairing `⟨αⱼ^∨, μ⟩` of the simple coroot of `j` with the weight `μ` of the block `b` of
`Y`: the label of its red strand, if it has one, minus the simple roots of its black strands. -/
def blockPairing (Y : KLRWObject P) (b : ℕ) (j : V) : ℤ :=
  ∑ q ∈ Finset.univ.filter (fun q => Y.redBlock q = b), (Y.strandSeq q).pairing P j

/-- A crossing of two black strands does not change the weights of the blocks. -/
lemma blockPairing_afterCross {k : Fin (P.numStrands - 1)}
    (hl : (Y.strandSeq (adjLeft k)).color = .black)
    (hr : (Y.strandSeq (adjRight k)).color = .black) :
    (Y.afterCross k).blockPairing = Y.blockPairing := by
  funext b j
  refine Finset.sum_equiv (adjSwap k) (fun q => ?_) fun q _ => ?_
  · simp [redBlock_afterCross_of_color_eq (hl.trans hr.symm), redBlock_adjSwap hr]
  · rw [Y.afterCross_strandSeq (by simp [BothRed, hl]), Function.comp_apply]

/-- **The states of a far class have the same block weights**: a far crossing exchanges two black
strands of one block. -/
theorem IsFarReachable.blockPairing_eq (h : X.IsFarReachable Y) :
    X.blockPairing = Y.blockPairing :=
  h.of_forall_afterCross (C := fun Z => Z.blockPairing = Y.blockPairing)
    (fun _ _ hk hZ => (blockPairing_afterCross hk.color_adjLeft hk.color_adjRight).trans hZ) rfl

/-- The weight of the block of `p` is the weight of its strands to the left of `p`, plus the weight
of the strand at `p`, plus the weight of its strands to the right of `p`. -/
lemma blockPairing_redBlock_eq_add_sum (Y : KLRWObject P) (p : Fin P.numStrands) (j : V) :
    Y.blockPairing (Y.redBlock p) j = Y.blockPairingBefore p j + (Y.strandSeq p).pairing P j +
      ∑ q ∈ (Finset.Ioi p).filter (fun q => Y.redBlock q = Y.redBlock p),
        (Y.strandSeq q).pairing P j := by
  have hc : (Finset.Iic p)ᶜ = Finset.Ioi p := by ext; simp
  simp only [blockPairing, blockPairingBefore, Finset.sum_filter]
  rw [← Finset.sum_add_sum_compl (Finset.Iic p), hc, ← Finset.Iio_insert,
    Finset.sum_insert (by simp), ite_eq_left rfl, add_comm ((Y.strandSeq p).pairing P j)]

/-- The weight of a block is the weight of the strands to the left of its last strand plus the
weight of this strand. -/
lemma blockPairing_redBlock {p : Fin P.numStrands}
    (hp : ∀ q, p < q → Y.redBlock q ≠ Y.redBlock p) (j : V) :
    Y.blockPairing (Y.redBlock p) j =
      Y.blockPairingBefore p j + (Y.strandSeq p).pairing P j := by
  rw [blockPairing_redBlock_eq_add_sum, Finset.filter_eq_empty_iff.2, Finset.sum_empty, add_zero]
  exact fun q hq => hp q (Finset.mem_Ioi.1 hq)

/-- If the last strand of a block is black with label `i` and pairs to `1` with the weight of its
block to its left, the weight of the block has pairing `-1` with the simple coroot of `i`. -/
theorem blockPairing_redBlock_eq_neg_one {p : Fin P.numStrands} {i : V}
    (hp : ∀ q, p < q → Y.redBlock q ≠ Y.redBlock p) (hi : Y.strandSeq p = .black i)
    (h1 : Y.blockPairingBefore p i = 1) : Y.blockPairing (Y.redBlock p) i = -1 := by
  rw [blockPairing_redBlock hp, h1, hi, StrandData.pairing_black_self]
  rfl

/-! ## The sum over the blocks -/

/-- **The weights of the blocks add up to the weight of the structure**, for every finite set `s`
that contains all blocks of `Y`. -/
theorem sum_blockPairing {s : Finset ℕ} (hs : ∀ p, Y.redBlock p ∈ s) (j : V) :
    ∑ b ∈ s, Y.blockPairing b j = P.weight j :=
  (Finset.sum_fiberwise_of_maps_to (fun p _ => hs p) _).trans (Y.sum_pairing j)

/-- The weights of the blocks `0, …, numRed` add up to the weight of the structure. The block `0`
consists of the black strands to the left of the first red strand. -/
lemma sum_range_blockPairing (Y : KLRWObject P) (j : V) :
    ∑ b ∈ Finset.range (numRed + 1), Y.blockPairing b j = P.weight j :=
  sum_blockPairing (fun p => Finset.mem_range_succ_iff.2 (Y.redBlock_le p)) j

section TwoBlocks

variable {P : KLRWStructure Γ 2} {Y : KLRWObject P}

/-- If there are two red strands, the first strand is red and the weight is zero, then the
weights of the two blocks are opposite. -/
theorem blockPairing_one_add_blockPairing_two
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red) (hw : P.weight = 0)
    (j : V) : Y.blockPairing 1 j + Y.blockPairing 2 j = 0 := by
  have h := sum_blockPairing (redBlock_mem_Icc h0) j
  rwa [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), hw,
    BasisSpan.zero_apply] at h

/-- **Two blocks do not end with the same black label.** Let `Y` be a state with two red strands
and weight zero whose blocks are minuscule words. Let `p₁` be the last position of the block `1` of
a state `X₁` of the far class, and `p₂` the last position of the block `2` of a state `X₂` of the
far class. Then the strands at these positions are not both black with the same label. -/
theorem not_black_black_of_weight_eq_zero {X₁ X₂ : KLRWObject P}
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1) (hw : P.weight = 0)
    (hX₁ : X₁.IsFarReachable Y) (hX₂ : X₂.IsFarReachable Y) {p₁ p₂ : Fin P.numStrands}
    (hb₁ : X₁.redBlock p₁ = 1) (hp₁ : ∀ q, p₁ < q → X₁.redBlock q ≠ 1)
    (hb₂ : X₂.redBlock p₂ = 2) (hp₂ : ∀ q, p₂ < q → X₂.redBlock q ≠ 2) (i : V) :
    ¬ (X₁.strandSeq p₁ = .black i ∧ X₂.strandSeq p₂ = .black i) := by
  rintro ⟨hi₁, hi₂⟩
  have h₁ := blockPairing_redBlock_eq_neg_one (by rwa [hb₁]) hi₁
    (hX₁.blockPairingBefore_eq_one h1 _ _ hi₁)
  have h₂ := blockPairing_redBlock_eq_neg_one (by rwa [hb₂]) hi₂
    (hX₂.blockPairingBefore_eq_one h1 _ _ hi₂)
  have h := blockPairing_one_add_blockPairing_two h0 hw i
  rw [hb₁, hX₁.blockPairing_eq] at h₁
  rw [hb₂, hX₂.blockPairing_eq] at h₂
  omega

end TwoBlocks

end KLRWObject

end KLRW
