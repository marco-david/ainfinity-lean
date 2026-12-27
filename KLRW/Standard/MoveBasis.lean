/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange
public import KLRW.Standard.BlockMove
public import KLRW.Standard.BlockWeight
public import KLRW.Standard.Independence
public import KLRW.Standard.MoveStrand
public import KLRW.Standard.ShuffleLast

/-! # Moving a strand on the basis of a standard module

The standard module of a state `Y` has a basis indexed by the pairs `(Z, σ)` in
`KLRW.KLRWObject.standardIndexSet Y`, the *cuts* of `Z` for `Y`. Let `ℓ` be the last position. This
file studies the position `σ ℓ` of the last strand of `Z` in the source of the shuffle, and computes
the product of a basis element with the diagram `KLRW.pushRightMorph θ Y a q₀` of a black strand
that moves from the position `a` of a red strand of `Y` to its right.

## Main statements

* `KLRW.KLRWObject.redBlock_ne_of_mem_standardIndexSet`: the last strand of `Z` is at the end of a
  block.
* `KLRW.KLRWObject.blockPairing_two_eq_neg_one_of_apply_last_eq`,
  `KLRW.KLRWObject.blockPairing_two_eq_one_of_apply_last_ne`: for two blocks and weight zero, the
  weight of the second block determines at the end of which block the last strand is. The converse
  statements are `KLRW.KLRWObject.apply_last_eq_of_blockPairing_two` and
  `KLRW.KLRWObject.val_apply_last_add_one_of_blockPairing_two`.
* `KLRW.klrwHom_le_standardIdeal_of_blockPairing_two_ne`: for two blocks and weight zero, if the
  blocks of `Y` are minuscule words and its last block does not have pairing `1` or `-1` with the
  label of the last strand of `Z`, every morphism from `Y` to `Z` lies in the ideal of `Y`.
* `KLRW.standardMorph_mul_pushRightMorph`: the moving strand sends the basis element of `(Z, σ)`
  with `σ ℓ = ℓ` to the basis element of `(Z, cyclePerm a ℓ * σ)`.
* `KLRW.KLRWObject.cyclePerm_inv_mul_mem_standardIndexSet`: conversely, if `(Z, π)` is a cut, then
  `σ = (cyclePerm (π ℓ) ℓ)⁻¹ * π` is a cut of `Z` for its own source.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## The position of the last strand -/

namespace KLRWObject

variable {Y Z : KLRWObject P} {ℓ a : Fin P.numStrands} {σ : Equiv.Perm (Fin P.numStrands)}

/-- **The last strand of a cut is at the end of a block**: no position to the right of `σ ℓ` is in
the block of `σ ℓ`. -/
theorem redBlock_ne_of_mem_standardIndexSet (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, σ) ∈ Y.standardIndexSet) :
    ∀ q, σ ℓ < q → Y.redBlock q ≠ Y.redBlock (σ ℓ) :=
  fun _ => blk_ne_of_mem_shuffleSet hℓ h.1

/-- The last strand of a cut stays at the last position, or it is directly to the left of a red
strand of `Y`. -/
theorem apply_last_eq_or_exists_color_eq_red (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, σ) ∈ Y.standardIndexSet) :
    σ ℓ = ℓ ∨ ∃ r : Fin P.numStrands, r.val = (σ ℓ).val + 1 ∧
      (Y.strandSeq r).color = .red := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  have hlt : (σ ℓ).val < P.numStrands - 1 := by rw [Fin.ext_iff] at hne; omega
  refine ⟨adjRight ⟨_, hlt⟩, val_adjRight _, ?_⟩
  by_contra hr
  have hr' := (StrandColor.eq_black_or_eq_red _).resolve_right hr
  exact redBlock_ne_of_mem_standardIndexSet hℓ h _ (Fin.lt_def.2 (by simp))
    ((Y.redBlock_adjLeft_eq_adjRight_iff ⟨_, hlt⟩).2 hr').symm

/-! ## The type of a cut -/

section TwoBlocks

variable {P : KLRWStructure Γ 2} {Y Z : KLRWObject P} {ℓ a : Fin P.numStrands}
variable {σ : Equiv.Perm (Fin P.numStrands)}

/-- If the last strand of a cut does not stay at the last position, it is at the end of the
first block. -/
lemma redBlock_apply_last_eq_one (hℓ : ℓ.val + 1 = P.numStrands)
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hσ : σ ℓ ≠ ℓ) : Y.redBlock (σ ℓ) = 1 := by
  obtain ⟨r, hr, hred⟩ := (apply_last_eq_or_exists_color_eq_red hℓ h).resolve_left hσ
  have := redBlock_lt_of_color_eq_red (p := σ ℓ) (Fin.lt_def.2 (by omega)) hred
  have := Y.redBlock_le r
  have := one_le_redBlock h0 (σ ℓ)
  omega

/-- If the last strand of a cut does not stay at the last position, it is directly to the left
of the last red strand of `Y`. -/
theorem val_apply_last_add_one_of_apply_last_ne (hℓ : ℓ.val + 1 = P.numStrands)
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hσ : σ ℓ ≠ ℓ) : (σ ℓ).val + 1 = a.val := by
  obtain ⟨r, hr, hred⟩ := (apply_last_eq_or_exists_color_eq_red hℓ h).resolve_left hσ
  have hra : r ≤ a := not_lt.1 fun hlt => by simp [hblack r hlt] at hred
  obtain rfl | hlt := hra.eq_or_lt
  · exact hr.symm
  have := redBlock_lt_of_color_eq_red (p := σ ℓ) (Fin.lt_def.2 (by omega)) hred
  have := redBlock_lt_of_color_eq_red hlt ha
  have := Y.redBlock_le a
  have := one_le_redBlock h0 (σ ℓ)
  omega

end TwoBlocks

section Weight

variable [DecidableRel Γ.Adj] {i : V}

/-- If the blocks of `Y` are minuscule words and the last strand of a cut `(Z, σ)` is black with
label `i`, the weight of the block of `σ ℓ` has pairing `-1` with the simple coroot of `i`. -/
theorem blockPairing_redBlock_apply_last (hℓ : ℓ.val + 1 = P.numStrands)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hi : Z.strandSeq ℓ = .black i) :
    Y.blockPairing (Y.redBlock (σ ℓ)) i = -1 := by
  have hU := (strandSeq_shuffleSource_apply h.1 ℓ).trans hi
  rw [← h.2.blockPairing_eq, ← h.2.redBlock_eq]
  refine blockPairing_redBlock_eq_neg_one ?_ hU (h.2.blockPairingBefore_eq_one h1 _ _ hU)
  rw [h.2.redBlock_eq]
  exact redBlock_ne_of_mem_standardIndexSet hℓ h

variable {P : KLRWStructure Γ 2} {Y Z : KLRWObject P} {ℓ a : Fin P.numStrands}
variable {σ : Equiv.Perm (Fin P.numStrands)}

/-- If the last strand of a cut is black with label `i` and stays at the last position, the
second block of `Y` has pairing `-1` with the simple coroot of `i`. -/
theorem blockPairing_two_eq_neg_one_of_apply_last_eq (hℓ : ℓ.val + 1 = P.numStrands)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hi : Z.strandSeq ℓ = .black i) (hσ : σ ℓ = ℓ) :
    Y.blockPairing 2 i = -1 := by
  have := blockPairing_redBlock_apply_last hℓ h1 h hi
  rwa [hσ, Y.redBlock_last hℓ] at this

/-- If the last strand of a cut is black with label `i` and does not stay at the last position,
the second block of `Y` has pairing `1` with the simple coroot of `i`. -/
theorem blockPairing_two_eq_one_of_apply_last_ne (hℓ : ℓ.val + 1 = P.numStrands)
    (hw : P.weight = 0) (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hi : Z.strandSeq ℓ = .black i) (hσ : σ ℓ ≠ ℓ) :
    Y.blockPairing 2 i = 1 := by
  have h₁ := blockPairing_redBlock_apply_last hℓ h1 h hi
  rw [redBlock_apply_last_eq_one hℓ h0 h hσ] at h₁
  have := blockPairing_one_add_blockPairing_two h0 hw i
  omega

/-- If the second block of `Y` has pairing `-1` with the label of the last strand of a cut, this
strand stays at the last position. -/
theorem apply_last_eq_of_blockPairing_two (hℓ : ℓ.val + 1 = P.numStrands)
    (hw : P.weight = 0) (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hi : Z.strandSeq ℓ = .black i)
    (h2 : Y.blockPairing 2 i = -1) : σ ℓ = ℓ := by
  by_contra hσ
  have := blockPairing_two_eq_one_of_apply_last_ne hℓ hw h0 h1 h hi hσ
  omega

/-- If the second block of `Y` has pairing `1` with the label of the last strand of a cut, this
strand is directly to the left of the last red strand of `Y`. -/
theorem val_apply_last_add_one_of_blockPairing_two (hℓ : ℓ.val + 1 = P.numStrands)
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (ha : (Y.strandSeq a).color = .red) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hi : Z.strandSeq ℓ = .black i)
    (h2 : Y.blockPairing 2 i = 1) : (σ ℓ).val + 1 = a.val := by
  refine val_apply_last_add_one_of_apply_last_ne hℓ h0 ha hblack h fun hσ => ?_
  have := blockPairing_two_eq_neg_one_of_apply_last_eq hℓ h1 h hi hσ
  omega

end Weight

end KLRWObject

/-! ## The moving strand on a basis element -/

section Move

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
variable {Y Z : KLRWObject P} {ℓ a q₀ : Fin P.numStrands} {σ : Equiv.Perm (Fin P.numStrands)}
variable {i : V}

/-- If the last strand of a cut is black with label `i` and stays at the last position, this
position is free in the source of the cut. -/
lemma isRightFree_shuffleSource_last (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hσ : σ ℓ = ℓ) (hi : Z.strandSeq ℓ = .black i) :
    (shuffleSource Z σ).IsRightFree i ℓ :=
  ⟨(strandSeq_shuffleSource_of_apply_eq h.1.2 hσ).trans hi, fun r hr => by
    rw [Fin.lt_def] at hr
    omega⟩

/-- If a cut of `Z` for `Y` keeps the last strand, which is black with label `i`, at the last
position, then `Y` has a free position with the label `i` to the right of the red strand at
`a`. -/
lemma KLRWObject.exists_isRightFree_of_mem_standardIndexSet {numRed : ℕ}
    {P : KLRWStructure Γ numRed} {Y Z : KLRWObject P} {ℓ a : Fin P.numStrands}
    {σ : Equiv.Perm (Fin P.numStrands)} (hℓ : ℓ.val + 1 = P.numStrands)
    (ha : (Y.strandSeq a).color = .red) (hi : Z.strandSeq ℓ = .black i)
    (h : (Z, σ) ∈ Y.standardIndexSet) (hσ : σ ℓ = ℓ) : ∃ q₀, a < q₀ ∧ Y.IsRightFree i q₀ := by
  have hfree := isRightFree_shuffleSource_last hℓ h hσ hi
  rw [← h.2.color_eq] at ha
  have hne : a ≠ ℓ := fun hne => by simp [hne, hfree.color_eq] at ha
  exact h.2.symm.exists_isRightFree ha (lt_of_le_of_ne (by omega) hne) hfree

/-- **The cut after the strand has moved.** Let `(Z, σ)` be a cut for `Y` whose last strand is
black with label `i` and stays at the last position, and let `q₀` be the free position of `Y` with
the label `i`, to the right of a red strand at `a`. Then `(Z, cyclePerm a ℓ * σ)` is a cut for
`Y.pullLeft a q₀`. -/
theorem cyclePerm_mul_mem_standardIndexSet (hℓ : ℓ.val + 1 = P.numStrands)
    (ha : (Y.strandSeq a).color = .red) (h : (Z, σ) ∈ Y.standardIndexSet) (hσ : σ ℓ = ℓ)
    (hi : Z.strandSeq ℓ = .black i) (haq₀ : a < q₀) (hq₀ : Y.IsRightFree i q₀) :
    (Z, cyclePerm a.val ℓ.val * σ) ∈ (Y.pullLeft a q₀).standardIndexSet := by
  have haℓ : a < ℓ := Fin.lt_def.2 (by omega)
  have hfar := (farMorph_mul_pushRightMorph (.one ℤ Γ) h.2 ha haq₀ hq₀
    (isRightFree_shuffleSource_last hℓ h hσ hi)).1
  refine ⟨?_, ?_⟩
  · rw [← hfar.redBlock_eq]
    exact cyclePerm_mul_mem_shuffleSet_redBlock hℓ hσ (by rw [hi, StrandData.color_black])
      (by rw [h.2.redBlock_eq]; exact h.1) haℓ ((h.2.color_eq a).trans ha)
  · rwa [shuffleSource_cyclePerm_mul Z hℓ hσ haℓ.le]

/-- **The moving strand on a basis element.** Let `(Z, σ)` be a cut for `Y` whose last strand is
black with label `i` and stays at the last position, and let `q₀` be the free position of `Y` with
the label `i`, to the right of a red strand at `a`. The basis element of `(Z, σ)` after the strand
that moves right from `a` to `q₀` is the basis element of `(Z, cyclePerm a ℓ * σ)`. -/
theorem standardMorph_mul_pushRightMorph (hℓ : ℓ.val + 1 = P.numStrands)
    (ha : (Y.strandSeq a).color = .red) (h : (Z, σ) ∈ Y.standardIndexSet) (hσ : σ ℓ = ℓ)
    (hi : Z.strandSeq ℓ = .black i) (haq₀ : a < q₀) (hq₀ : Y.IsRightFree i q₀) :
    standardMorph θ Y (Z, σ) * pushRightMorph θ Y a q₀ =
      standardMorph θ (Y.pullLeft a q₀) (Z, cyclePerm a.val ℓ.val * σ) := by
  have haℓ : a.val ≤ ℓ.val := by omega
  have hmul := (farMorph_mul_pushRightMorph θ h.2 ha haq₀ hq₀
    (isRightFree_shuffleSource_last hℓ h hσ hi)).2
  dsimp only [standardMorph]
  rw [mul_assoc, hmul, ← mul_assoc, shuffleMorph_cyclePerm_mul θ Z hℓ hσ haℓ,
    shuffleSource_cyclePerm_mul Z hℓ hσ haℓ]

end Move

/-! ## States without cuts -/

section NoCuts

variable {S : Type*} [CommRing S] [DecidableRel Γ.Adj] {P : KLRWStructure Γ 2} {θ : KLRWParams S Γ}
variable {W Y₂ : KLRWObject P} {i : V} {ℓ : Fin P.numStrands}

/-- Let `P` have two red strands and weight zero, let the blocks of `Y₂` be minuscule words, and let
the last strand of `W` be black with the label `i`. If the last block of `Y₂` has a pairing other
than `1` and `-1` with the simple coroot of `i`, then `W` has no cut for `Y₂`. -/
lemma KLRWObject.IsBlockMinuscule.notMem_standardIndexSet_of_blockPairing_two_ne
    (hY₂ : Y₂.IsBlockMinuscule) (hw : P.weight = 0) (hℓ : ℓ.val + 1 = P.numStrands)
    (hW : W.strandSeq ℓ = .black i) (h1 : Y₂.blockPairing 2 i ≠ 1)
    (h2 : Y₂.blockPairing 2 i ≠ -1) (σ : Equiv.Perm (Fin P.numStrands)) :
    (W, σ) ∉ Y₂.standardIndexSet := fun h => by
  by_cases hσ : σ ℓ = ℓ
  · exact h2 (blockPairing_two_eq_neg_one_of_apply_last_eq hℓ hY₂.2 h hW hσ)
  · exact h1 (blockPairing_two_eq_one_of_apply_last_ne hℓ hw hY₂.1 hY₂.2 h hW hσ)

/-- **States without cuts.** Let `P` have two red strands and weight zero, let the blocks of `Y₂`
be minuscule words, and let the last strand of `W` be black with the label `i`. If the last block
of `Y₂` has a pairing other than `1` and `-1` with the simple coroot of `i`, then every morphism
from `Y₂` to `W` lies in the ideal of `Y₂` (the parameters `t` and `u` are units). -/
theorem klrwHom_le_standardIdeal_of_blockPairing_two_ne (hY₂ : Y₂.IsBlockMinuscule)
    (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hℓ : ℓ.val + 1 = P.numStrands) (hW : W.strandSeq ℓ = .black i)
    (h1 : Y₂.blockPairing 2 i ≠ 1) (h2 : Y₂.blockPairing 2 i ≠ -1) :
    klrwHom θ Y₂ W ≤ (standardIdeal θ Y₂).restrictScalars S := by
  refine (klrwHom_le_span_shuffleMorph_mul_farMorph_sup hY₂.isStandard ht hu W).trans
    (sup_le (Submodule.span_le.2 ?_) le_rfl)
  rintro _ ⟨σ, hσ, hfar, -⟩
  exact (hY₂.notMem_standardIndexSet_of_blockPairing_two_ne hw hℓ hW h1 h2 σ ⟨hσ, hfar⟩).elim

end NoCuts

/-! ## Moving the last strand back -/

namespace KLRWObject

variable {Y Z : KLRWObject P} {ℓ a p : Fin P.numStrands} {π : Equiv.Perm (Fin P.numStrands)}

/-- The strand at a position `p` with `π ℓ ≤ p < ℓ` of the source of `(cyclePerm (π ℓ) ℓ)⁻¹ * π` has
the color of the strand of `Y` at the position `p + 1`, for a cut `(Z, π)` for `Y`. -/
lemma color_shuffleSource_cyclePerm_inv_mul (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, π) ∈ Y.standardIndexSet) (hZ : (Z.strandSeq ℓ).color = .black) (hp : π ℓ ≤ p)
    {r : Fin P.numStrands} (hr : r.val = p.val + 1) :
    ((shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).strandSeq p).color =
      (Y.strandSeq r).color := by
  rw [← strandSeq_shuffleSource_cyclePerm_inv_mul_last hℓ h.1.2] at hZ
  rw [← strandSeq_pullLeft_of_mem hZ hp (by omega) hr,
    pullLeft_shuffleSource_cyclePerm_inv_mul hℓ, h.2.color_eq]

/-- If the strand of `Y` directly to the right of `π ℓ` is red, the strand at `π ℓ` of the source of
`(cyclePerm (π ℓ) ℓ)⁻¹ * π` is red. -/
theorem color_shuffleSource_cyclePerm_inv_mul_eq_red (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, π) ∈ Y.standardIndexSet) (hZ : (Z.strandSeq ℓ).color = .black)
    (haπ : a.val = (π ℓ).val + 1) (ha : (Y.strandSeq a).color = .red) :
    ((shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).strandSeq (π ℓ)).color = .red :=
  (color_shuffleSource_cyclePerm_inv_mul hℓ h hZ le_rfl haπ).trans ha

/-- If the strands of `Y` to the right of the position `π ℓ + 1` are black, the strands to the right
of `π ℓ` of the source of `(cyclePerm (π ℓ) ℓ)⁻¹ * π` are black. -/
theorem color_shuffleSource_cyclePerm_inv_mul_eq_black (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, π) ∈ Y.standardIndexSet) (hZ : (Z.strandSeq ℓ).color = .black)
    (haπ : a.val = (π ℓ).val + 1) (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (hp : π ℓ < p) :
    ((shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).strandSeq p).color = .black := by
  by_cases hpℓ : p = ℓ
  · rwa [hpℓ, strandSeq_shuffleSource_cyclePerm_inv_mul_last hℓ h.1.2]
  have hlt : p.val + 1 < P.numStrands := by rw [Fin.ext_iff] at hpℓ; omega
  rw [color_shuffleSource_cyclePerm_inv_mul hℓ h hZ hp.le (r := ⟨p.val + 1, hlt⟩) rfl]
  exact hblack _ (Fin.lt_def.2 (by rw [Fin.lt_def] at hp; dsimp only; omega))

/-- The strands other than the last strand are in the same blocks in the source of
`(cyclePerm (π ℓ) ℓ)⁻¹ * π` as in `Y`, for a cut `(Z, π)` for `Y`. -/
lemma redBlock_shuffleSource_cyclePerm_inv_mul (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, π) ∈ Y.standardIndexSet) (hZ : (Z.strandSeq ℓ).color = .black)
    {r : Fin P.numStrands} (hr : r ≠ ℓ) :
    (shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).redBlock r =
      Y.redBlock (cyclePerm (π ℓ).val ℓ.val r) := by
  rw [← strandSeq_shuffleSource_cyclePerm_inv_mul_last hℓ h.1.2] at hZ
  rw [← h.2.redBlock_eq, ← pullLeft_shuffleSource_cyclePerm_inv_mul hℓ Z π,
    redBlock_pullLeft_cyclePerm hZ (by omega) hr]

/-- **Moving the last strand back gives a cut.** If `(Z, π)` is a cut for `Y` and the last strand
of `Z` is black, then `σ = (cyclePerm (π ℓ) ℓ)⁻¹ * π` is a shuffle into `Z` for the blocks of its
source. -/
theorem cyclePerm_inv_mul_mem_shuffleSet (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, π) ∈ Y.standardIndexSet) (hZ : (Z.strandSeq ℓ).color = .black) :
    (cyclePerm (π ℓ).val ℓ.val)⁻¹ * π ∈
      shuffleSet (shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).redBlock Z := by
  have hσ := cyclePerm_inv_mul_apply_last hℓ π
  refine ⟨fun p q hpq hb => ?_, isCrossable_normalWord_cyclePerm_inv_mul hℓ h.1.2⟩
  have hp : p ≠ ℓ := fun hp => by rw [hp, Fin.lt_def] at hpq; omega
  by_cases hq : q = ℓ
  · rw [hq, Equiv.Perm.inv_eq_iff_eq.2 hσ.symm]
    exact inv_apply_lt_last hℓ hσ hp
  rw [redBlock_shuffleSource_cyclePerm_inv_mul hℓ h hZ hp,
    redBlock_shuffleSource_cyclePerm_inv_mul hℓ h hZ hq] at hb
  rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  exact h.1.1 _ _ ((cyclePerm_lt_iff (by omega) hp hq).2 hpq) hb

/-- If `(Z, π)` is a cut and the last strand of `Z` is black, then
`(Z, (cyclePerm (π ℓ) ℓ)⁻¹ * π)` is a cut for the source of this shuffle. -/
theorem cyclePerm_inv_mul_mem_standardIndexSet (hℓ : ℓ.val + 1 = P.numStrands)
    (h : (Z, π) ∈ Y.standardIndexSet) (hZ : (Z.strandSeq ℓ).color = .black) :
    (Z, (cyclePerm (π ℓ).val ℓ.val)⁻¹ * π) ∈
      (shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).standardIndexSet :=
  ⟨cyclePerm_inv_mul_mem_shuffleSet hℓ h hZ, .refl _⟩

end KLRWObject

end KLRW
