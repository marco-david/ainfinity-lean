/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Basic

/-! # States whose blocks are minuscule words

A block of a state `Y` is a red strand together with the black strands to its right, up to the next
red strand (`KLRW.KLRWObject.redBlock`). This file proves that `Y` is standard if the first strand
is red and the black strands of every block form a minuscule word for the label of the red strand
of the block: every black strand subtracts a simple root that has pairing `1` with the weight of the
strands of *its block* to its left.

For a state with several blocks this is weaker than the condition on the weight of all strands to
the left in `KLRW.KLRWObject.IsMinuscule`, which allows a red strand only at the two ends.

## Main definitions

* `KLRW.KLRWObject.blockPairingBefore Y p j`: the pairing `⟨αⱼ^∨, μ⟩` with the weight `μ` of the
  strands of the block of `p` to the left of `p`.
* `KLRW.KLRWObject.IsBlockMinuscule Y`: the first strand is red, and every black strand has
  pairing `1` with the weight of the strands of its block to its left.

## Main statements

* `KLRW.KLRWObject.blockPairingBefore_adjRight`: the pairing one position further to the right, in
  the same block.
* `KLRW.KLRWObject.blockPairingBefore_afterCross_of_ne`,
  `KLRW.KLRWObject.blockPairingBefore_afterCross_adjRight`: the pairings after a crossing of two
  black strands.
* `KLRW.KLRWObject.IsFarReachable.blockPairingBefore_eq_one`: if every black strand of a state has
  pairing `1` with the weight of its block, this holds for all states of the far class.
* `KLRW.KLRWObject.isStandard_of_blockPairingBefore_eq_one`: a state whose blocks are minuscule
  words is standard. `KLRW.KLRWObject.IsBlockMinuscule.isStandard` is the form for the predicate.
* `KLRW.KLRWObject.IsFarReachable.isBlockMinuscule`: the states of the far class of a state whose
  blocks are minuscule words have the same property.
* `KLRW.KLRWObject.IsBlockMinuscule.existsUnique_farRep`: the far class of such a state contains
  exactly one chosen state.
* `KLRW.KLRWObject.IsMinuscule.blockPairingBefore_eq_one`: the blocks of a minuscule state are
  minuscule words (`KLRW.KLRWObject.IsMinuscule.isBlockMinuscule`).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {X Y : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-! ## The weight of a block to the left of a position -/

/-- The pairing `⟨αⱼ^∨, μ⟩` of the simple coroot of `j` with the weight `μ` of the strands of the
block of `p` to the left of `p`: the label of the red strand of the block, if it is to the left
of `p`, minus the simple roots of the black strands of the block to the left of `p`. -/
def blockPairingBefore (Y : KLRWObject P) (p : Fin P.numStrands) (j : V) : ℤ :=
  ∑ q ∈ (Finset.Iio p).filter (fun q => Y.redBlock q = Y.redBlock p), (Y.strandSeq q).pairing P j

/-- A red strand is the first strand of its block. -/
lemma blockPairingBefore_of_color_eq_red {p : Fin P.numStrands}
    (hp : (Y.strandSeq p).color = .red) (j : V) : Y.blockPairingBefore p j = 0 := by
  rw [blockPairingBefore, Finset.filter_eq_empty_iff.2, Finset.sum_empty]
  exact fun q hq => (redBlock_lt_of_color_eq_red (Finset.mem_Iio.1 hq) hp).ne

/-- If the right strand of a crossing is black, the pairing at this strand is the pairing at the
left strand plus the pairing of the left strand. -/
lemma blockPairingBefore_adjRight (hr : (Y.strandSeq (adjRight k)).color = .black) (j : V) :
    Y.blockPairingBefore (adjRight k) j =
      Y.blockPairingBefore (adjLeft k) j + (Y.strandSeq (adjLeft k)).pairing P j := by
  have hk := (Y.redBlock_adjLeft_eq_adjRight_iff k).2 hr
  rw [blockPairingBefore, blockPairingBefore, ← hk, KLRW.Iio_adjRight, Finset.filter_insert,
    ite_eq_left rfl, Finset.sum_insert (by simp), add_comm]

/-- The pairing directly to the right of the red strand `m` is the label of this strand. -/
lemma AtCross.blockPairingBefore_adjRight {m : Fin numRed} {i : V}
    (h : Y.AtCross k (.red m) (.black i)) (j : V) :
    Y.blockPairingBefore (adjRight k) j = (P.redStrands m j : ℕ) := by
  rw [KLRWObject.blockPairingBefore_adjRight (by rw [h.2]; rfl),
    blockPairingBefore_of_color_eq_red (by rw [h.1]; rfl), h.1, StrandData.pairing_red, zero_add]

/-! ## The weight of a block after a crossing of two black strands -/

/-- A crossing of two black strands does not change the pairing at a position other than its right
strand. -/
lemma blockPairingBefore_afterCross_of_ne (hl : (Y.strandSeq (adjLeft k)).color = .black)
    (hr : (Y.strandSeq (adjRight k)).color = .black) {p : Fin P.numStrands}
    (hp : p ≠ adjRight k) (j : V) :
    (Y.afterCross k).blockPairingBefore p j = Y.blockPairingBefore p j := by
  have hred : ¬ Y.BothRed k := by simp [BothRed, hl]
  rw [blockPairingBefore, blockPairingBefore, redBlock_afterCross_of_color_eq (hl.trans hr.symm),
    Y.afterCross_strandSeq hred]
  conv_rhs => rw [← KLRW.image_adjSwap_Iio hp, Finset.filter_image,
    Finset.sum_image fun _ _ _ _ h => (adjSwap k).injective h]
  simp only [redBlock_adjSwap hr, Function.comp_apply]

/-- After a crossing of two black strands, the pairing at the right strand is the pairing at the
left strand before the crossing plus the pairing of the strand that was on the right. -/
lemma blockPairingBefore_afterCross_adjRight (hl : (Y.strandSeq (adjLeft k)).color = .black)
    (hr : (Y.strandSeq (adjRight k)).color = .black) (j : V) :
    (Y.afterCross k).blockPairingBefore (adjRight k) j =
      Y.blockPairingBefore (adjLeft k) j + (Y.strandSeq (adjRight k)).pairing P j := by
  have hred : ¬ Y.BothRed k := by simp [BothRed, hl]
  rw [KLRWObject.blockPairingBefore_adjRight
      ((color_afterCross_of_color_eq (hl.trans hr.symm) _).trans hr),
    blockPairingBefore_afterCross_of_ne hl hr (adjLeft_ne_adjRight k),
    Y.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjLeft]

/-- A far crossing does not change the pairing of the strands with the weight of their block: the
pairing of the strand at `q` after the crossing is its pairing before the crossing, at its previous
position. -/
lemma IsFarCross.blockPairingBefore_afterCross {Γ : SimpleGraph V} {numRed : ℕ}
    {P : KLRWStructure Γ numRed} [DecidableRel Γ.Adj] {M : KLRWObject P}
    {k : Fin (P.numStrands - 1)} (hk : M.IsFarCross k) {q : Fin P.numStrands} {i : V}
    (hq : M.strandSeq (adjSwap k q) = .black i) :
    (M.afterCross k).blockPairingBefore q i = M.blockPairingBefore (adjSwap k q) i := by
  have hl := hk.color_adjLeft
  have hr := hk.color_adjRight
  obtain ⟨b, c, ⟨hL, hR⟩, hne, hadj⟩ := hk
  rcases eq_or_ne q (adjRight k) with rfl | hqR
  · rw [adjSwap_adjRight, hL] at hq
    rw [blockPairingBefore_afterCross_adjRight hl hr, adjSwap_adjRight, hR,
      ← StrandData.black.inj hq, StrandData.pairing_black_of_far hne.symm (fun h => hadj h.symm),
      add_zero]
  rw [blockPairingBefore_afterCross_of_ne hl hr hqR]
  rcases eq_or_ne q (adjLeft k) with rfl | hqL
  · rw [adjSwap_adjLeft, hR] at hq
    rw [adjSwap_adjLeft, KLRWObject.blockPairingBefore_adjRight hr, hL, ← StrandData.black.inj hq,
      StrandData.pairing_black_of_far hne hadj, add_zero]
  · rw [adjSwap_apply_of_ne k hqL hqR]

/-! ## States whose blocks are minuscule words -/

/-- A far crossing preserves the condition that every black strand has pairing `1` with the weight
of its block to its left. -/
lemma IsFarCross.blockPairingBefore_afterCross_eq_one (hk : Y.IsFarCross k)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (p : Fin P.numStrands) (i : V) (hp : (Y.afterCross k).strandSeq p = .black i) :
    (Y.afterCross k).blockPairingBefore p i = 1 := by
  rw [hk.strandSeq_afterCross] at hp
  exact (hk.blockPairingBefore_afterCross hp).trans (h1 _ i hp)

/-- If every black strand of `Y` has pairing `1` with the weight of its block to its left, then
this holds for every state of the far class of `Y`. -/
lemma IsFarReachable.blockPairingBefore_eq_one (h : X.IsFarReachable Y)
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1) :
    ∀ p i, X.strandSeq p = .black i → X.blockPairingBefore p i = 1 :=
  h.of_forall_afterCross
    (C := fun Z => ∀ p i, Z.strandSeq p = .black i → Z.blockPairingBefore p i = 1)
    (fun _ _ hk => hk.blockPairingBefore_afterCross_eq_one) h1

/-- If the blocks of `Y` are minuscule words, two neighbouring black strands have distinct
labels. -/
lemma not_sameBlack_of_blockPairingBefore_eq_one
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (k : Fin (P.numStrands - 1)) (i : V) : ¬ Y.SameBlack k i := by
  rintro ⟨hL, hR⟩
  have h := h1 _ i hR
  rw [KLRWObject.blockPairingBefore_adjRight (by rw [hR]; rfl), h1 _ i hL, hL,
    StrandData.pairing_black_self] at h
  exact absurd h (by decide)

/-- If the blocks of `Y` are minuscule words, there are no neighbouring black strands `i`, `j`, `i`
with `i` and `j` adjacent. -/
lemma not_braidAdjacent_of_blockPairingBefore_eq_one
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1)
    (k : Fin (P.numStrands - 2)) (i j : V) : ¬ Y.BraidAdjacent k i j := by
  rintro ⟨hadj, h₁, h₂, h₃⟩
  have hL := KLRWObject.blockPairingBefore_adjRight (Y := Y) (k := braidCrossLeft k)
    (by rw [adjRight_braidCrossLeft, h₂]; rfl) i
  have hR := KLRWObject.blockPairingBefore_adjRight (Y := Y) (k := braidCrossRight k)
    (by rw [adjRight_braidCrossRight, h₃]; rfl) i
  rw [adjRight_braidCrossLeft, adjLeft_braidCrossLeft, h1 _ i h₁, h₁,
    StrandData.pairing_black_self] at hL
  rw [adjRight_braidCrossRight, adjLeft_braidCrossRight, h1 _ i h₃, h₂,
    StrandData.pairing_black_of_adj hadj.symm, hL] at hR
  exact absurd hR (by decide)

/-- If the blocks of `Y` are minuscule words, a black strand directly to the right of a red strand
has pairing `1` with its label. -/
lemma AtCross.redStrands_eq_one_of_blockPairingBefore_eq_one
    (h1 : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1) {m : Fin numRed} {i : V}
    (h : Y.AtCross k (.red m) (.black i)) : P.redStrands m i = 1 := by
  exact_mod_cast (h.blockPairingBefore_adjRight i).symm.trans (h1 _ i h.2)

/-- **A state whose blocks are minuscule words is standard.** The first strand is red, and every
black strand subtracts a simple root that has pairing `1` with the weight of the strands of its
block to its left. -/
theorem isStandard_of_blockPairingBefore_eq_one
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red)
    (h1 : ∀ (p : Fin P.numStrands) (i : V), Y.strandSeq p = .black i →
      Y.blockPairingBefore p i = 1) : Y.IsStandard where
  color_eq_red_of_val_eq_zero := h0
  not_sameBlack hW :=
    not_sameBlack_of_blockPairingBefore_eq_one (hW.blockPairingBefore_eq_one h1)
  not_braidAdjacent hW :=
    not_braidAdjacent_of_blockPairingBefore_eq_one (hW.blockPairingBefore_eq_one h1)
  redStrands_eq_one hW h :=
    h.redStrands_eq_one_of_blockPairingBefore_eq_one (hW.blockPairingBefore_eq_one h1)

/-! ## Minuscule states -/

/-- In a minuscule state, every strand to the left of a black strand is in its block. -/
lemma IsMinuscule.redBlock_eq_of_le (hY : Y.IsMinuscule) {p q : Fin P.numStrands} (hqp : q ≤ p)
    (hp : (Y.strandSeq p).color = .black) : Y.redBlock q = Y.redBlock p := by
  refine redBlock_eq_of_forall_black hqp fun r hqr hrp =>
    (StrandColor.eq_black_or_eq_red _).resolve_right fun hr => ?_
  have hne : r ≠ p := fun h => by simp [h, hp] at hr
  have := hY.val_eq_zero_or_of_color_eq_red r hr
  omega

/-- In a minuscule state, the weight of the block to the left of a black strand is the weight of
all strands to its left. -/
lemma IsMinuscule.blockPairingBefore_eq_pairingBefore (hY : Y.IsMinuscule) {p : Fin P.numStrands}
    (hp : (Y.strandSeq p).color = .black) (j : V) :
    Y.blockPairingBefore p j = Y.pairingBefore p j := by
  rw [blockPairingBefore, pairingBefore, Finset.filter_true_of_mem]
  exact fun q hq => hY.redBlock_eq_of_le (Finset.mem_Iio.1 hq).le hp

/-- The blocks of a minuscule state are minuscule words: every black strand has pairing `1` with
the weight of its block to its left. -/
lemma IsMinuscule.blockPairingBefore_eq_one (hY : Y.IsMinuscule) {p : Fin P.numStrands} {i : V}
    (hp : Y.strandSeq p = .black i) : Y.blockPairingBefore p i = 1 :=
  (hY.blockPairingBefore_eq_pairingBefore (by rw [hp]; rfl) i).trans
    (hY.pairingBefore_eq_one p i hp)

/-! ## The predicate -/

section IsBlockMinuscule

-- The variables are declared again: `[DecidableRel Γ.Adj]` comes after `P`, `X` and `Y` here.
variable {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed} {X Y : KLRWObject P}
variable [DecidableRel Γ.Adj]

/-- The blocks of `Y` are minuscule words: the first strand is red, and every black strand, with
label `i`, has pairing `1` with the weight of the strands of its block to its left. -/
structure IsBlockMinuscule (Y : KLRWObject P) : Prop where
  /-- The first strand is red. -/
  color_eq_red_of_val_eq_zero : ∀ p : Fin P.numStrands, p.val = 0 → (Y.strandSeq p).color = .red
  /-- Every black strand has pairing `1` with the weight of its block to its left. -/
  blockPairingBefore_eq_one : ∀ p i, Y.strandSeq p = .black i → Y.blockPairingBefore p i = 1

/-- A state whose blocks are minuscule words is standard. -/
theorem IsBlockMinuscule.isStandard (hY : Y.IsBlockMinuscule) : Y.IsStandard :=
  isStandard_of_blockPairingBefore_eq_one hY.1 hY.2

/-- If the blocks of `Y` are minuscule words, so are the blocks of all states of its far class. -/
lemma IsFarReachable.isBlockMinuscule (h : X.IsFarReachable Y) (hY : Y.IsBlockMinuscule) :
    X.IsBlockMinuscule :=
  ⟨fun p hp => (h.color_eq p).trans (hY.1 p hp), h.blockPairingBefore_eq_one hY.2⟩

/-- The blocks are minuscule words for all states of a far class or for none. -/
lemma IsFarReachable.isBlockMinuscule_iff (h : X.IsFarReachable Y) :
    X.IsBlockMinuscule ↔ Y.IsBlockMinuscule :=
  ⟨h.symm.isBlockMinuscule, h.isBlockMinuscule⟩

/-- The far class of a state whose blocks are minuscule words contains exactly one chosen state, and
the blocks of the chosen state are minuscule words as well. -/
lemma IsBlockMinuscule.existsUnique_farRep (hY : Y.IsBlockMinuscule) :
    ∃! X : KLRWObject P, (X.farRep = X ∧ X.IsBlockMinuscule) ∧ X.IsFarReachable Y :=
  have h := Y.isFarReachable_farRep
  ⟨Y.farRep, ⟨⟨Y.farRep_farRep, h.isBlockMinuscule hY⟩, h⟩,
    fun _ hX => hX.1.1.symm.trans hX.2.farRep_eq⟩

/-- The blocks of a minuscule state are minuscule words. -/
lemma IsMinuscule.isBlockMinuscule (hY : Y.IsMinuscule) : Y.IsBlockMinuscule :=
  ⟨hY.1, fun _ _ => hY.blockPairingBefore_eq_one⟩

end IsBlockMinuscule

end KLRWObject

end KLRW
