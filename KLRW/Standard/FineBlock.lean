/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.RelativeBlock
public import KLRW.Standard.Basic

/-! # The fine blocks of a state

The blocks of a state `Y` (`KLRW.KLRWObject.redBlock`) consist of a red strand and the black
strands to its right. The *fine blocks* cut each of them in two: the red strand alone, and the
black strands. A diagram inside the fine blocks never crosses a red strand.

This file compares the diagrams inside the blocks with the diagrams inside the fine blocks, for
states whose strands have the colors of the strands of `Y` at every position. It uses the relative
block decomposition of `KLRW/Basis/RelativeBlock.lean`.

## Main definitions

* `KLRW.KLRWObject.fineBlock Y p`: the number of the fine block of the position `p`.

## Main statements

* `KLRW.blockHom_redBlock_le_blockHom_fineBlock`: between two states with the colors of `Y`, a
  diagram inside the blocks is a diagram inside the fine blocks.
* `KLRW.exists_eq_mul_wordMorph_cross_of_mem_blockHom_redBlock`: let `U` and `W` have the colors
  of `Y`, and let `U'` be `U` after the crossing of a red strand with the black strand to its
  right. A diagram inside the blocks from `U'` to `W` begins with the crossing back to `U`.
* `KLRW.KLRWObject.IsFarReachable.farMorph_mem_blockHom`,
  `KLRW.KLRWObject.Exit.comorph_mem_blockHom`: the far morphisms from `Y`, and the morphisms of
  the exits of `Y` whose right strand is black, are diagrams inside the blocks.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {Y : KLRWObject P}

/-! ## Fine blocks -/

/-- The fine block of a position: every red strand of `Y` is a fine block of its own, and the
black strands of a block of `Y` form one fine block. The fine blocks are numbered from left to
right. -/
def fineBlock (Y : KLRWObject P) (p : Fin P.numStrands) : ℕ :=
  2 * Y.redBlock p + if (Y.strandSeq p).color = .red then 0 else 1

/-- The fine blocks are consecutive, from left to right. -/
lemma fineBlock_monotone (Y : KLRWObject P) : Monotone Y.fineBlock := by
  intro p q h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  have := Y.redBlock_monotone h.le
  by_cases hq : (Y.strandSeq q).color = .red
  · have := redBlock_lt_of_color_eq_red h hq
    simp only [fineBlock]
    split_ifs <;> omega
  · simp only [fineBlock, hq, reduceIte]
    split_ifs <;> omega

/-- Positions in the same fine block are in the same block. -/
lemma redBlock_eq_of_fineBlock_eq {p q : Fin P.numStrands}
    (h : Y.fineBlock p = Y.fineBlock q) : Y.redBlock p = Y.redBlock q := by
  simp only [fineBlock] at h
  split_ifs at h <;> omega

/-- Positions in the same fine block have strands of the same color. -/
lemma color_eq_of_fineBlock_eq {p q : Fin P.numStrands}
    (h : Y.fineBlock p = Y.fineBlock q) :
    (Y.strandSeq p).color = .red ↔ (Y.strandSeq q).color = .red := by
  simp only [fineBlock] at h
  split_ifs at h with hp hq hq <;> simp [hp, hq] <;> omega

/-- A red strand is alone in its fine block. -/
lemma eq_of_fineBlock_eq_of_color_eq_red {p q : Fin P.numStrands}
    (hp : (Y.strandSeq p).color = .red) (h : Y.fineBlock p = Y.fineBlock q) : p = q := by
  have hq := (color_eq_of_fineBlock_eq h).1 hp
  have hb := redBlock_eq_of_fineBlock_eq h
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact absurd hb (redBlock_lt_of_color_eq_red hpq hq).ne
  · rfl
  · exact absurd hb (redBlock_lt_of_color_eq_red hpq hp).ne'

/-- The fine block of a position is determined by its block and the color of its strand. -/
lemma fineBlock_eq_of_redBlock_eq {p q : Fin P.numStrands} (hb : Y.redBlock p = Y.redBlock q)
    (hc : (Y.strandSeq p).color = (Y.strandSeq q).color) : Y.fineBlock p = Y.fineBlock q := by
  simp only [fineBlock, hb, hc]

/-- Two neighbouring positions are in the same fine block if and only if both strands are
black. -/
lemma fineBlock_adjLeft_eq_adjRight_iff (Y : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    Y.fineBlock (adjLeft k) = Y.fineBlock (adjRight k) ↔
      (Y.strandSeq (adjLeft k)).color = .black ∧ (Y.strandSeq (adjRight k)).color = .black := by
  simp only [fineBlock, redBlock_adjRight]
  rcases Y.strandSeq (adjLeft k) with i | m <;> rcases Y.strandSeq (adjRight k) with j | n <;>
    simp
  omega

/-- A permutation that preserves the blocks and the colors of the strands of `Y`, and that is
increasing on each fine block, is the identity. -/
lemma eq_one_of_redBlock_of_color {δ : Equiv.Perm (Fin P.numStrands)}
    (hb : ∀ p, Y.redBlock (δ p) = Y.redBlock p)
    (hc : ∀ p, (Y.strandSeq (δ p)).color = (Y.strandSeq p).color)
    (hδ : ∀ p q, p < q → Y.fineBlock p = Y.fineBlock q → δ p < δ q) : δ = 1 :=
  eq_one_of_blocks (fun p => fineBlock_eq_of_redBlock_eq (hb p) (hc p)) hδ

/-! ## The colors along a word inside the fine blocks -/

variable {U : KLRWObject P}

/-- A crossing inside a fine block does not change the color of the strand at a position. -/
lemma color_afterCross_of_fineBlock_eq
    (hU : ∀ p, (U.strandSeq p).color = (Y.strandSeq p).color) {k : Fin (P.numStrands - 1)}
    (hk : Y.fineBlock (adjLeft k) = Y.fineBlock (adjRight k)) (p : Fin P.numStrands) :
    ((U.afterCross k).strandSeq p).color = (Y.strandSeq p).color := by
  obtain ⟨hl, hr⟩ := (Y.fineBlock_adjLeft_eq_adjRight_iff k).1 hk
  rw [color_afterCross_of_color_eq (by rw [hU, hU, hl, hr]) p, hU]

/-- **A word inside the fine blocks does not change the colors**: if its start has the colors of
`Y`, then so has its end. -/
lemma color_strandGenSeqEnd_of_isBlockWord
    (hU : ∀ p, (U.strandSeq p).color = (Y.strandSeq p).color) {ops : List (StrandGenOp P)}
    (h : IsBlockWord Y.fineBlock ops) (p : Fin P.numStrands) :
    ((strandGenSeqEnd U ops).strandSeq p).color = (Y.strandSeq p).color := by
  induction ops generalizing p with
  | nil => exact hU p
  | cons op ops ih =>
    cases op with
    | dot q => exact ih (by simpa using h) p
    | idem => exact ih (by simpa using h) p
    | cross k =>
      rw [IsBlockWord, crossingsIn_cons_cross] at h
      exact color_afterCross_of_fineBlock_eq (ih h.2) h.1 p

end KLRWObject

/-! ## Diagrams inside the blocks and inside the fine blocks -/

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {Y U W : KLRWObject P}

omit [DecidableEq V] in
/-- A word that only crosses at positions in `K` only crosses at positions in every larger set. -/
lemma CrossingsIn.mono {K K' : Set (Fin (P.numStrands - 1))} (hK : K ⊆ K')
    {ops : List (StrandGenOp P)} (h : CrossingsIn K ops) : CrossingsIn K' ops :=
  fun k hk => hK (h k hk)

/-- If there is a nonzero diagram inside the blocks from `U` to `W`, there is a word inside the
blocks from `U` to `W`. -/
lemma exists_isBlockWord_of_mem_blockHom {α : Type*} {blk : Fin P.numStrands → α}
    {u : KLRWAlg θ P} (hu : u ∈ blockHom θ blk U W) (h0 : u ≠ 0) :
    ∃ ops : List (StrandGenOp P), IsBlockWord blk ops ∧ strandGenSeqEnd U ops = W := by
  by_contra! he
  refine h0 ((Submodule.mem_bot S).1 (Submodule.span_le.2 ?_ hu))
  rintro _ ⟨ops, h, hW, -⟩
  exact absurd hW (he ops h)

/-- If there is a nonzero diagram inside the fine blocks of `Y` from `U` to `W`, then `U` has the
colors of `Y` if and only if `W` has. -/
lemma color_eq_iff_of_mem_blockHom_fineBlock {u : KLRWAlg θ P}
    (hu : u ∈ blockHom θ Y.fineBlock U W) (h0 : u ≠ 0) :
    (∀ p, (U.strandSeq p).color = (Y.strandSeq p).color) ↔
      ∀ p, (W.strandSeq p).color = (Y.strandSeq p).color := by
  obtain ⟨ops, h, rfl⟩ := exists_isBlockWord_of_mem_blockHom hu h0
  refine ⟨fun hU => KLRWObject.color_strandGenSeqEnd_of_isBlockWord hU h, fun hW => ?_⟩
  rw [← strandGenSeqEnd_reverse U ops]
  exact KLRWObject.color_strandGenSeqEnd_of_isBlockWord hW ((crossingsIn_reverse ops).2 h)

/-- A shuffle of the fine blocks that stays inside the blocks is trivial if its source and its
target have the colors of `Y`. -/
lemma eq_one_of_mem_shuffleSet_fineBlock
    (hW : ∀ p, (W.strandSeq p).color = (Y.strandSeq p).color)
    {σ : Equiv.Perm (Fin P.numStrands)} (hσ : σ ∈ shuffleSet Y.fineBlock W)
    (hb : ∀ p, Y.redBlock (σ p) = Y.redBlock p)
    (hc : ∀ p, ((shuffleSource W σ).strandSeq p).color = (Y.strandSeq p).color) : σ = 1 := by
  refine inv_eq_one.1 (KLRWObject.eq_one_of_redBlock_of_color (blk_inv_apply hb) (fun p => ?_) hσ.1)
  rw [← hW, ← hc, strandSeq_shuffleSource hσ, Function.comp_apply]

/-- Let `k` be the crossing of a red strand of `U` with the black strand to its right. A shuffle of
the fine blocks into `U.afterCross k` that stays inside the blocks, and whose source has the colors
of `Y`, crosses the two strands back. -/
lemma eq_adjSwap_of_mem_shuffleSet_fineBlock
    (hU : ∀ p, (U.strandSeq p).color = (Y.strandSeq p).color) {k : Fin (P.numStrands - 1)}
    (hl : (U.strandSeq (adjLeft k)).color = .red)
    (hr : (U.strandSeq (adjRight k)).color = .black)
    {σ : Equiv.Perm (Fin P.numStrands)} (hσ : σ ∈ shuffleSet Y.fineBlock (U.afterCross k))
    (hb : ∀ p, Y.redBlock (σ p) = Y.redBlock p)
    (hc : ∀ p, ((shuffleSource (U.afterCross k) σ).strandSeq p).color = (Y.strandSeq p).color) :
    σ = adjSwap k := by
  rw [hU] at hl hr
  have hc' (p) : (Y.strandSeq (adjSwap k (σ⁻¹ p))).color = (Y.strandSeq p).color := by
    rw [← hU, ← hc, strandSeq_shuffleSource hσ,
      U.afterCross_strandSeq fun h => by simpa [hU, hr] using h.2]
    rfl
  suffices h : adjSwap k * σ⁻¹ = 1 from (mul_inv_eq_one.1 h).symm
  refine KLRWObject.eq_one_of_redBlock_of_color (Y := Y) (fun p => ?_) hc'
    fun p q hpq h => adjSwap_lt_adjSwap k (hσ.1 p q hpq h) fun ⟨hp, hq⟩ => ?_
  · rw [Equiv.Perm.mul_apply, KLRWObject.redBlock_adjSwap hr, blk_inv_apply hb]
  · have h' := KLRWObject.color_eq_of_fineBlock_eq h
    rw [← hc' p, ← hc' q, hp, hq, adjSwap_adjLeft, adjSwap_adjRight, hl, hr] at h'
    simp at h'

/-- **Between states with the colors of `Y`, a diagram inside the blocks is inside the fine
blocks**: it crosses no red strand. -/
theorem blockHom_redBlock_le_blockHom_fineBlock
    (hU : ∀ p, (U.strandSeq p).color = (Y.strandSeq p).color)
    (hW : ∀ p, (W.strandSeq p).color = (Y.strandSeq p).color) :
    blockHom θ Y.redBlock U W ≤ blockHom θ Y.fineBlock U W := by
  refine (blockHom_le_span_shuffleMorph_mul θ Y.redBlock_monotone Y.fineBlock_monotone
    (fun _ _ => KLRWObject.redBlock_eq_of_fineBlock_eq) W U).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨σ, hσ, hb, u, hu, rfl⟩
  by_cases h0 : u = 0
  · simp [h0]
  obtain rfl := eq_one_of_mem_shuffleSet_fineBlock hW hσ hb
    ((color_eq_iff_of_mem_blockHom_fineBlock hu h0).1 hU)
  rw [shuffleSource, normalWord_one, List.map_nil, strandGenSeqEnd_nil] at hu
  rwa [shuffleMorph_one, idemMorph_mul_of_mem _ (blockHom_le_klrwHom θ _ U W hu)]

/-- **A diagram inside the blocks that brings a red strand back begins with the crossing back.**
Let `U` and `W` have the colors of `Y`, and let `k` be the crossing of a red strand of `U` with the
black strand to its right. A diagram inside the blocks from `U.afterCross k` to `W` is the crossing
`k` from `U.afterCross k` back to `U`, followed by a diagram inside the fine blocks. -/
theorem exists_eq_mul_wordMorph_cross_of_mem_blockHom_redBlock
    (hU : ∀ p, (U.strandSeq p).color = (Y.strandSeq p).color)
    (hW : ∀ p, (W.strandSeq p).color = (Y.strandSeq p).color) {k : Fin (P.numStrands - 1)}
    (hl : (U.strandSeq (adjLeft k)).color = .red)
    (hr : (U.strandSeq (adjRight k)).color = .black) {x : KLRWAlg θ P}
    (hx : x ∈ blockHom θ Y.redBlock (U.afterCross k) W) :
    ∃ z ∈ blockHom θ Y.fineBlock U W, x = z * wordMorph θ (U.afterCross k) [.cross k] := by
  suffices h : blockHom θ Y.redBlock (U.afterCross k) W ≤ (blockHom θ Y.fineBlock U W).map
      (LinearMap.mulRight S (wordMorph θ (U.afterCross k) [.cross k])) by
    obtain ⟨z, hz, rfl⟩ := h hx
    exact ⟨z, hz, rfl⟩
  refine (blockHom_le_span_mul_flip_shuffleMorph θ Y.redBlock_monotone Y.fineBlock_monotone
    (fun _ _ => KLRWObject.redBlock_eq_of_fineBlock_eq) W _).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨σ, hσ, hb, u, hu, rfl⟩
  by_cases h0 : u = 0
  · exact ⟨0, zero_mem _, by simp [h0]⟩
  obtain rfl := eq_adjSwap_of_mem_shuffleSet_fineBlock hU hl hr hσ hb
    ((color_eq_iff_of_mem_blockHom_fineBlock hu h0).2 hW)
  rw [shuffleSource, normalWord_adjSwap, List.map_singleton, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, KLRWObject.afterCross_afterCross] at hu
  exact ⟨u, hu, by rw [unop_flip_shuffleMorph_adjSwap, LinearMap.mulRight_apply]⟩

/-! ## Far words and exits -/

section FarClass

open KLRWObject

/-- In a state of the far class of `Y`, a crossing of two black strands is inside a fine block. -/
lemma KLRWObject.IsFarReachable.fineBlock_eq (h : W.IsFarReachable Y)
    {k : Fin (P.numStrands - 1)} (hl : (W.strandSeq (adjLeft k)).color = .black)
    (hr : (W.strandSeq (adjRight k)).color = .black) :
    Y.fineBlock (adjLeft k) = Y.fineBlock (adjRight k) :=
  (Y.fineBlock_adjLeft_eq_adjRight_iff k).2 ⟨(h.color_eq _).symm.trans hl,
    (h.color_eq _).symm.trans hr⟩

/-- A word of far crossings is inside the fine blocks. -/
lemma KLRWObject.IsFarWord.isBlockWord_fineBlock {w : List (Fin (P.numStrands - 1))}
    (hw : Y.IsFarWord w) : IsBlockWord Y.fineBlock (w.map .cross) := by
  induction w with
  | nil => exact crossingsIn_nil
  | cons k w ih =>
    exact (crossingsIn_cons_cross _ _).2 ⟨IsFarReachable.fineBlock_eq ⟨w, hw.1, rfl⟩
      hw.2.color_adjLeft hw.2.color_adjRight, ih hw.1⟩

/-- A word inside the fine blocks is inside the blocks. -/
lemma IsBlockWord.redBlock_of_fineBlock {ops : List (StrandGenOp P)}
    (h : IsBlockWord Y.fineBlock ops) : IsBlockWord Y.redBlock ops :=
  h.mono fun _ => redBlock_eq_of_fineBlock_eq

variable (θ) in
/-- A far morphism from `Y` is a diagram inside the blocks. -/
lemma KLRWObject.IsFarReachable.farMorph_mem_blockHom (h : W.IsFarReachable Y) :
    farMorph θ W Y ∈ blockHom θ Y.redBlock Y W := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [farMorph_eq_wordMorph θ hw rfl]
  exact wordMorph_mem_blockHom hw.isBlockWord_fineBlock.redBlock_of_fineBlock rfl

variable (θ) in
/-- The morphism of an exit whose right strand is black is a diagram inside the blocks. -/
lemma KLRWObject.Exit.comorph_mem_blockHom (e : Y.Exit)
    (he : (e.state.strandSeq (adjRight e.crossing)).color = .black) :
    e.comorph θ ∈ blockHom θ Y.redBlock Y e.target := by
  refine mul_mem_blockHom (e.isFarReachable.symm.farMorph_mem_blockHom θ)
    (wordMorph_mem_blockHom ((crossingsIn_cons_cross _ _).2 ⟨?_, crossingsIn_nil⟩) rfl)
  exact (Y.redBlock_adjLeft_eq_adjRight_iff _).2
    ((e.isFarReachable.symm.color_eq _).symm.trans he)

end FarClass

end KLRW
