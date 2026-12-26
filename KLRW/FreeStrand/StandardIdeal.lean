/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.BoundDot
public import KLRW.Standard.FineBlock
public import KLRW.Standard.Spanning

/-! # The cyclotomic ideal of the red blocks is the ideal of the standard module

The red blocks of a state `Y` consist of a red strand and the black strands to its right, up to the
next red strand. If the blocks of `Y` are minuscule words and the parameters are units, the
cyclotomic ideal of `Y` for its red blocks is the left ideal that defines the standard module of
`Y`. So the modules `A e_Y / cyclotomicIdeal θ blk Y` interpolate between the projective module
`A e_Y`, where every position is a block, and the standard module, where the blocks are the red
blocks.

## Main statements

In all three statements the parameters are units.

* `KLRW.cyclotomicIdeal_redBlock_le_standardIdeal`: for a standard state the cyclotomic ideal of the
  red blocks lies in the ideal of the standard module.
* `KLRW.standardIdeal_le_cyclotomicIdeal_redBlock`: the other inclusion, if the blocks are minuscule
  words.
* `KLRW.cyclotomicIdeal_redBlock_eq_standardIdeal`: the equality.

## Proof sketch

A diagram inside the red blocks of `Y` is a multiple of a far morphism modulo the ideal of the
standard module. A violated state is not in the far class of `Y`, because it has a red strand at the
position of a black strand of `Y`, so its far morphism is zero. For the other inclusion let an exit
of `Y` cross the strands `d` and `j`, where `j` is black. If `d` is red, the exit leads to a
violated state. If `d` is black, its label is adjacent to `j`, and after the crossing the strand `j`
has pairing `0` with the strands of its block to its left. So the idempotent of the target lies in
its cyclotomic ideal by `KLRW.idemMorph_mem_and_dot_mem_of_blockPairingBefore`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {Y M W : KLRWObject P}

/-! ## The cyclotomic ideal lies in the ideal of the standard module -/

/-- The states of the far class of `Y` are not violated for the red blocks of `Y`. -/
lemma KLRWObject.IsFarReachable.not_isBlockViolated_redBlock (h : W.IsFarReachable Y) :
    ¬ W.IsBlockViolated Y.redBlock := by
  rintro ⟨k, hk, hred⟩
  rw [h.color_eq, (Y.redBlock_adjLeft_eq_adjRight_iff k).1 hk] at hred
  cases hred

/-- **The cyclotomic ideal of the red blocks of a standard state lies in the ideal of its standard
module**: every diagram inside the red blocks of `Y` from `Y` to a violated state is zero in the
standard module. -/
theorem cyclotomicIdeal_redBlock_le_standardIdeal (hY : Y.IsStandard)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    cyclotomicIdeal θ Y.redBlock Y ≤ standardIdeal θ Y := by
  refine cyclotomicIdeal_le_iff.2 fun Z hZ x hx => ?_
  have h := blockHom_le_span_farMorph_sup_standardIdeal hY ht hu Z hx
  rwa [farMorph_of_not_isFarReachable θ fun h => h.not_isBlockViolated_redBlock hZ,
    Submodule.span_zero_singleton, bot_sup_eq] at h

/-! ## The ideal of the standard module lies in the cyclotomic ideal -/

/-- If the first strand is red, every position `p` has a last red strand at or before `p`: a red
strand at a position `a ≤ p` such that the strands after `a`, up to `p`, are black. -/
lemma KLRWObject.exists_color_eq_red_and_forall_black
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (M.strandSeq p).color = .red)
    (p : Fin P.numStrands) : ∃ a ≤ p, (M.strandSeq a).color = .red ∧
      ∀ q, a < q → q ≤ p → (M.strandSeq q).color = .black := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    ((Finset.Iic p).filter fun q => (M.strandSeq q).color = .red) id
    ⟨⟨0, p.pos⟩, by simp [h0 ⟨0, p.pos⟩ rfl, Fin.le_def]⟩
  obtain ⟨hap, hred⟩ := Finset.mem_filter.1 ha
  refine ⟨a, Finset.mem_Iic.1 hap, hred, fun q haq hqp => ?_⟩
  refine (StrandColor.eq_black_or_eq_red _).resolve_right fun hr => haq.not_ge ?_
  exact hmax q (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hqp, hr⟩)

variable [DecidableRel Γ.Adj]

/-- Let the first strand of `M` be red, and let the black strands to the left of `p` have pairing
`1` with the weight of their blocks to their left. If the strand at `p` is black with pairing at
most `0`, the idempotent of `M` lies in the cyclotomic ideal of the red blocks. -/
theorem idemMorph_mem_cyclotomicIdeal_redBlock_of_blockPairingBefore
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (h0 : ∀ p : Fin P.numStrands, p.val = 0 → (M.strandSeq p).color = .red)
    {p : Fin P.numStrands} {j : V} (hp : M.strandSeq p = .black j)
    (hmin : ∀ q i, q < p → M.strandSeq q = .black i → M.blockPairingBefore q i = 1)
    (hle : M.blockPairingBefore p j ≤ 0) :
    idemMorph θ M ∈ cyclotomicIdeal θ M.redBlock M := by
  obtain ⟨a, hap, ha, hblack⟩ := M.exists_color_eq_red_and_forall_black h0 p
  have hJ := isBlockIdealFamily_cyclotomicIdeal θ M.redBlock
  have hne : a ≠ p := fun h => by simp [h, hp] at ha
  exact (idemMorph_mem_and_dot_mem_of_blockPairingBefore hr ht hu hJ.mul_cross_mem hJ.idemMorph_mem
    ha (hap.lt_of_ne hne) (fun q haq hq => hblack q haq hq.le)
    (fun q haq hqp => (KLRWObject.redBlock_eq_of_forall_black haq fun r har hrq =>
      hblack r har (hrq.trans hqp)).symm)
    (fun q i _ hq => hmin q i hq) hp).1 hle

namespace KLRWObject.IsBlockMinuscule

variable {k : Fin (P.numStrands - 1)} {i j : V}

/-- Let the blocks of `W` be minuscule words. After a crossing of two black strands with adjacent
labels, the idempotent of the new state lies in its cyclotomic ideal for the red blocks of `W`:
the strand that moves to the left has pairing `0`. -/
theorem idemMorph_afterCross_mem_cyclotomicIdeal (hW : W.IsBlockMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hk : W.AtCross k (.black i) (.black j)) (hij : Γ.Adj i j) :
    idemMorph θ (W.afterCross k) ∈ cyclotomicIdeal θ W.redBlock (W.afterCross k) := by
  have hl : (W.strandSeq (adjLeft k)).color = .black := by rw [hk.1]; rfl
  have hc : (W.strandSeq (adjRight k)).color = .black := by rw [hk.2]; rfl
  have hred : ¬ W.BothRed k := by simp [BothRed, hl]
  have hcol := hl.trans hc.symm
  rw [← redBlock_afterCross_of_color_eq hcol]
  refine idemMorph_mem_cyclotomicIdeal_redBlock_of_blockPairingBefore hr ht hu
    (fun p hp => (color_afterCross_of_color_eq hcol p).trans (hW.1 p hp)) (p := adjLeft k) (j := j)
    ?_ (fun q a hq ha => ?_) ?_
  · rw [W.afterCross_strandSeq hred, Function.comp_apply, adjSwap_adjLeft, hk.2]
  · have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
    have hqr : q ≠ adjRight k := (hq.trans hlt).ne
    rw [W.afterCross_strandSeq hred, Function.comp_apply, adjSwap_apply_of_ne k hq.ne hqr] at ha
    rw [blockPairingBefore_afterCross_of_ne hl hc hqr, hW.2 q a ha]
  · have h := hW.2 _ j hk.2
    rw [KLRWObject.blockPairingBefore_adjRight hc, hk.1, StrandData.pairing_black_of_adj hij] at h
    rw [blockPairingBefore_afterCross_of_ne hl hc (adjLeft_ne_adjRight k)]
    omega

/-- Let the blocks of `W` be minuscule words. If a crossing whose right strand is black is not far,
the idempotent of the state after the crossing lies in its cyclotomic ideal for the red blocks of
`W`. -/
theorem idemMorph_afterCross_mem_cyclotomicIdeal_of_not_isFarCross (hW : W.IsBlockMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hfar : ¬ W.IsFarCross k) (hc : (W.strandSeq (adjRight k)).color = .black) :
    idemMorph θ (W.afterCross k) ∈ cyclotomicIdeal θ W.redBlock (W.afterCross k) := by
  rcases hj : W.strandSeq (adjRight k) with j | m
  · rcases hi : W.strandSeq (adjLeft k) with i | m
    · have hij : i ≠ j := fun h =>
        not_sameBlack_of_blockPairingBefore_eq_one hW.2 k j ⟨h ▸ hi, hj⟩
      exact hW.idemMorph_afterCross_mem_cyclotomicIdeal hr ht hu ⟨hi, hj⟩
        (not_not.1 fun hadj => hfar ⟨i, j, ⟨hi, hj⟩, hij, hadj⟩)
    · refine idemMorph_mem_cyclotomicIdeal
        ⟨k, (W.redBlock_adjLeft_eq_adjRight_iff k).2 hc, ?_⟩
      rw [W.afterCross_strandSeq (by simp [BothRed, hc]), Function.comp_apply, adjSwap_adjRight, hi]
      rfl
  · simp [hj] at hc

end KLRWObject.IsBlockMinuscule

/-- **The ideal of the standard module lies in the cyclotomic ideal of the red blocks**, if the
blocks of `Y` are minuscule words and the parameters are units: the morphism of every exit of `Y`
whose right strand is black factors through a state whose idempotent lies in its cyclotomic
ideal. -/
theorem standardIdeal_le_cyclotomicIdeal_redBlock (hY : Y.IsBlockMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    standardIdeal θ Y ≤ cyclotomicIdeal θ Y.redBlock Y := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, he, rfl⟩
  have hfar := e.isFarReachable.symm
  rw [SetLike.mem_coe, ← idemMorph_mul_of_mem _ (e.comorph_mem_klrwHom θ)]
  refine mul_mem_cyclotomicIdeal ?_ (e.comorph_mem_blockHom θ he)
  rw [← hfar.redBlock_eq]
  exact (hfar.isBlockMinuscule
    hY).idemMorph_afterCross_mem_cyclotomicIdeal_of_not_isFarCross hr ht hu e.not_isFarCross he

/-- **The cyclotomic ideal of the red blocks is the ideal of the standard module.** Let the blocks
of `Y` be minuscule words, and let the parameters be units. Then the left ideal generated by the
diagrams inside the red blocks from `Y` to the violated states is the left ideal that defines the
standard module of `Y`. -/
theorem cyclotomicIdeal_redBlock_eq_standardIdeal (hY : Y.IsBlockMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    cyclotomicIdeal θ Y.redBlock Y = standardIdeal θ Y :=
  (cyclotomicIdeal_redBlock_le_standardIdeal hY.isStandard ht hu).antisymm
    (standardIdeal_le_cyclotomicIdeal_redBlock hY hr ht hu)

end KLRW
