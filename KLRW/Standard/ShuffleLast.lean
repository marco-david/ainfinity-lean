/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Basic
public import KLRW.Standard.CycleSlide

/-! # Shuffles and the last strand

The normal word of a permutation `π` of the positions is the cycle word of the last strand,
followed by the normal word of a permutation that fixes the last position
(`KLRW.normalWord_eq_cycleWord_append`). This file translates this to the diagrams of shuffles:
the diagram of `cyclePerm a ℓ * σ`, where `σ` fixes the last position `ℓ`, first moves the strand
at the position `a` to the right end, and then applies the diagram of `σ`.

## Main statements

* `KLRW.shuffleSource_cyclePerm_mul`, `KLRW.shuffleMorph_cyclePerm_mul`: the source and the diagram
  of `cyclePerm a ℓ * σ`.
* `KLRW.cyclePerm_mul_mem_shuffleSet`: `cyclePerm a ℓ * σ` is a shuffle if `σ` is one, for
  compatible blocks.
* `KLRW.cyclePerm_mul_mem_shuffleSet_redBlock`: the case of the blocks of the states, where the last
  strand moves to the end of the block before.
-/

@[expose] public section

namespace KLRW

/-! ## The diagrams of the shuffles -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]
variable {X : KLRWObject P} {ℓ : Fin P.numStrands} {σ : Equiv.Perm (Fin P.numStrands)} {a : ℕ}

/-- The source of `cyclePerm a ℓ * σ` is the source of `σ` with the last strand moved left to the
position `a`. -/
theorem shuffleSource_cyclePerm_mul (X : KLRWObject P) (hℓ : ℓ.val + 1 = P.numStrands)
    (hσ : σ ℓ = ℓ) (ha : a ≤ ℓ.val) :
    shuffleSource X (cyclePerm a ℓ.val * σ) = (shuffleSource X σ).pullLeft a ℓ.val := by
  rw [shuffleSource, normalWord_cyclePerm_mul hℓ hσ ha, List.map_append, strandGenSeqEnd_append]
  rfl

/-- **The diagram of `cyclePerm a ℓ * σ`**, where `σ` fixes the last position `ℓ`: the strand at
the position `a` moves right to the last position, and then the diagram of `σ` follows. -/
theorem shuffleMorph_cyclePerm_mul (θ : KLRWParams S Γ) (X : KLRWObject P)
    (hℓ : ℓ.val + 1 = P.numStrands) (hσ : σ ℓ = ℓ) (ha : a ≤ ℓ.val) :
    shuffleMorph θ X (cyclePerm a ℓ.val * σ) =
      shuffleMorph θ X σ * pushRightMorph θ (shuffleSource X σ) a ℓ.val := by
  rw [shuffleMorph, shuffleSource_cyclePerm_mul X hℓ hσ ha, normalWord_cyclePerm_mul hℓ hσ ha]
  exact conormalMorph_append rfl _ _

/-! ## The blocks of the shuffles -/

/-- **Shuffles that move the last strand.** Let `σ` be a shuffle into `X` for the blocks `blk` that
fixes the last position `ℓ`, and let the last strand of `X` be black. Then `cyclePerm a ℓ * σ` is a
shuffle for the blocks `blk'` if the last strand, moved to the position `a`, is the last one of its
block, and the other strands stay in their blocks. -/
theorem cyclePerm_mul_mem_shuffleSet {α : Type*} [PartialOrder α] {blk blk' : Fin P.numStrands → α}
    (hℓ : ℓ.val + 1 = P.numStrands) (hσ : σ ℓ = ℓ) (ha : a ≤ ℓ.val)
    (hX : (X.strandSeq ℓ).color = .black) (hmem : σ ∈ shuffleSet blk X)
    (hblk : ∀ p, p.val ≠ a → blk' p = blk ((cyclePerm a ℓ.val)⁻¹ p))
    (hlast : ∀ p q, p.val = a → p < q → blk' p ≠ blk' q) :
    cyclePerm a ℓ.val * σ ∈ shuffleSet blk' X := by
  refine ⟨fun p q hpq hb => ?_, ?_⟩
  · have hp : p.val ≠ a := fun hp => hlast p q hp hpq hb
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hq : q.val = a
    · have hc := cyclePerm_inv_apply_of_eq ha ℓ.isLt hq
      rw [hc, Equiv.Perm.inv_eq_iff_eq.2 hσ.symm]
      exact inv_apply_lt_last hℓ hσ fun h =>
        hpq.ne ((cyclePerm a ℓ.val)⁻¹.injective (h.trans hc.symm))
    · exact hmem.1 _ _ ((cyclePerm_inv_lt_iff hℓ hp hq).2 hpq)
        (by rw [← hblk p hp, ← hblk q hq, hb])
  · rw [normalWord_cyclePerm_mul hℓ hσ ha, X.isCrossable_append]
    refine ⟨hmem.2, KLRWObject.isCrossable_cycleWord ?_ a⟩
    exact (congrArg _ (strandSeq_shuffleSource_of_apply_eq hmem.2 hσ)).trans hX

namespace KLRWObject

variable {U : KLRWObject P}

/-- If the last strand of `U` is black and moves left to the position `a`, the other strands stay in
their blocks. -/
lemma redBlock_pullLeft_of_ne (hℓ : ℓ.val + 1 = P.numStrands)
    (hU : (U.strandSeq ℓ).color = .black) (ha : a ≤ ℓ.val) {p : Fin P.numStrands}
    (hp : p.val ≠ a) :
    (U.pullLeft a ℓ.val).redBlock p = U.redBlock ((cyclePerm a ℓ.val)⁻¹ p) := by
  refine Finset.card_equiv (cyclePerm a ℓ.val)⁻¹ fun q => ?_
  simp only [Finset.mem_filter, Finset.mem_Iic, strandSeq_pullLeft hU, Function.comp_apply]
  refine and_congr_left fun hq => ?_
  have hqa : q.val ≠ a := fun h => by
    simp [cyclePerm_inv_apply_of_eq ha ℓ.isLt h, hU] at hq
  rw [← not_lt, ← not_lt, cyclePerm_inv_lt_iff hℓ hp hqa]

/-- If the strand of `U` at the position `a` is red, a black strand that moves left to the position
`a` is the last strand of its block. -/
lemma redBlock_pullLeft_lt (hU : (U.strandSeq ℓ).color = .black) (ha : a < ℓ.val)
    {p q : Fin P.numStrands} (hp : p.val = a) (hred : (U.strandSeq p).color = .red)
    (hpq : p < q) : (U.pullLeft a ℓ.val).redBlock p < (U.pullLeft a ℓ.val).redBlock q := by
  have hr : ((U.pullLeft a ℓ.val).strandSeq ⟨p.val + 1, by omega⟩).color = .red := by
    rwa [strandSeq_pullLeft_of_mem hU hp.ge (hp ▸ ha) rfl]
  exact (redBlock_lt_of_color_eq_red (Fin.lt_def.2 (Nat.lt_succ_self _)) hr).trans_le
    (redBlock_monotone _ (Fin.le_def.2 hpq))

end KLRWObject

/-- **Shuffles that move the last strand to the block before.** Let `σ` be a shuffle into `X` for
the blocks of its source `U = shuffleSource X σ` that fixes the last position `ℓ`. Let the last
strand of `X` be black and the strand of `U` at the position `p < ℓ` be red. Then
`cyclePerm p ℓ * σ` is a shuffle for the blocks of its source `U.pullLeft p ℓ`. -/
theorem cyclePerm_mul_mem_shuffleSet_redBlock (hℓ : ℓ.val + 1 = P.numStrands) (hσ : σ ℓ = ℓ)
    (hX : (X.strandSeq ℓ).color = .black) (hmem : σ ∈ shuffleSet (shuffleSource X σ).redBlock X)
    {p : Fin P.numStrands} (hp : p < ℓ) (hred : ((shuffleSource X σ).strandSeq p).color = .red) :
    cyclePerm p.val ℓ.val * σ ∈
      shuffleSet ((shuffleSource X σ).pullLeft p.val ℓ.val).redBlock X := by
  have hU : ((shuffleSource X σ).strandSeq ℓ).color = .black := by
    rwa [strandSeq_shuffleSource_of_apply_eq hmem.2 hσ]
  refine cyclePerm_mul_mem_shuffleSet hℓ hσ hp.le hX hmem
    (fun q hq => KLRWObject.redBlock_pullLeft_of_ne hℓ hU hp.le hq) fun q r hq hqr => ?_
  obtain rfl := Fin.ext hq
  exact (KLRWObject.redBlock_pullLeft_lt hU hp rfl hred hqr).ne

end KLRW
