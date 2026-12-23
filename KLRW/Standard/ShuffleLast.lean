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
* `KLRW.KLRWObject.redBlock_pullLeft_cyclePerm`, `KLRW.KLRWObject.redBlock_pullLeft_self_add_one`:
  the blocks of the strands after a strand has moved to the left.
* `KLRW.KLRWObject.pullLeft_shuffleSource_cyclePerm_inv_mul`: conversely, the source of `π` in terms
  of the source of `(cyclePerm (π ℓ) ℓ)⁻¹ * π`.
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

namespace KLRWObject

variable {Z : KLRWObject P} {ℓ : Fin P.numStrands} {π : Equiv.Perm (Fin P.numStrands)}

/-- The source of `π` is the source of `(cyclePerm (π ℓ) ℓ)⁻¹ * π` with the last strand moved left
to the position `π ℓ`. -/
theorem pullLeft_shuffleSource_cyclePerm_inv_mul (hℓ : ℓ.val + 1 = P.numStrands)
    (Z : KLRWObject P) (π : Equiv.Perm (Fin P.numStrands)) :
    (shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).pullLeft (π ℓ) ℓ = shuffleSource Z π := by
  rw [← shuffleSource_cyclePerm_mul Z hℓ (cyclePerm_inv_mul_apply_last hℓ π) (by omega),
    mul_inv_cancel_left]

/-- The normal word of `(cyclePerm (π ℓ) ℓ)⁻¹ * π` crosses no two red strands if that of `π` does
not. -/
lemma isCrossable_normalWord_cyclePerm_inv_mul (hℓ : ℓ.val + 1 = P.numStrands)
    (h : Z.IsCrossable (normalWord π)) :
    Z.IsCrossable (normalWord ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)) := by
  rw [normalWord_eq_cycleWord_append hℓ π] at h
  exact isCrossable_of_append h

/-- The last strand of the source of `(cyclePerm (π ℓ) ℓ)⁻¹ * π` is the last strand of `Z`. -/
theorem strandSeq_shuffleSource_cyclePerm_inv_mul_last (hℓ : ℓ.val + 1 = P.numStrands)
    (h : Z.IsCrossable (normalWord π)) :
    (shuffleSource Z ((cyclePerm (π ℓ).val ℓ.val)⁻¹ * π)).strandSeq ℓ = Z.strandSeq ℓ :=
  strandSeq_shuffleSource_of_apply_eq (isCrossable_normalWord_cyclePerm_inv_mul hℓ h)
    (cyclePerm_inv_mul_apply_last hℓ π)

end KLRWObject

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

variable {Y : KLRWObject P} {a q : Fin P.numStrands}

/-- The strands other than the moved strand stay in their blocks. -/
lemma redBlock_pullLeft_cyclePerm (hq : (Y.strandSeq q).color = .black) (haq : a ≤ q)
    {r : Fin P.numStrands} (hr : r ≠ q) :
    (Y.pullLeft a q).redBlock (cyclePerm a.val q.val r) = Y.redBlock r := by
  refine (Finset.card_equiv (cyclePerm a.val q.val) fun t => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_Iic, strandSeq_pullLeft_cyclePerm hq]
  refine and_congr_left fun ht => ?_
  have htq : t ≠ q := fun h => by simp [h, hq] at ht
  rw [← not_lt, ← not_lt, cyclePerm_lt_iff haq hr htq]

/-- If the strand at `a` is red, the strand that moves to the position `a` goes to the block before
the block of `a`. -/
lemma redBlock_pullLeft_self_add_one (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) :
    (Y.pullLeft a q).redBlock a + 1 = Y.redBlock a := by
  have hc : adjRight (⟨a.val, by omega⟩ : Fin (P.numStrands - 1)) = cyclePerm a.val q.val a :=
    Fin.ext (by rw [val_cyclePerm_apply_eq_ite haq.le]; simp [haq, haq.ne])
  have h := (Y.pullLeft a q).redBlock_adjRight ⟨a.val, by omega⟩
  rwa [hc, redBlock_pullLeft_cyclePerm hq haq.le haq.ne, strandSeq_pullLeft_cyclePerm hq, ha,
    ite_eq_left rfl, eq_comm] at h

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
