/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.MovePerm
public import KLRW.ZeroParams.PermMorph

/-! # Black strands that can return to their places

For a set `T` of black strands of a state `Y`, let `Y_T` be the state in which the strands of `T`
have moved to the left end of their blocks, in reversed order. This file says when the diagram that
returns one strand `b` to its place is not zero on top of a permutation diagram, at parameters zero.
The answer depends only on the permutation and on `b`: the strand `b` *can return* if it is to the
left of all strands of its block that were to its left in `Y`, except for orthogonal ones
(`KLRW.KLRWObject.CanReturn`).

## Main statements

* `KLRW.KLRWObject.isReducedPair_movePerm_iff`: after a permutation of the strands, the return of
  `b` crosses only orthogonal strands twice if and only if `b` can return.
* `KLRW.KLRWObject.exists_canReturn`: the counting argument. If `T` is not empty, after every
  permutation from `Y` to `Y_T` that preserves the labels, some black strand can return.
-/

@[expose] public section

namespace KLRW.KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {Y : KLRWObject P} {T : Finset (Fin P.numStrands)} {p q : Fin P.numStrands}

/-- If no red strand moves, the red strands stay in order. -/
lemma keepsRed_movePerm (hT : ∀ p ∈ T, (Y.strandSeq p).color = .black) :
    Y.KeepsRed (Y.movePerm T) := by
  rintro ⟨p, q⟩ hx ⟨-, hq⟩
  rw [mem_inversions] at hx
  exact absurd ((hT q ((movePerm_lt_movePerm_iff hx.1).1 hx.2).2).symm.trans hq) (by simp)

/-! ## Moving a strand back -/

variable (Y) in
/-- After the strands of `Y` have moved to the positions `r`, the strand `b` can return to the
right of the strands of its block so that only orthogonal strands cross twice: it is to the left of
all strands of its block that were to its left in `Y`, except for orthogonal ones. -/
def CanReturn (r : Equiv.Perm (Fin P.numStrands)) (b : Fin P.numStrands) : Prop :=
  ∀ v < b, Y.redBlock v = Y.redBlock b → r b < r v ∨ (Y.strandSeq b).IsOrthogonal P (Y.strandSeq v)

/-- `KLRW.KLRWObject.IsReducedPair` in terms of the names of the strands before the permutation
`σ'`. -/
lemma isReducedPair_mul_inv_iff {Z : KLRWObject P} {σ σ' ρ : Equiv.Perm (Fin P.numStrands)} :
    Z.IsReducedPair (σ * σ'⁻¹) (σ' * ρ) ↔ ∀ u v, σ' u < σ' v → σ v < σ u → ρ⁻¹ u < ρ⁻¹ v ∨
      (Z.strandSeq (ρ⁻¹ u)).IsOrthogonal P (Z.strandSeq (ρ⁻¹ v)) := by
  simp only [IsReducedPair, mem_inversions, Prod.forall, and_imp, mul_inv_rev,
    Equiv.Perm.mul_apply]
  rw [← σ'.forall_congr_right]
  refine forall_congr' fun u => ?_
  rw [← σ'.forall_congr_right]
  simp

/-- The strand `b` returns from its position in `Y_{T ∪ {b}}` to its position in `Y_T` after the
strands have been permuted by `ρ`. Only orthogonal strands cross twice if and only if `b` can
return. -/
lemma isReducedPair_movePerm_iff {Z : KLRWObject P} {ρ : Equiv.Perm (Fin P.numStrands)}
    (hρ : Y.strandSeq ∘ ρ = Z.strandSeq) {b : Fin P.numStrands} (hb : b ∉ T) :
    Z.IsReducedPair (Y.movePerm T * (Y.movePerm (insert b T))⁻¹) (Y.movePerm (insert b T) * ρ) ↔
      Y.CanReturn ρ⁻¹ b := by
  simp only [isReducedPair_mul_inv_iff, ← and_imp, movePerm_insert_lt_iff hb,
    strandSeq_inv_apply_of_comp_eq hρ, CanReturn]
  exact ⟨fun h v hv => h b v ⟨rfl, hv⟩, by rintro h _ v ⟨rfl, hv⟩; exact h v hv⟩

/-! ## The counting argument -/

/-- If `b` cannot return, some strand of its block that was to its left in `Y` is still there. -/
lemma exists_lt_of_not_canReturn {r : Equiv.Perm (Fin P.numStrands)} {b : Fin P.numStrands}
    (h : ¬ Y.CanReturn r b) : ∃ v < b, Y.redBlock v = Y.redBlock b ∧ r v < r b := by
  simp only [CanReturn, not_forall, not_or, not_lt] at h
  obtain ⟨v, hv, hblock, hle, -⟩ := h
  exact ⟨v, hv, hblock, lt_of_le_of_ne hle (r.injective.ne hv.ne)⟩

/-- If no black strand can return, every black strand is to the right of the red strand of its
block. -/
lemma exists_red_of_forall_not_canReturn {r : Equiv.Perm (Fin P.numStrands)}
    (h : ∀ b, (Y.strandSeq b).color = .black → ¬ Y.CanReturn r b) (b : Fin P.numStrands)
    (hb : (Y.strandSeq b).color = .black) :
    ∃ c < b, (Y.strandSeq c).color = .red ∧ Y.redBlock c = Y.redBlock b ∧ r c < r b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    obtain ⟨v, hv, hblock, hr⟩ := exists_lt_of_not_canReturn (h b hb)
    rcases (Y.strandSeq v).color.eq_black_or_eq_red with hc | hc
    · obtain ⟨c, hcv, hc, hcb, hcr⟩ := ih v hv hc
      exact ⟨c, hcv.trans hv, hc, hcb.trans hblock, hcr.trans hr⟩
    · exact ⟨v, hv, hc, hblock, hr⟩

/-- After the strands of `T` have moved, the strands to the left of an unmoved strand `c` include
those to its left in `Y` and every strand `p` of its block that has moved. -/
lemma movePerm_lt_of_mem_insert {c p q : Fin P.numStrands} (hc : c ∉ T) (hcp : c < p)
    (hblock : Y.redBlock c = Y.redBlock p) (hp : p ∈ T) (hq : q ∈ insert p (Finset.Iio c)) :
    Y.movePerm T q < Y.movePerm T c := by
  rcases Finset.mem_insert.1 hq with rfl | hq
  · exact (movePerm_lt_movePerm_iff hcp).2 ⟨hblock, hp⟩
  · exact movePerm_lt_movePerm_of_notMem hc (Finset.mem_Iio.1 hq)

/-- An unmoved strand `c` gets more strands to its left if a strand of its block moves from its
right to the left end of the block. -/
lemma lt_movePerm_of_mem {c p : Fin P.numStrands} (hc : c ∉ T) (hcp : c < p)
    (hblock : Y.redBlock c = Y.redBlock p) (hp : p ∈ T) : c < Y.movePerm T c := by
  have h : (insert p (Finset.Iio c)).card ≤ (Finset.Iio (Y.movePerm T c)).card := by
    refine Finset.card_le_card_of_injOn _ (fun q hq => ?_) (Y.movePerm T).injective.injOn
    exact Finset.mem_Iio.2 (movePerm_lt_of_mem_insert hc hcp hblock hp hq)
  rw [Finset.card_insert_of_notMem (by simp [hcp.le]), Fin.card_Iio, Fin.card_Iio] at h
  exact Fin.lt_def.2 h

/-- Suppose that every black strand is to the right of the red strand of its block after the
permutation `r`, and that `r` keeps the red strands to the left of the red strand `c` there. Then
only strands to the left of `c` in `Y` are to its left after `r`. -/
lemma lt_of_forall_exists_red {r : Equiv.Perm (Fin P.numStrands)} {c : Fin P.numStrands}
    (hc : (Y.strandSeq c).color = .red)
    (hblack : ∀ b, (Y.strandSeq b).color = .black →
      ∃ d < b, (Y.strandSeq d).color = .red ∧ Y.redBlock d = Y.redBlock b ∧ r d < r b)
    (hred : ∀ d, (Y.strandSeq d).color = .red → r d < r c → d < c) (hp : r p < r c) : p < c := by
  rcases (Y.strandSeq p).color.eq_black_or_eq_red with hb | hb
  · obtain ⟨d, -, hd, hdp, hdr⟩ := hblack p hb
    have hlt := redBlock_lt_of_color_eq_red (hred d hd (hdr.trans hp)) hc
    exact lt_of_not_ge fun h => (hdp ▸ hlt).not_ge (Y.redBlock_monotone h)
  · exact hred p hb hp

/-- Under the hypotheses of `KLRW.KLRWObject.lt_of_forall_exists_red`, the position of the red
strand `c` does not increase. -/
lemma le_of_forall_exists_red {r : Equiv.Perm (Fin P.numStrands)} {c : Fin P.numStrands}
    (hc : (Y.strandSeq c).color = .red)
    (hblack : ∀ b, (Y.strandSeq b).color = .black →
      ∃ d < b, (Y.strandSeq d).color = .red ∧ Y.redBlock d = Y.redBlock b ∧ r d < r b)
    (hred : ∀ d, (Y.strandSeq d).color = .red → r d < r c → d < c) : r c ≤ c := by
  rw [Fin.le_def, ← Fin.card_Iio, ← Fin.card_Iio]
  refine Finset.card_le_card_of_injOn ⇑r⁻¹ (fun p hp => ?_) r⁻¹.injective.injOn
  exact Finset.mem_Iio.2 (lt_of_forall_exists_red hc hblack hred (by simpa using hp))

/-- A red strand is not in a set of black strands. -/
lemma notMem_of_color_eq_red (hT : ∀ p ∈ T, (Y.strandSeq p).color = .black)
    (hq : (Y.strandSeq q).color = .red) : q ∉ T := fun h =>
  absurd ((hT q h).symm.trans hq) (by simp)

/-- A permutation from `Y` to `Y_T` that preserves the labels puts the red strands at the same
positions as `movePerm`. -/
lemma apply_eq_movePerm_of_color_eq_red (hT : ∀ p ∈ T, (Y.strandSeq p).color = .black)
    {r : Equiv.Perm (Fin P.numStrands)}
    (hr : (permEnd Y (Y.movePerm T)).strandSeq ∘ r = Y.strandSeq) {c : Fin P.numStrands}
    (hc : (Y.strandSeq c).color = .red) : r c = Y.movePerm T c := by
  have hcm := StrandData.eq_red_redIndex _ hc
  refine (permEnd Y (Y.movePerm T)).eq_of_strandSeq_eq_red ((congrFun hr c).trans hcm) ?_
  rw [strandSeq_permEnd (keepsRed_movePerm hT)]
  simpa using hcm

/-- **The counting argument.** Let `T` be a nonempty set of black strands of `Y`, and let `r` be a
permutation from `Y` to `Y_T` that preserves the labels. Then some black strand can return. -/
theorem exists_canReturn (hT : ∀ p ∈ T, (Y.strandSeq p).color = .black) (hne : T.Nonempty)
    {r : Equiv.Perm (Fin P.numStrands)}
    (hr : (permEnd Y (Y.movePerm T)).strandSeq ∘ r = Y.strandSeq) :
    ∃ b, (Y.strandSeq b).color = .black ∧ Y.CanReturn r b := by
  -- Otherwise every black strand is to the right of the red strand of its block. Then there are at
  -- most as many strands to the left of a red strand `c` as in `Y`. But `Y_T` has more of them if a
  -- strand of the block of `c` has moved.
  by_contra! hno
  have hblack := exists_red_of_forall_not_canReturn hno
  obtain ⟨p, hp⟩ := hne
  obtain ⟨c, hcp, hc, hblock, -⟩ := hblack p (hT p hp)
  have hrc := apply_eq_movePerm_of_color_eq_red hT hr hc
  refine (lt_movePerm_of_mem (notMem_of_color_eq_red hT hc) hcp hblock hp).not_ge ?_
  refine hrc ▸ le_of_forall_exists_red hc hblack fun d hd hdc => ?_
  rw [apply_eq_movePerm_of_color_eq_red hT hr hd, hrc] at hdc
  refine lt_of_not_ge fun h => ?_
  rcases h.eq_or_lt with rfl | h
  · exact lt_irrefl _ hdc
  · exact hdc.not_gt (movePerm_lt_movePerm_of_notMem (notMem_of_color_eq_red hT hd) h)

end KLRW.KLRWObject
