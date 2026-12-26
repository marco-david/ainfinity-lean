/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ZeroParams.PermBasis
public import KLRW.Standard.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Moving black strands to the left end of their blocks

A block of a state `Y` (`KLRW.KLRWObject.redBlock`) consists of one red strand and the black strands
to its right, up to the next red strand. For a set `T` of black strands, let `Y_T` be the
state in which the strands of `T` have moved to the left of the red strand of their block, in
reversed order. The permutation from `Y` to `Y_T` is `KLRW.KLRWObject.movePerm Y T`. For `p < q`, it
exchanges the order of the strands `p` and `q` if and only if they are in the same block and
`q ∈ T` (`KLRW.KLRWObject.movePerm_lt_movePerm_iff`).

## Main statements

* `KLRW.KLRWObject.isReducedPair_movePerm_iff`: after a permutation of the strands, only orthogonal
  strands cross twice when `b` returns to its place if and only if `b` is to the left of the
  strands of its block that were to its left in `Y` (`KLRW.KLRWObject.CanReturn`), except for
  orthogonal ones.
* `KLRW.KLRWObject.exists_canReturn`: the counting argument. If `T` is not empty, every
  permutation from `Y` to `Y_T` that preserves the labels has a black strand with this property.
-/

@[expose] public section

namespace KLRW.KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## The permutation that moves the strands of a set -/

/-- The key by which the strands of `Y` are sorted in the state `Y_T`: first by the block, then
the strands of `T` in reversed order, then the other strands. -/
def moveKey (Y : KLRWObject P) (T : Finset (Fin P.numStrands)) (p : Fin P.numStrands) : ℤ :=
  2 * P.numStrands * Y.redBlock p + if p ∈ T then -(p.val : ℤ) - 1 else p.val

variable (Y : KLRWObject P) (T : Finset (Fin P.numStrands)) {p q : Fin P.numStrands}

lemma moveKey_lt_of_redBlock_lt (h : Y.redBlock p < Y.redBlock q) :
    Y.moveKey T p < Y.moveKey T q := by
  have hmul : (2 * P.numStrands : ℤ) * (Y.redBlock p + 1) ≤ 2 * P.numStrands * Y.redBlock q :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
  rw [mul_add] at hmul
  rw [moveKey, moveKey]
  split_ifs <;> omega

lemma moveKey_injective : Function.Injective (Y.moveKey T) := by
  intro p q h
  rcases lt_trichotomy (Y.redBlock p) (Y.redBlock q) with hb | hb | hb
  · exact absurd h (Y.moveKey_lt_of_redBlock_lt T hb).ne
  · rw [moveKey, moveKey, hb, add_right_inj] at h
    split_ifs at h <;> omega
  · exact absurd h (Y.moveKey_lt_of_redBlock_lt T hb).ne'

/-- The permutation that moves the strands of the set `T` of positions of `Y` to the left of the
other strands of their blocks, in reversed order. -/
def movePerm : Equiv.Perm (Fin P.numStrands) :=
  (Tuple.sort (Y.moveKey T))⁻¹

variable {Y T}

lemma movePerm_lt_iff_moveKey :
    Y.movePerm T p < Y.movePerm T q ↔ Y.moveKey T p < Y.moveKey T q := by
  have h : StrictMono (Y.moveKey T ∘ Tuple.sort (Y.moveKey T)) :=
    (Tuple.monotone_sort _).strictMono_of_injective
      ((Y.moveKey_injective T).comp (Equiv.injective _))
  rw [← h.lt_iff_lt]
  simp [movePerm]

/-- **The strands exchanged by `movePerm`.** The strands `p < q` of `Y` are exchanged if and only
if they are in the same block and `q` moves. -/
lemma movePerm_lt_movePerm_iff (hpq : p < q) :
    Y.movePerm T q < Y.movePerm T p ↔ Y.redBlock p = Y.redBlock q ∧ q ∈ T := by
  rw [movePerm_lt_iff_moveKey]
  rcases (Y.redBlock_monotone hpq.le).lt_or_eq with hb | hb
  · exact iff_of_false (Y.moveKey_lt_of_redBlock_lt T hb).not_gt fun h => hb.ne h.1
  · rw [moveKey, moveKey, hb, add_lt_add_iff_left]
    rw [Fin.lt_def] at hpq
    split_ifs with h h' <;> simp only [h, true_and, iff_true, iff_false] <;> omega

variable (Y) in
lemma monotone_moveKey_empty : Monotone (Y.moveKey ∅) := fun p q hpq => by
  rcases (Y.redBlock_monotone hpq).lt_or_eq with hb | hb
  · exact (Y.moveKey_lt_of_redBlock_lt ∅ hb).le
  · simpa [moveKey, hb] using hpq

variable (Y) in
@[simp] lemma movePerm_empty : Y.movePerm ∅ = 1 := by
  rw [movePerm, Tuple.sort_eq_refl_iff_monotone.2 Y.monotone_moveKey_empty]
  rfl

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

/-- The strands exchanged by the return of `b` from its position in `Y_{T ∪ {b}}` to its position
in `Y_T`: the strand `b` and the strands of its block to its left in `Y`. -/
lemma movePerm_insert_lt_iff {b u v : Fin P.numStrands} (hb : b ∉ T) :
    (Y.movePerm (insert b T) u < Y.movePerm (insert b T) v ∧ Y.movePerm T v < Y.movePerm T u) ↔
      u = b ∧ v < b ∧ Y.redBlock v = Y.redBlock b := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · have h' := movePerm_lt_movePerm_iff (Y := Y) (T := insert b T) huv
    refine iff_of_false (fun h => ?_) fun h => (huv.trans h.2.1).ne h.1
    have hv := (movePerm_lt_movePerm_iff huv).1 h.2
    exact (h'.2 ⟨hv.1, Finset.mem_insert_of_mem hv.2⟩).not_gt h.1
  · exact iff_of_false (fun h => lt_irrefl _ h.1) fun h => h.2.1.ne h.1
  · have hT : Y.movePerm T v < Y.movePerm T u ↔ ¬ Y.movePerm T u < Y.movePerm T v :=
      ⟨fun h => h.not_gt, fun h =>
        lt_of_le_of_ne (not_lt.1 h) ((Y.movePerm T).injective.ne huv.ne)⟩
    rw [hT, movePerm_lt_movePerm_iff huv, movePerm_lt_movePerm_iff huv, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hblock, rfl | hu⟩, h⟩
      exacts [⟨rfl, huv, hblock⟩, absurd ⟨hblock, hu⟩ h]
    · rintro ⟨rfl, -, hblock⟩
      exact ⟨⟨hblock, .inl rfl⟩, fun h => hb h.2⟩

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

/-- A set that an injection of positions sends to the left of `a` has at most `a` elements. -/
lemma card_le_of_forall_lt {n : ℕ} (r : Equiv.Perm (Fin n)) {A : Finset (Fin n)} {a : Fin n}
    (h : ∀ q ∈ A, r q < a) : A.card ≤ a := by
  rw [← A.card_map r.toEmbedding, ← Fin.card_Iio a]
  exact Finset.card_le_card fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    exact Finset.mem_Iio.2 (h q hq)

/-- A set that contains all positions that a permutation sends to the left of `a` has at least `a`
elements. -/
lemma le_card_of_forall_mem {n : ℕ} (r : Equiv.Perm (Fin n)) {A : Finset (Fin n)} {a : Fin n}
    (h : ∀ q, r q < a → q ∈ A) : a ≤ A.card := by
  rw [← Fin.card_Iio a, ← (Finset.Iio a).card_map r.symm.toEmbedding]
  exact Finset.card_le_card fun p hp => h p (by simpa [Equiv.symm_apply_eq] using hp)

/-- A strand to the left of a strand that does not move stays to its left. -/
lemma movePerm_lt_movePerm_of_notMem (hq : q ∉ T) (hpq : p < q) :
    Y.movePerm T p < Y.movePerm T q :=
  lt_of_le_of_ne (not_lt.1 fun h => hq ((movePerm_lt_movePerm_iff hpq).1 h).2)
    ((Y.movePerm T).injective.ne hpq.ne)

/-- The strands of `Y` that are to the left of the red strand `c` after the strands of `T` have
moved are those to its left in `Y` and the strands of its block in `T`. So their number increases
if a strand of the block of `c` moves. -/
lemma lt_movePerm_of_mem {c p : Fin P.numStrands} (hc : c ∉ T) (hcp : c < p)
    (hblock : Y.redBlock c = Y.redBlock p) (hp : p ∈ T) : c < Y.movePerm T c := by
  have h := card_le_of_forall_lt (Y.movePerm T) (A := insert p (Finset.Iio c))
    (Finset.forall_mem_insert _ _ _ |>.2 ⟨(movePerm_lt_movePerm_iff hcp).2 ⟨hblock, hp⟩,
      fun q hq => movePerm_lt_movePerm_of_notMem hc (Finset.mem_Iio.1 hq)⟩)
  rw [Finset.card_insert_of_notMem (by simp [hcp.le]), Fin.card_Iio] at h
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
  have h := le_card_of_forall_mem r (A := Finset.Iio c) (a := r c) fun p hp =>
    Finset.mem_Iio.2 (lt_of_forall_exists_red hc hblack hred hp)
  rwa [Fin.card_Iio] at h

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

/-- **The counting argument.** Let `r` be the positions of the strands of `Y` after a permutation
to `Y_T` that preserves the labels, and let `T` be a nonempty set of black strands. Then some black
strand can return. Otherwise all black strands are to the right of the red strand of their block, so
the strands to the left of a red strand `c` are at most as many as in `Y`, but in `Y_T` there are
more if a strand of the block of `c` has moved. -/
theorem exists_canReturn (hT : ∀ p ∈ T, (Y.strandSeq p).color = .black) (hne : T.Nonempty)
    {r : Equiv.Perm (Fin P.numStrands)}
    (hr : (permEnd Y (Y.movePerm T)).strandSeq ∘ r = Y.strandSeq) :
    ∃ b, (Y.strandSeq b).color = .black ∧ Y.CanReturn r b := by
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
