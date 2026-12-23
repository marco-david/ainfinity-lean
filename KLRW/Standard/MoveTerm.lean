/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.BlockMove
public import KLRW.Standard.FarTransport
public import KLRW.Standard.MoveStrandIdeal

/-! # The differential of the complex of standard modules, as elements of the algebra

Let `Y` and `Y₂` be states. A black strand of the last block of `Y` that is far from all strands to
its right can leave this block: it moves to the left of the last red strand, at the position `a`.
There is at most one such strand for each label `i` (`KLRW.KLRWObject.IsRightFree.eq`). If the
resulting state `Y.pullLeft a q` is in the far class of `Y₂`, this gives a morphism from `Y₂` to
`Y`, the element `KLRW.moveTerm θ Y i Y₂`. The sum over the labels, with signs, is the element
`KLRW.moveElt θ Y Y₂`. The right multiplication with this element is the component from the standard
module of `Y` to the standard module of `Y₂` of the differential of the complex of standard modules.

## Main definitions

* `KLRW.KLRWObject.IsLastRed Y a`: the last red strand of `Y` is at the position `a`.
* `KLRW.moveTerm θ Y i Y₂`: the term of the label `i`.
* `KLRW.KLRWObject.moveSign Y i`: the sign of the label `i`: it counts the strands of the last block
  with a smaller label.
* `KLRW.moveElt θ Y Y₂`: the signed sum of the terms of all labels.

## Main statements

* `KLRW.moveTerm_eq`: the term of a label if the free position is given.
* `KLRW.farMorph_mul_moveTerm`, `KLRW.moveTerm_mul_farMorph`, `KLRW.farMorph_mul_moveElt`,
  `KLRW.moveElt_mul_farMorph`: the elements are natural for the far morphisms, in both arguments.
* `KLRW.mul_moveTerm_mem_standardIdeal`, `KLRW.mul_moveElt_mem_standardIdeal`,
  `KLRW.standardIdeal_le_comap_moveElt`: the right multiplication with the elements maps the ideal
  of `Y` into the ideal of `Y₂`.
* `KLRW.KLRWObject.IsFarReachable.moveSign_eq`: the sign is the same for all states of a far class.
* `KLRW.KLRWObject.IsLastRed.moveSign_pullLeft`, `KLRW.KLRWObject.IsLastRed.moveSign_mul_moveSign`:
  the sign after a move, and the opposite signs of two moves in the two orders.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## The last red strand -/

namespace KLRWObject

variable {W Y : KLRWObject P} {i j : V} {a a' p q : Fin P.numStrands}

/-- The last red strand of `Y` is at the position `a`. The strands to its right are the black
strands of the last block. -/
structure IsLastRed (Y : KLRWObject P) (a : Fin P.numStrands) : Prop where
  /-- The strand at `a` is red. -/
  color_eq_red : (Y.strandSeq a).color = .red
  /-- The strands to the right of `a` are black. -/
  color_eq_black : ∀ p, a < p → (Y.strandSeq p).color = .black

/-- The position of the last red strand is unique. -/
lemma IsLastRed.eq (ha : Y.IsLastRed a) (ha' : Y.IsLastRed a') : a = a' := by
  by_contra h
  obtain h | h := lt_or_gt_of_ne h
  · simpa [ha.color_eq_black _ h] using ha'.color_eq_red
  · simpa [ha'.color_eq_black _ h] using ha.color_eq_red

/-- If there are red strands, there is a last one. -/
lemma exists_isLastRed (Y : KLRWObject P) (h : 0 < numRed) : ∃ a, Y.IsLastRed a := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun p => (Y.strandSeq p).color = .red) id
    (Finset.card_pos.1 (Y.card_red.symm ▸ h))
  refine ⟨a, (Finset.mem_filter.1 ha).2, fun p hp => ?_⟩
  refine (StrandColor.eq_black_or_eq_red _).resolve_right fun hr => hp.not_ge ?_
  exact hmax p (Finset.mem_filter.2 ⟨Finset.mem_univ p, hr⟩)

/-- The states of a far class have the last red strand at the same position. -/
lemma IsFarReachable.isLastRed (h : W.IsFarReachable Y) (ha : Y.IsLastRed a) : W.IsLastRed a :=
  ⟨(h.color_eq a).trans ha.1, fun p hp => (h.color_eq p).trans (ha.2 p hp)⟩

/-- After a black strand has moved to the left of the last red strand, the last red strand is one
step further to the right. -/
lemma IsLastRed.pullLeft (ha : Y.IsLastRed a) (haq : a < q) (ha' : a'.val = a.val + 1) :
    (Y.pullLeft a q).IsLastRed a' :=
  ⟨color_pullLeft_eq_red ha.1 (ha.2 q haq) haq ha',
    fun _ hp => color_pullLeft_eq_black ha.2 haq (ha' ▸ hp)⟩

end KLRWObject

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## Composites of far morphisms without a hypothesis on the third state -/

section FarMorph

variable {U Y' Y₂ : KLRWObject P}

/-- Two far morphisms compose if the first one is not zero. -/
lemma farMorph_mul_farMorph_of_right (U : KLRWObject P) (h : Y'.IsFarReachable Y₂) :
    farMorph θ U Y' * farMorph θ Y' Y₂ = farMorph θ U Y₂ := by
  by_cases hU : U.IsFarReachable Y'
  · exact farMorph_mul_farMorph θ hU h
  · rw [farMorph_of_not_isFarReachable θ hU, zero_mul, farMorph_of_not_isFarReachable θ
      fun h' => hU (h'.trans h.symm)]

/-- Two far morphisms compose if the second one is not zero. -/
lemma farMorph_mul_farMorph_of_left (hU : U.IsFarReachable Y') (Y₂ : KLRWObject P) :
    farMorph θ U Y' * farMorph θ Y' Y₂ = farMorph θ U Y₂ := by
  by_cases h : Y'.IsFarReachable Y₂
  · exact farMorph_mul_farMorph θ hU h
  · rw [farMorph_of_not_isFarReachable θ h, mul_zero, farMorph_of_not_isFarReachable θ
      fun h' => h (hU.symm.trans h')]

end FarMorph

/-! ## The term of a label -/

variable {W Y Y₂ Y₃ : KLRWObject P} {i j : V} {a q : Fin P.numStrands}

open Classical in
/-- The term of the label `i` in the differential from the standard module of `Y` to the standard
module of `Y₂`. If the last block of `Y` has a black strand with the label `i`, at the position `q`,
that is far from all strands to its right, this is the far morphism from `Y₂` to the state in
which this strand has moved to the left of the last red strand, followed by the diagram that moves
the strand back to `q`. Otherwise it is `0`. It is also `0` if the state after the move is not in
the far class of `Y₂`. The sum has at most one term that is not zero (`KLRW.moveTerm_eq`). -/
noncomputable def moveTerm (Y : KLRWObject P) (i : V) (Y₂ : KLRWObject P) : KLRWAlg θ P :=
  ∑ a : Fin P.numStrands, ∑ q : Fin P.numStrands,
    if Y.IsLastRed a ∧ a < q ∧ Y.IsRightFree i q then
      pushRightMorph θ Y a q * farMorph θ (Y.pullLeft a q) Y₂
    else 0

/-- **The term of a label**, if the last red strand is at `a` and the free position is `q`. -/
theorem moveTerm_eq (ha : Y.IsLastRed a) (haq : a < q) (hq : Y.IsRightFree i q)
    (Y₂ : KLRWObject P) :
    moveTerm θ Y i Y₂ = pushRightMorph θ Y a q * farMorph θ (Y.pullLeft a q) Y₂ := by
  rw [moveTerm, Fintype.sum_eq_single a, Fintype.sum_eq_single q, ite_eq_left ⟨ha, haq, hq⟩]
  · exact fun q' hq' => ite_eq_right fun h => hq' (h.2.2.eq hq)
  · exact fun a' ha' => Finset.sum_eq_zero fun q' _ => ite_eq_right fun h => ha' (h.1.eq ha)

/-- The term is zero if the last block has no free position with the label `i`. -/
theorem moveTerm_eq_zero (h : ∀ a q, Y.IsLastRed a → a < q → ¬ Y.IsRightFree i q)
    (Y₂ : KLRWObject P) : moveTerm θ Y i Y₂ = 0 :=
  Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ =>
    ite_eq_right fun h' => h a q h'.1 h'.2.1 h'.2.2

/-- The term is zero if the state after the move is not in the far class of `Y₂`. -/
theorem moveTerm_eq_zero_of_not_isFarReachable (ha : Y.IsLastRed a) (haq : a < q)
    (hq : Y.IsRightFree i q) (h : ¬ (Y.pullLeft a q).IsFarReachable Y₂) :
    moveTerm θ Y i Y₂ = 0 := by
  rw [moveTerm_eq θ ha haq hq, farMorph_of_not_isFarReachable θ h, mul_zero]

/-- The term of a label is a morphism from `Y₂` to `Y`. -/
lemma moveTerm_mem_klrwHom (Y : KLRWObject P) (i : V) (Y₂ : KLRWObject P) :
    moveTerm θ Y i Y₂ ∈ klrwHom θ Y₂ Y := by
  refine sum_mem fun a _ => sum_mem fun q _ => ?_
  split_ifs
  · exact mul_mem_klrwHom (farMorph_mem_klrwHom θ _ _) (pushRightMorph_mem_klrwHom θ _ _ _)
  · exact zero_mem _

/-- **Naturality in the source**: a far morphism to `W` after the term of `Y` is the term of
`W`. -/
theorem farMorph_mul_moveTerm (h : W.IsFarReachable Y) (i : V) (Y₂ : KLRWObject P) :
    farMorph θ W Y * moveTerm θ Y i Y₂ = moveTerm θ W i Y₂ := by
  by_cases hY : ∃ a q, Y.IsLastRed a ∧ a < q ∧ Y.IsRightFree i q
  · obtain ⟨a, q, ha, haq, hq⟩ := hY
    obtain ⟨q', haq', hq'⟩ := h.exists_isRightFree ha.1 haq hq
    obtain ⟨hr, hmul⟩ := farMorph_mul_pushRightMorph θ h ha.1 haq hq hq'
    rw [moveTerm_eq θ ha haq hq, moveTerm_eq θ (h.isLastRed ha) haq' hq', ← mul_assoc, hmul,
      mul_assoc, farMorph_mul_farMorph_of_left θ hr]
  · rw [moveTerm_eq_zero θ fun a q ha haq hq => hY ⟨a, q, ha, haq, hq⟩, mul_zero,
      moveTerm_eq_zero θ fun a q ha haq hq => ?_]
    obtain ⟨q', haq', hq'⟩ := h.symm.exists_isRightFree ha.1 haq hq
    exact hY ⟨a, q', h.symm.isLastRed ha, haq', hq'⟩

/-- **Naturality in the target**: the term for `Y₂` after a far morphism from `Y₃` to `Y₂` is the
term for `Y₃`. -/
theorem moveTerm_mul_farMorph (Y : KLRWObject P) (i : V) (h : Y₂.IsFarReachable Y₃) :
    moveTerm θ Y i Y₂ * farMorph θ Y₂ Y₃ = moveTerm θ Y i Y₃ := by
  simp only [moveTerm, Finset.sum_mul, ite_mul, zero_mul, mul_assoc,
    farMorph_mul_farMorph_of_right θ _ h]

/-! ## The sign of a label -/

namespace KLRWObject

section Sign

variable [LinearOrder V]

/-- The sign of the label `i` in the differential: `(-1) ^ n`, where `n` is the number of black
strands of the last block of `Y` with a label smaller than `i`. -/
def moveSign (Y : KLRWObject P) (i : V) : ℤ :=
  (-1) ^ (Finset.univ.filter fun p =>
    Y.redBlock p = numRed ∧ ∃ j, j < i ∧ Y.strandSeq p = .black j).card

/-- A far crossing does not change the sign. -/
lemma IsFarCross.moveSign_afterCross {k : Fin (P.numStrands - 1)} (hk : Y.IsFarCross k) (i : V) :
    (Y.afterCross k).moveSign i = Y.moveSign i := by
  have hb := ((IsFarReachable.refl Y).afterCross hk).redBlock_eq
  obtain ⟨j, j', ⟨-, hj'⟩, -⟩ := id hk
  rw [moveSign, moveSign]
  congr 1
  refine Finset.card_equiv (adjSwap k) fun p => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk.strandSeq_afterCross, ← hb,
    redBlock_adjSwap (Y := Y) (congrArg StrandData.color hj')]

/-- **The sign is the same for all states of a far class.** -/
theorem IsFarReachable.moveSign_eq (h : W.IsFarReachable Y) : W.moveSign = Y.moveSign := by
  obtain ⟨w, hw, rfl⟩ := h
  induction w with
  | nil => rfl
  | cons k w ih => exact (funext hw.2.moveSign_afterCross).trans (ih hw.1)

/-- The number of strands of the last block with a label smaller than `j`, before and after the
move of a strand with the label `i`. -/
lemma IsLastRed.card_filter_pullLeft (ha : Y.IsLastRed a) (haq : a < q)
    (hq : Y.strandSeq q = .black i) (j : V) :
    (Finset.univ.filter fun p =>
        Y.redBlock p = numRed ∧ ∃ l, l < j ∧ Y.strandSeq p = .black l).card =
      (if i < j then 1 else 0) + (Finset.univ.filter fun p => (Y.pullLeft a q).redBlock p = numRed ∧
        ∃ l, l < j ∧ (Y.pullLeft a q).strandSeq p = .black l).card := by
  have hb := ha.2 q haq
  have hne : (Y.pullLeft a q).redBlock a ≠ numRed := by
    have := redBlock_pullLeft_self_add_one ha.1 hb haq
    have := redBlock_eq_numRed ha.2
    omega
  rw [Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (cyclePerm a.val q.val) fun p => ite ((Y.pullLeft a q).redBlock p = _ ∧ _) _ _,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ q), cyclePerm_apply_right haq.le,
    ite_eq_right (mt And.left hne), zero_add]
  congr 1
  · simp [redBlock_eq_of_le ha.2 haq.le, redBlock_eq_numRed ha.2, hq]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [redBlock_pullLeft_cyclePerm hb haq.le (Finset.ne_of_mem_erase hr),
      strandSeq_pullLeft_cyclePerm hb]

/-- **The sign after a move**: if a strand with the label `i` leaves the last block, the sign of `j`
changes if and only if `i < j`. -/
theorem IsLastRed.moveSign_pullLeft (ha : Y.IsLastRed a) (haq : a < q)
    (hq : Y.strandSeq q = .black i) (j : V) :
    (Y.pullLeft a q).moveSign j = Y.moveSign j * if i < j then -1 else 1 := by
  rw [moveSign, moveSign, ha.card_filter_pullLeft haq hq]
  split_ifs
  · rw [pow_add, pow_one, mul_comm, ← mul_assoc, neg_one_mul, neg_neg, one_mul]
  · rw [zero_add, mul_one]

/-- **The signs of two moves in the two orders are opposite.** -/
theorem IsLastRed.moveSign_mul_moveSign (ha : Y.IsLastRed a) {p : Fin P.numStrands} (hap : a < p)
    (haq : a < q) (hp : Y.strandSeq p = .black i) (hq : Y.strandSeq q = .black j) (hij : i ≠ j) :
    Y.moveSign i * (Y.pullLeft a p).moveSign j =
      -(Y.moveSign j * (Y.pullLeft a q).moveSign i) := by
  rw [ha.moveSign_pullLeft hap hp, ha.moveSign_pullLeft haq hq]
  obtain h | h := lt_or_gt_of_ne hij
  · rw [ite_eq_left h, ite_eq_right h.asymm]
    ring
  · rw [ite_eq_left h, ite_eq_right h.asymm]
    ring

end Sign

end KLRWObject

/-! ## The element of the differential -/

section MoveElt

variable [LinearOrder V]

/-- The element of the differential from the standard module of `Y` to the standard module of `Y₂`:
the signed sum over the labels of the terms `KLRW.moveTerm`. The differential is the right
multiplication with this element. -/
noncomputable def moveElt (Y Y₂ : KLRWObject P) : KLRWAlg θ P :=
  ∑ i, Y.moveSign i • moveTerm θ Y i Y₂

/-- The element of the differential is a morphism from `Y₂` to `Y`. -/
lemma moveElt_mem_klrwHom (Y Y₂ : KLRWObject P) : moveElt θ Y Y₂ ∈ klrwHom θ Y₂ Y :=
  sum_mem fun i _ => zsmul_mem (moveTerm_mem_klrwHom θ Y i Y₂) _

/-- Naturality in the source for the signed term of a label. -/
lemma farMorph_mul_moveSign_smul_moveTerm (h : W.IsFarReachable Y) (i : V) (Y₂ : KLRWObject P) :
    farMorph θ W Y * (Y.moveSign i • moveTerm θ Y i Y₂) = W.moveSign i • moveTerm θ W i Y₂ := by
  rw [mul_smul_comm, farMorph_mul_moveTerm θ h, h.moveSign_eq]

/-- **Naturality in the source** of the element of the differential. -/
theorem farMorph_mul_moveElt (h : W.IsFarReachable Y) (Y₂ : KLRWObject P) :
    farMorph θ W Y * moveElt θ Y Y₂ = moveElt θ W Y₂ := by
  simp only [moveElt, Finset.mul_sum, farMorph_mul_moveSign_smul_moveTerm θ h]

/-- **Naturality in the target** of the element of the differential. -/
theorem moveElt_mul_farMorph (Y : KLRWObject P) (h : Y₂.IsFarReachable Y₃) :
    moveElt θ Y Y₂ * farMorph θ Y₂ Y₃ = moveElt θ Y Y₃ := by
  simp only [moveElt, Finset.sum_mul, smul_mul_assoc, moveTerm_mul_farMorph θ Y _ h]

end MoveElt

/-! ## The ideals -/

section Ideal

variable [DecidableRel Γ.Adj] {P : KLRWStructure Γ 2} {Y : KLRWObject P} {θ : KLRWParams S Γ}

/-- **The term of a label maps one ideal into the other.** Let the blocks of `Y` be minuscule words,
in a structure with two red strands and weight zero. The right multiplication with the term of a
label maps the left ideal of the standard module of `Y` into the one of `Y₂`. -/
theorem mul_moveTerm_mem_standardIdeal (hY : Y.IsBlockMinuscule) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (i : V) (Y₂ : KLRWObject P)
    {x : KLRWAlg θ P} (hx : x ∈ standardIdeal θ Y) :
    x * moveTerm θ Y i Y₂ ∈ standardIdeal θ Y₂ := by
  simp only [moveTerm, Finset.mul_sum]
  refine sum_mem fun a _ => sum_mem fun q _ => ?_
  split_ifs with h
  swap
  · exact (mul_zero x).symm ▸ zero_mem _
  obtain ⟨ha, haq, hq⟩ := h
  by_cases hr : (Y.pullLeft a q).IsFarReachable Y₂
  · rw [← mul_assoc]
    exact mul_farMorph_mem_standardIdeal hr (mul_pushRightMorph_mem_standardIdeal hY.isStandard
      (hY.pullLeft hw ha.1 ha.2 hq haq).isStandard ht hu ha.1 ha.2 haq hq hx)
  · rw [farMorph_of_not_isFarReachable θ hr, mul_zero, mul_zero]
    exact zero_mem _

variable [LinearOrder V]

/-- **The element of the differential maps one ideal into the other.** -/
theorem mul_moveElt_mem_standardIdeal (hY : Y.IsBlockMinuscule) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (Y₂ : KLRWObject P)
    {x : KLRWAlg θ P} (hx : x ∈ standardIdeal θ Y) :
    x * moveElt θ Y Y₂ ∈ standardIdeal θ Y₂ := by
  simp only [moveElt, Finset.mul_sum, mul_smul_comm]
  exact sum_mem fun i _ => zsmul_mem (mul_moveTerm_mem_standardIdeal hY hw ht hu i Y₂ hx) _

/-- **The component of the differential is well defined**: the inclusion of
`KLRW.mul_moveElt_mem_standardIdeal`, in the form that `Submodule.mapQ` needs. -/
theorem standardIdeal_le_comap_moveElt (hY : Y.IsBlockMinuscule) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (Y₂ : KLRWObject P) :
    standardIdeal θ Y ≤ Submodule.comap
      (LinearMap.toSpanSingleton (KLRWAlg θ P) (KLRWAlg θ P) (moveElt θ Y Y₂))
      (standardIdeal θ Y₂) :=
  fun _ hx => mul_moveElt_mem_standardIdeal hY hw ht hu Y₂ hx

end Ideal

end KLRW
