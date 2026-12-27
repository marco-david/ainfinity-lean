/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Inversions
public import KLRW.Basis.StrandCount

/-! # The order of the strands of an object

Let `P` be a KLRW structure in which every label occurs on at most one black strand. Then the
strands of an object are distinct, all objects have the same strands, and an object is determined
by the order of its strands. This file defines this order (`KLRW.KLRWObject.Before`) and says how a
crossing changes it. Some of the statements hold for every `P`.

## Main definitions

* `KLRW.KLRWObject.Before Y d d'`: the strand `d` is left of the strand `d'` in `Y`.

## Main statements

* `KLRW.KLRWObject.strandSeq_injective`: the strands of an object are distinct.
* `KLRW.KLRWObject.exists_strandSeq_eq_comp_inv`: the strands of two objects differ by a
  permutation of the positions.
* `KLRW.KLRWObject.eq_of_before_imp`: an object is determined by the order of its strands.
* `KLRW.KLRWObject.before_afterCross_iff`, `KLRW.KLRWObject.afterCross_before`: a crossing changes
  the order of the two crossed strands only.
* `KLRW.KLRWObject.isCrossable_of_strandSeq_eq`: a reduced word between two objects crosses no two
  red strands.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

namespace KLRWObject

/-! ## Objects without repeated strands -/

/-- If every label occurs on at most one black strand, the strands of an object are distinct. -/
theorem strandSeq_injective (hP : ∀ i, P.blackStrands i ≤ 1) (M : KLRWObject P) :
    Function.Injective M.strandSeq := by
  intro p q hpq
  cases hq : M.strandSeq q with
  | red m => exact M.eq_of_strandSeq_eq_red (hpq.trans hq) hq
  | black i =>
    exact Finset.card_le_one.1 ((M.card_filter_strandSeq_eq_black i).trans_le (hP i)) p
      (by simp [hpq, hq]) q (by simp [hq])

/-- If every label occurs on at most one black strand, no object has two neighbouring black
strands with the same label. -/
lemma not_sameBlack (hP : ∀ i, P.blackStrands i ≤ 1) (M : KLRWObject P)
    (k : Fin (P.numStrands - 1)) (i : V) : ¬ M.SameBlack k i :=
  fun h => adjLeft_ne_adjRight k (M.strandSeq_injective hP (h.1.trans h.2.symm))

/-- The strand at a position of an object occurs in every other object. -/
lemma exists_strandSeq_eq (M N : KLRWObject P) (p : Fin P.numStrands) :
    ∃ q, N.strandSeq q = M.strandSeq p := by
  cases hp : M.strandSeq p with
  | red m => exact N.red_mem m
  | black i =>
    have h : 0 < (Finset.univ.filter fun p => M.strandSeq p = .black i).card :=
      Finset.card_pos.2 ⟨p, by simp [hp]⟩
    rw [M.card_filter_strandSeq_eq_black, ← N.card_filter_strandSeq_eq_black] at h
    obtain ⟨q, hq⟩ := Finset.card_pos.1 h
    exact ⟨q, (Finset.mem_filter.1 hq).2⟩

/-! ## The order of the strands -/

section Before

/-- The strand `d` is left of the strand `d'` in the object `Y`. -/
def Before (Y : KLRWObject P) (d d' : StrandData V numRed) : Prop :=
  ∃ p q, p < q ∧ Y.strandSeq p = d ∧ Y.strandSeq q = d'

variable (hP : ∀ i, P.blackStrands i ≤ 1) (Y M : KLRWObject P)

include hP in
/-- The strands at two positions of `Y` are in the order of the positions. -/
lemma before_strandSeq_iff {p q : Fin P.numStrands} :
    Y.Before (Y.strandSeq p) (Y.strandSeq q) ↔ p < q := by
  refine ⟨fun ⟨p', q', h, hp, hq⟩ => ?_, fun h => ⟨p, q, h, rfl, rfl⟩⟩
  rwa [← Y.strandSeq_injective hP hp, ← Y.strandSeq_injective hP hq]

include hP in
/-- A strand is not left of itself. -/
lemma not_before_self (d : StrandData V numRed) : ¬ Y.Before d d := by
  rintro ⟨p, q, h, rfl, hq⟩
  exact h.ne (Y.strandSeq_injective hP hq).symm

include hP in
/-- If `d` is left of `d'`, then `d'` is not left of `d`. -/
lemma Before.asymm {Y : KLRWObject P} {d d' : StrandData V numRed} (h : Y.Before d d') :
    ¬ Y.Before d' d := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  rw [before_strandSeq_iff hP]
  exact hpq.asymm

include hP in
lemma Before.trans {Y : KLRWObject P} {d d' d'' : StrandData V numRed} (h : Y.Before d d')
    (h' : Y.Before d' d'') : Y.Before d d'' := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  obtain ⟨q', r, hqr, hq, rfl⟩ := h'
  rw [Y.strandSeq_injective hP hq] at hqr
  exact ⟨p, r, hpq.trans hqr, rfl, rfl⟩

include hP in
/-- Two different strands of an object `M` are in one of the two orders in `Y`. -/
lemma before_or_before {p q : Fin P.numStrands} (hpq : p ≠ q) :
    Y.Before (M.strandSeq p) (M.strandSeq q) ∨ Y.Before (M.strandSeq q) (M.strandSeq p) := by
  obtain ⟨p', hp⟩ := M.exists_strandSeq_eq Y p
  obtain ⟨q', hq⟩ := M.exists_strandSeq_eq Y q
  rw [← hp, ← hq, before_strandSeq_iff hP, before_strandSeq_iff hP]
  refine lt_or_gt_of_ne fun h => hpq (M.strandSeq_injective hP ?_)
  rw [← hp, ← hq, h]

include hP in
/-- For two different strands of `M`, not being left of the other in `Y` means being right of
it. -/
lemma not_before_iff {p q : Fin P.numStrands} (hpq : p ≠ q) :
    ¬ Y.Before (M.strandSeq p) (M.strandSeq q) ↔ Y.Before (M.strandSeq q) (M.strandSeq p) :=
  ⟨(before_or_before hP Y M hpq).resolve_left, Before.asymm hP⟩

/-- The red strands are in the same order in all objects. -/
lemma before_red_red_iff (m m' : Fin numRed) : Y.Before (.red m) (.red m') ↔ m < m' := by
  refine ⟨fun ⟨p, q, h, hp, hq⟩ => Y.red_ordered hp hq h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := Y.red_mem m
  obtain ⟨q, hq⟩ := Y.red_mem m'
  refine ⟨p, q, lt_of_not_ge fun hqp => ?_, hp, hq⟩
  rcases hqp.eq_or_lt with rfl | hqp
  · exact h.ne (StrandData.red.inj (hp.symm.trans hq))
  · exact h.asymm (Y.red_ordered hq hp hqp)

end Before

/-! ## Two objects -/

/-- Without repeated strands, the strands of `M` are a permutation of those of `Y`. -/
lemma exists_strandSeq_eq_comp_inv (hP : ∀ i, P.blackStrands i ≤ 1) (Y M : KLRWObject P) :
    ∃ π : Equiv.Perm (Fin P.numStrands), M.strandSeq = Y.strandSeq ∘ ⇑π⁻¹ := by
  choose q hq using M.exists_strandSeq_eq Y
  have hinj : Function.Injective q := fun p p' h =>
    M.strandSeq_injective hP (by rw [← hq p, ← hq p', h])
  refine ⟨(Equiv.ofBijective q (Finite.injective_iff_bijective.mp hinj))⁻¹, funext fun p => ?_⟩
  rw [inv_inv]
  exact (hq p).symm

/-- If every label occurs on at most one black strand, an object is determined by the order of
its strands. -/
theorem eq_of_before_imp (hP : ∀ i, P.blackStrands i ≤ 1) {M N : KLRWObject P}
    (h : ∀ d d', M.Before d d' → N.Before d d') : M = N := by
  obtain ⟨π, hπ⟩ := N.exists_strandSeq_eq_comp_inv hP M
  have hmono : StrictMono ⇑π⁻¹ := fun p q hpq => (N.before_strandSeq_iff hP).1 <| by
    simpa only [hπ, Function.comp_apply] using h _ _ ⟨p, q, hpq, rfl, rfl⟩
  have hid : ⇑π⁻¹ = id := (hmono.range_inj_of_wellFoundedLT strictMono_id).1 <| by
    rw [Set.range_id, π⁻¹.surjective.range_eq]
  exact KLRWObject.ext (by rw [hπ, hid, Function.comp_id])

/-- A reduced word whose permutation takes the strands of `X` to those of `Y` never crosses two red
strands, because these are in the same order in `X` and `Y`. -/
lemma isCrossable_of_strandSeq_eq {X Y : KLRWObject P} {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) (h : Y.strandSeq = X.strandSeq ∘ ⇑(wordPerm w)⁻¹) :
    X.IsCrossable w := by
  rw [isCrossable_iff_of_isReducedWord hw]
  rintro ⟨p, q⟩ hx ⟨hp, hq⟩
  rw [mem_inversions] at hx
  have hY (r) : Y.strandSeq (wordPerm w r) = X.strandSeq r := by simp [h]
  have hp' := StrandData.eq_red_redIndex _ hp
  have hq' := StrandData.eq_red_redIndex _ hq
  exact (X.red_ordered hp' hq' hx.1).asymm
    (Y.red_ordered ((hY q).trans hq') ((hY p).trans hp') hx.2)

/-! ## The order of the strands after a crossing -/

section AfterCross

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)} {d d' : StrandData V numRed}

/-- A crossing keeps the order of every pair of strands other than the two crossed strands. -/
lemma Before.afterCross (hb : ¬ M.BothRed k) (h : M.Before d d')
    (hne : ¬ (d = M.strandSeq (adjLeft k) ∧ d' = M.strandSeq (adjRight k))) :
    (M.afterCross k).Before d d' := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  refine ⟨adjSwap k p, adjSwap k q, adjSwap_lt_adjSwap k hpq ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact hne ⟨rfl, rfl⟩
  all_goals simp [M.afterCross_strandSeq hb, adjSwap]

/-- The order of a pair of strands after a crossing, other than the two crossed strands, is the
order before the crossing. -/
lemma Before.of_afterCross (hb : ¬ M.BothRed k) (h : (M.afterCross k).Before d d')
    (hne : ¬ (d = M.strandSeq (adjRight k) ∧ d' = M.strandSeq (adjLeft k))) :
    M.Before d d' := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  rw [M.afterCross_strandSeq hb] at hne ⊢
  refine ⟨adjSwap k p, adjSwap k q, adjSwap_lt_adjSwap k hpq ?_, rfl, rfl⟩
  rintro ⟨rfl, rfl⟩
  exact hne (by simp)

/-- A crossing does not change the order of the pairs other than the two crossed strands. -/
lemma before_afterCross_iff (hb : ¬ M.BothRed k)
    (h₁ : (d, d') ≠ (M.strandSeq (adjLeft k), M.strandSeq (adjRight k)))
    (h₂ : (d, d') ≠ (M.strandSeq (adjRight k), M.strandSeq (adjLeft k))) :
    (M.afterCross k).Before d d' ↔ M.Before d d' :=
  ⟨fun h => h.of_afterCross hb (by simpa using h₂), fun h => h.afterCross hb (by simpa using h₁)⟩

/-- The strands crossed at `k` are in the order of their positions. -/
lemma before_adjLeft_adjRight (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    M.Before (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) :=
  ⟨_, _, by simp [Fin.lt_def], rfl, rfl⟩

/-- After the crossing at `k`, the two crossed strands are in the other order. -/
lemma afterCross_before (hb : ¬ M.BothRed k) :
    (M.afterCross k).Before (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) := by
  simpa [M.afterCross_strandSeq hb] using (M.afterCross k).before_adjLeft_adjRight k

end AfterCross

end KLRWObject

end KLRW
