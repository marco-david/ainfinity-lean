/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWStrandGens

/-! # Objects reached by crossings

The two sides of a defining relation of the KLRW algebra are words that lead from an object to the
same object. This file proves the underlying facts on positions (`adjSwap`) and on objects
(`KLRWObject.afterCross`). It does not mention the algebra.

## Main statements

* `adjSwap_comm_of_far`, `adjSwap_braid`: swaps of positions at distant crossings commute, and
  those at a braid satisfy the braid relation.
* `KLRWObject.afterCross_afterCross`: crossing twice at the same position returns to the object.
* `KLRWObject.afterCross_comm`: crossings at distant positions commute.
* `KLRWObject.afterCross_braid`: the two sides of a braid reach the same object.
* `strandGenSeqEnd_replicate_dot`: a word of dots on one strand does not move the strands.
* `strandGenSeqEnd_map_dot`: a word of dots does not move the strands.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- A strand is black or red. -/
lemma StrandColor.eq_black_or_eq_red (c : StrandColor) : c = .black ∨ c = .red := by
  cases c <;> simp

/-! ### Swaps at distant crossings and at a braid -/

@[simp] lemma adjSwap_adjSwap {n : ℕ} (k : Fin (n - 1)) (p : Fin n) : adjSwap k (adjSwap k p) = p :=
  Equiv.swap_apply_self _ _ _

lemma adjSwap_adjLeft_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : adjSwap l (adjLeft k) = adjLeft k :=
  adjSwap_apply_of_ne l (by simp only [ne_eq, Fin.ext_iff, val_adjLeft]; omega)
    (by simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]; omega)

lemma adjSwap_adjRight_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : adjSwap l (adjRight k) = adjRight k :=
  adjSwap_apply_of_ne l (by simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]; omega)
    (by simp only [ne_eq, Fin.ext_iff, val_adjRight]; omega)

/-- Swaps at distant crossings commute. -/
lemma adjSwap_comm_of_far {n : ℕ} {k l : Fin (n - 1)} (h : k.val + 1 < l.val ∨ l.val + 1 < k.val)
    (p : Fin n) : adjSwap k (adjSwap l p) = adjSwap l (adjSwap k p) := by
  ext
  simp only [adjSwap_val]
  split_ifs <;> omega

/-- The swaps at a braid, evaluated at the three strands of the braid. -/
lemma adjSwap_braid_apply {n : ℕ} (k : Fin (n - 2)) :
    adjSwap (braidCrossLeft k) (braidLeft k) = braidMid k ∧
    adjSwap (braidCrossLeft k) (braidMid k) = braidLeft k ∧
    adjSwap (braidCrossLeft k) (braidRight k) = braidRight k ∧
    adjSwap (braidCrossRight k) (braidLeft k) = braidLeft k ∧
    adjSwap (braidCrossRight k) (braidMid k) = braidRight k ∧
    adjSwap (braidCrossRight k) (braidRight k) = braidMid k := by
  refine ⟨adjSwap_adjLeft (braidCrossLeft k), adjSwap_adjRight (braidCrossLeft k),
    adjSwap_apply_of_ne _ ?_ ?_, adjSwap_apply_of_ne _ ?_ ?_, adjSwap_adjLeft (braidCrossRight k),
    adjSwap_adjRight (braidCrossRight k)⟩ <;> simp [Fin.ext_iff]

/-- The swaps at a braid fix every strand outside the braid. -/
lemma adjSwap_braid_of_ne {n : ℕ} (k : Fin (n - 2)) {p : Fin n}
    (h : p.val ≠ k ∧ p.val ≠ k + 1 ∧ p.val ≠ k + 2) :
    adjSwap (braidCrossLeft k) p = p ∧ adjSwap (braidCrossRight k) p = p := by
  refine ⟨adjSwap_apply_of_ne _ ?_ ?_, adjSwap_apply_of_ne _ ?_ ?_⟩ <;>
    exact fun e => by
      simp only [Fin.ext_iff, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, val_braidLeft,
        adjLeft_braidCrossRight, adjRight_braidCrossRight, val_braidMid, val_braidRight] at e
      omega

/-- A position of a braid is one of its three strands, or outside the braid. -/
lemma braid_cases {n : ℕ} (k : Fin (n - 2)) (p : Fin n) :
    p = braidLeft k ∨ p = braidMid k ∨ p = braidRight k ∨
      (p.val ≠ k ∧ p.val ≠ k + 1 ∧ p.val ≠ k + 2) := by
  simp only [Fin.ext_iff, val_braidLeft, val_braidMid, val_braidRight]
  omega

/-- The braid relation for the swaps at a braid. -/
lemma adjSwap_braid {n : ℕ} (k : Fin (n - 2)) (p : Fin n) :
    adjSwap (braidCrossLeft k) (adjSwap (braidCrossRight k) (adjSwap (braidCrossLeft k) p)) =
      adjSwap (braidCrossRight k) (adjSwap (braidCrossLeft k) (adjSwap (braidCrossRight k) p)) := by
  rcases braid_cases k p with rfl | rfl | rfl | hp
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_of_ne k hp]

namespace KLRWObject

variable (M : KLRWObject P)

/-- The strands after a crossing, position by position. -/
lemma afterCross_strandSeq_apply (k : Fin (P.numStrands - 1)) (p : Fin P.numStrands) :
    (M.afterCross k).strandSeq p =
      if M.BothRed k then M.strandSeq p else M.strandSeq (adjSwap k p) := by
  split_ifs with h
  · rw [M.afterCross_of_bothRed h]
  · rw [M.afterCross_strandSeq h, Function.comp_apply]

variable {M} in
/-- A crossing does not move the other strands. -/
lemma afterCross_strandSeq_of_ne {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) :
    (M.afterCross k).strandSeq p = M.strandSeq p := by
  rw [afterCross_strandSeq_apply, adjSwap_apply_of_ne k h₁ h₂, ite_self]

variable {M} in
/-- Crossing the left two strands of a braid, if they are not both red. -/
lemma AtBraid.afterCross_left_of_not_bothRed {k : Fin (P.numStrands - 2)}
    {a b c : StrandData V numRed} (h : M.AtBraid k a b c)
    (hk : ¬ M.BothRed (braidCrossLeft k)) :
    (M.afterCross (braidCrossLeft k)).AtBraid k b a c := by
  simpa [AtBraid, M.afterCross_strandSeq hk, adjSwap_braid_apply] using ⟨h.2.1, h.1, h.2.2⟩

variable {M} in
/-- Crossing the right two strands of a braid, if they are not both red. -/
lemma AtBraid.afterCross_right_of_not_bothRed {k : Fin (P.numStrands - 2)}
    {a b c : StrandData V numRed} (h : M.AtBraid k a b c)
    (hk : ¬ M.BothRed (braidCrossRight k)) :
    (M.afterCross (braidCrossRight k)).AtBraid k a c b := by
  simpa [AtBraid, M.afterCross_strandSeq hk, adjSwap_braid_apply] using ⟨h.1, h.2.2, h.2.1⟩

/-- Crossing at `k` does not change whether the strands at `k` are both red. -/
lemma bothRed_afterCross_iff (k : Fin (P.numStrands - 1)) :
    (M.afterCross k).BothRed k ↔ M.BothRed k := by
  simp only [BothRed, afterCross_strandSeq_apply, adjSwap_adjLeft, adjSwap_adjRight]
  split_ifs <;> tauto

/-- Crossing at `l` does not change whether the strands at a distant crossing `k` are both red. -/
lemma bothRed_afterCross_of_far {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : (M.afterCross l).BothRed k ↔ M.BothRed k := by
  simp only [BothRed, afterCross_strandSeq_apply, adjSwap_adjLeft_of_far h,
    adjSwap_adjRight_of_far h, ite_self]

/-- Crossing twice at the same position returns to the starting object. -/
@[simp] lemma afterCross_afterCross (k : Fin (P.numStrands - 1)) :
    (M.afterCross k).afterCross k = M := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, bothRed_afterCross_iff]
  split_ifs <;> simp [adjSwap]

/-- Crossing two black strands with the same label does not change the object. -/
lemma afterCross_of_sameBlack {k : Fin (P.numStrands - 1)} {i : V} (h : M.SameBlack k i) :
    M.afterCross k = M := by
  have hnot : ¬ M.BothRed k := by simp [BothRed, h.1]
  ext1
  funext p
  rw [M.afterCross_strandSeq hnot, Function.comp_apply]
  by_cases hl : p = adjLeft k
  · rw [hl, adjSwap_adjLeft, h.1, h.2]
  by_cases hr : p = adjRight k
  · rw [hr, adjSwap_adjRight, h.1, h.2]
  rw [adjSwap_apply_of_ne k hl hr]

/-- Crossings at distant positions commute. -/
lemma afterCross_comm {k l : Fin (P.numStrands - 1)} (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    (M.afterCross k).afterCross l = (M.afterCross l).afterCross k := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, bothRed_afterCross_of_far _ h,
    bothRed_afterCross_of_far _ h.symm, adjSwap_comm_of_far h]
  split_ifs <;> rfl

/-- Applying the three crossings of a braid in either order reaches the same object. -/
lemma afterCross_braid (k : Fin (P.numStrands - 2)) :
    ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
        (braidCrossLeft k) =
      ((M.afterCross (braidCrossRight k)).afterCross (braidCrossLeft k)).afterCross
        (braidCrossRight k) := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft,
    adjLeft_braidCrossRight, adjRight_braidCrossRight, adjSwap_braid_apply]
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (braidLeft k)).color with hA | hA <;>
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (braidMid k)).color with hB | hB <;>
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (braidRight k)).color with hC | hC <;>
  simp [hA, hB, hC, adjSwap_braid]

/-- A braid whose outer strands are black with the same label returns, after the three crossings,
to the starting object. -/
lemma afterCross_braid_eq_self {k : Fin (P.numStrands - 2)} {i : V} {d : StrandData V numRed}
    (h : M.AtBraid k (.black i) d (.black i)) :
    ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
      (braidCrossLeft k) = M := by
  ext1
  funext p
  simp only [afterCross_strandSeq_apply, BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft,
    adjLeft_braidCrossRight, adjRight_braidCrossRight, adjSwap_braid_apply, h.1, h.2.1, h.2.2,
    StrandData.color_black, reduceCtorEq, false_and, and_false, ite_false]
  rcases braid_cases k p with rfl | rfl | rfl | hp
  · simp [adjSwap_braid_apply, h.1, h.2.2]
  · simp [adjSwap_braid_apply]
  · simp [adjSwap_braid_apply, h.1, h.2.2]
  · simp [adjSwap_braid_of_ne k hp]

end KLRWObject

/-- A word of dots on one strand does not move the strands. -/
@[simp] lemma strandGenSeqEnd_replicate_dot (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    strandGenSeqEnd M (List.replicate n (.dot p)) = M := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, strandGenSeqEnd_cons, ih, StrandGenOp.apply_dot]

/-- Dots do not move the strands. -/
@[simp] lemma strandGenSeqEnd_map_dot_append (M : KLRWObject P) (ds : List (Fin P.numStrands))
    (w : List (StrandGenOp P)) : strandGenSeqEnd M (ds.map .dot ++ w) = strandGenSeqEnd M w := by
  induction ds <;> simp_all

/-- A word of dots does not move the strands. -/
lemma strandGenSeqEnd_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    strandGenSeqEnd M (ds.map .dot) = M := by
  simpa using strandGenSeqEnd_map_dot_append M ds []

end KLRW
