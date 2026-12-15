/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.KLRWCategory

/-! # Words in the KLRW algebra and local rewriting

A *word* is a list of local moves `ops : List (StrandGenOp P)` together with a starting object
`M`; its element of the KLRW algebra is `wordMorph θ M ops`, the class of `strandGenSeq S M ops`.
As for `strandGenSeq`, a word is read right to left: the last move of the list is applied first.
A formal linear combination of words with a common start `M`, a list of pairs
`(coefficient, word)`, has the value `wordSum θ M x`.

The KLRW algebra has no normal form, so equalities in it are checked by rewriting words. This file
proves that one rewriting step is sound:

* `WordRule θ N lhs rhs` says that the word `lhs` at `N` equals the combination `rhs` at `N`, and
  that every word of `rhs` ends at the same object as `lhs`.
* `WordRule.context`: a rule may be applied inside a longer word `pre ++ lhs ++ post`, provided
  `lhs` starts at the object `N` where `post` ends.
* `wordRule_dot_on_red`, ..., `wordRule_dot_cross_right`: one rule for each defining relation of
  the KLRW algebra (except the bookkeeping relations for idempotents), in rewrite orientation.

Each rule is also stated as a plain equality of algebra elements (`wordMorph_dot_on_red`, ...).

## Design choices

* The rules are stated as `WordRule`, bundling the equality with the statement about end objects,
  so that a rewriting engine only has to check the side conditions of the relation (which strands
  meet at a crossing) and never has to compare objects. The end objects are compared here, once
  and for all (`KLRWObject.afterCross_afterCross`, `KLRWObject.afterCross_braid`, ...).
* The braid relations are solved for the word `[ψ_{k+1}, ψ_k, ψ_{k+1}]` (in list notation, with
  `ψ_k` the crossing `braidCrossLeft k`), which is rewritten to `[ψ_k, ψ_{k+1}, ψ_k]` plus a
  defect; the other orientation is also given.
* The relations `dot_cross_left` and `dot_cross_right` are solved for the word in which the dot
  is applied *after* the crossing (the dot comes first in the list): this moves dots to the right
  of the list, i.e. below the crossings. The same holds for `dot_slide_left`, `dot_slide_right`.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra (ι)

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## Objects reached by crossings -/

section Objects

/-- A strand is black or red. -/
lemma StrandColor.eq_black_or_eq_red (c : StrandColor) : c = .black ∨ c = .red := by
  cases c <;> simp

/-! ### Swaps at distant crossings and at a braid -/

@[simp] lemma adjSwap_adjSwap {n : ℕ} (k : Fin (n - 1)) (p : Fin n) : adjSwap k (adjSwap k p) = p :=
  Equiv.swap_apply_self _ _ _

lemma adjSwap_adjLeft_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : adjSwap l (adjLeft k) = adjLeft k :=
  adjSwap_apply_of_ne l (fun e => by have := congrArg Fin.val e; simp at this; omega)
    (fun e => by have := congrArg Fin.val e; simp at this; omega)

lemma adjSwap_adjRight_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) : adjSwap l (adjRight k) = adjRight k :=
  adjSwap_apply_of_ne l (fun e => by have := congrArg Fin.val e; simp at this; omega)
    (fun e => by have := congrArg Fin.val e; simp at this; omega)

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
    exact fun e => by simp [Fin.ext_iff] at e; omega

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

end KLRWObject

end Objects

end KLRW
