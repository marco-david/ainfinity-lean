/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.PermDiagram
public import KLRW.Grading.Basic

/-! # The degree of a permutation diagram

The diagram of a permutation `π` (`KLRW.permMorph`) crosses every pair of strands that `π` inverts
exactly once. So it is homogeneous for the `q`-grading of the KLRW algebra, of degree the sum of the
degrees of these crossings (`KLRW.permMorph_mem_grading`). This holds for all parameters.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X : KLRWObject P}

/-- The degree of a reduced word of crossings is the sum of the degrees of the crossings of the
pairs of strands that its permutation inverts. For structures with at most one black strand of each
label, `KLRW.strandGenSeqDegree_map_cross` writes this as a sum over pairs of labels. -/
lemma strandGenSeqDegree_map_cross_eq_sum {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w)
    (hc : X.IsCrossable w) : strandGenSeqDegree X (w.map .cross) =
      ∑ x ∈ inversions (wordPerm w), crossDegree P (X.strandSeq x.1) (X.strandSeq x.2) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    rw [List.map_cons, strandGenSeqDegree_cons, ih hw.1 hc.1, wordPerm_cons,
      inversions_adjSwap_mul hw.2, Finset.sum_insert (pair_notMem_inversions _ k),
      StrandGenOp.degree_cross, strandSeq_strandGenSeqEnd_map_cross hc.1]
    rfl

/-- A permutation diagram is homogeneous. -/
lemma permMorph_mem_grading (π : Equiv.Perm (Fin P.numStrands)) :
    permMorph θ X π ∈ KLRWAlg.grading θ P
      (∑ x ∈ inversions π, crossDegree P (X.strandSeq x.1) (X.strandSeq x.2)) := by
  by_cases h : X.KeepsRed π
  · have h := strandGenSeqDegree_map_cross_eq_sum (isReducedWord_normalWord π)
      (KLRWObject.isCrossable_normalWord_iff.2 h)
    rw [wordPerm_normalWord] at h
    exact h ▸ KLRWAlg.wordMorph_mem_grading θ X _
  · exact permMorph_eq_zero (θ := θ) h ▸ zero_mem _

end KLRW
