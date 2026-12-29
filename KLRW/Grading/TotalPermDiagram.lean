/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.PermDiagram
public import KLRW.Grading.TotalGrading

/-! # The total degree of a permutation diagram

This file is the companion of `KLRW/Grading/PermDiagram.lean` for the gradings of
`KLRW/Grading/TotalGrading.lean`, in which the parameters may have a degree. The diagram of a
permutation `π` (`KLRW.permMorph`) crosses every pair of strands that `π` inverts exactly once, so
for all weights `w` of the generators it is homogeneous, of degree the sum of the degrees of these
crossings (`KLRW.permMorph_mem_totalGrading`).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed} (w : GeneratorWeights V) {X : KLRWObject P}

/-- The degree of a reduced word of crossings, for the weights `w`, is the sum of the degrees of the
crossings of the pairs of strands that its permutation inverts. -/
lemma GeneratorWeights.wordDegree_map_cross_eq_sum {u : List (Fin (P.numStrands - 1))}
    (hu : IsReducedWord u) (hc : X.IsCrossable u) : w.wordDegree X (u.map .cross) =
      ∑ x ∈ inversions (wordPerm u), w.crossDegree P (X.strandSeq x.1) (X.strandSeq x.2) := by
  induction u with
  | nil => simp
  | cons k u ih =>
    rw [List.map_cons, wordDegree_cons, ih hu.1 hc.1, wordPerm_cons,
      inversions_adjSwap_mul hu.2, Finset.sum_insert (pair_notMem_inversions _ k),
      moveDegree_cross, strandSeq_strandGenSeqEnd_map_cross hc.1]
    rfl

variable {S τ : Type*} [CommRing S] [SetLike τ S] {ℛ : ℤ → τ} [SetLike.GradedMonoid ℛ]
  {θ : KLRWParams S Γ}

/-- A permutation diagram is homogeneous for the total degree. -/
lemma permMorph_mem_totalGrading (π : Equiv.Perm (Fin P.numStrands)) :
    permMorph θ X π ∈ KLRWAlg.totalGrading ℛ w θ P
      (∑ x ∈ inversions π, w.crossDegree P (X.strandSeq x.1) (X.strandSeq x.2)) := by
  by_cases h : X.KeepsRed π
  · have h := w.wordDegree_map_cross_eq_sum (isReducedWord_normalWord π)
      (KLRWObject.isCrossable_normalWord_iff.2 h)
    rw [wordPerm_normalWord] at h
    exact h ▸ KLRWAlg.wordMorph_mem_totalGrading X _
  · exact permMorph_eq_zero (θ := θ) h ▸ zero_mem _

end KLRW
