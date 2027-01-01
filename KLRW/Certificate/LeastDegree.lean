/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Enumeration
public import KLRW.Grading.LeastDegree
public import KLRW.Straightening.Grading

/-! # A test that morphisms of small degree are zero

`KLRW.KLRWAlg.eq_zero_of_mem_grading_of_lt` shows that a homogeneous morphism from `X` to `Y` is
zero if its degree is smaller than the degrees of all diagrams from `X` to `Y`. This file tests the
hypothesis by listing the diagrams.

## Main definitions

* `KLRW.Certificate.degreesExceed P X Y d`: the test that all words of crossings of the basis from
  `X` to `Y` have degrees greater than `d`.

## Main statements

* `KLRW.Certificate.degreesExceed_toList_iff`: the test is equivalent to the hypothesis of the
  theorems in `KLRW/Grading/LeastDegree.lean`.
* `KLRW.Certificate.eq_zero_of_degreesExceed`: a morphism from `X` to `Y` of degree `d` is zero if
  the test accepts `d`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}

/-- The test that the words of crossings of the basis of the morphisms from the state `X` to the
state `Y` all have `q`-degrees greater than `d`. -/
def degreesExceed (P : KLRWStructure Γ numRed) (X Y : List (StrandData V numRed)) (d : ℤ) : Bool :=
  (basisWords X Y).all fun u => d < gensDegree P X (u.map .cross)

variable [Fintype V] {P : KLRWStructure Γ numRed} {X Y : KLRWObject P} {d : ℤ}

/-- The degree of a reduced word of crossings, as raw generators, is the degree of the diagram of its
permutation. -/
lemma gensDegree_map_cross_eq_permDegree {v : List (Fin (P.numStrands - 1))} (hv : IsReducedWord v)
    (hc : X.IsCrossable v) :
    gensDegree P X.toList ((v.map (·.val)).map .cross) = X.permDegree (wordPerm v) := by
  rw [gensDegree_toList X (toOps?_map_cross _), strandGenSeqDegree_map_cross_eq_sum hv hc]
  rfl

/-- The test `degreesExceed` in terms of permutations: all permutations that carry the strands of
`X` to those of `Y` have diagrams of degrees greater than `d`. -/
theorem degreesExceed_toList_iff : degreesExceed P X.toList Y.toList d = true ↔
    ∀ π : Equiv.Perm (Fin P.numStrands), Y.strandSeq ∘ π = X.strandSeq → d < X.permDegree π := by
  simp only [degreesExceed, List.all_eq_true, decide_eq_true_eq, mem_basisWords_toList_iff]
  constructor
  · intro h π hπ
    have hc := KLRWObject.isCrossable_normalWord_iff.2 (KLRWObject.keepsRed_of_comp_eq hπ)
    have := h _ ⟨_, rfl, isNormalWord_normalWord π, hc, permEnd_eq_of_comp_eq hπ⟩
    rwa [gensDegree_map_cross_eq_permDegree (isReducedWord_normalWord π) hc,
      wordPerm_normalWord] at this
  · rintro h _ ⟨v, rfl, hv, hc, rfl⟩
    rw [gensDegree_map_cross_eq_permDegree hv.isReducedWord hc]
    refine h _ (funext fun p => ?_)
    simp [strandSeq_strandGenSeqEnd_map_cross hc]

/-- A morphism from `X` to `Y` of degree `d` is zero if the test `degreesExceed` accepts `d`. -/
theorem eq_zero_of_degreesExceed {S : Type*} [CommRing S] {θ : KLRWParams S Γ}
    (h : degreesExceed P X.toList Y.toList d = true) {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ X Y)
    (hd : x ∈ KLRWAlg.grading θ P d) : x = 0 :=
  KLRWAlg.eq_zero_of_mem_grading_of_lt (degreesExceed_toList_iff.1 h) hx hd

end KLRW.Certificate
