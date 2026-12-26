/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Basic
public import KLRW.MultiplicityFree.Transition

/-! # The degree of the diagram without double crossings

Let `P` be a KLRW structure with exactly one black strand of each label, and let `Y`, `M` be
objects. The diagram `strandMorph θ hP Y M` from `Y` to `M` without dots in which no two strands
cross twice crosses exactly the pairs of strands that are in different orders in `Y` and in `M`.
So it is homogeneous for the `q`-grading of the KLRW algebra, of degree the sum of the degrees
of the crossings of these pairs.

## Main definitions

* `KLRW.inversionDegree Y M`: the sum of the degrees of the crossings of the pairs of strands
  that are in different orders in `Y` and in `M`.

## Main statements

* `KLRW.strandGenSeqDegree_map_cross`: the degree of a reduced word of crossings from `Y` to `M`
  is `inversionDegree Y M`.
* `KLRW.strandMorph_mem_grading`: `strandMorph θ hP Y M` has degree `inversionDegree Y M`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

open Classical in
/-- The sum of the `q`-degrees of the crossings of the pairs of strands `d`, `d'` with `d` left
of `d'` in `Y` and `d'` left of `d` in `M`. -/
noncomputable def inversionDegree (Y M : KLRWObject P) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x : StrandData V numRed × StrandData V numRed =>
    Y.Before x.1 x.2 ∧ M.Before x.2 x.1), crossDegree P x.1 x.2

/-- No pair of strands is in different orders in `Y` and in `Y`. -/
lemma inversionDegree_self (hP : ∀ i, P.blackStrands i ≤ 1) (Y : KLRWObject P) :
    inversionDegree Y Y = 0 := by
  classical
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨h, h'⟩ := (Finset.mem_filter.mp hx).2
  exact absurd h' (h.asymm hP)

/-- The diagram without double crossings between two objects has the same degree in both
directions. -/
lemma inversionDegree_comm (Y M : KLRWObject P) : inversionDegree Y M = inversionDegree M Y := by
  classical
  refine Finset.sum_equiv (Equiv.prodComm _ _) (fun x => ?_) fun x _ => crossDegree_comm P _ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap]
  exact and_comm

omit [DecidableRel Γ.Adj] in
/-- A crossing of two strands that are in the order of `Y` adds this pair to the pairs of strands
that are in the order of `Y` and in the other order in the object. -/
lemma before_and_afterCross_before_iff (hP : ∀ i, P.blackStrands i ≤ 1) {Y N : KLRWObject P}
    {k : Fin (P.numStrands - 1)} (hb : ¬ N.BothRed k)
    (hY : Y.Before (N.strandSeq (adjLeft k)) (N.strandSeq (adjRight k)))
    (x : StrandData V numRed × StrandData V numRed) :
    (Y.Before x.1 x.2 ∧ (N.afterCross k).Before x.2 x.1) ↔
      x = (N.strandSeq (adjLeft k), N.strandSeq (adjRight k)) ∨
        (Y.Before x.1 x.2 ∧ N.Before x.2 x.1) := by
  obtain ⟨d, d'⟩ := x
  by_cases h₁ : (d, d') = (N.strandSeq (adjLeft k), N.strandSeq (adjRight k))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    simp [hY, KLRWObject.afterCross_before hb]
  by_cases h₂ : (d, d') = (N.strandSeq (adjRight k), N.strandSeq (adjLeft k))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    simp only [hY.asymm hP, h₁, false_and, or_false]
  · rw [KLRWObject.before_afterCross_iff hb (by grind) (by grind), or_iff_right h₁]

/-- A crossing of two strands that are in the order of `Y` adds its degree to the degree of the
pairs of strands in different orders. -/
lemma inversionDegree_afterCross (hP : ∀ i, P.blackStrands i ≤ 1) {Y N : KLRWObject P}
    {k : Fin (P.numStrands - 1)} (hb : ¬ N.BothRed k)
    (hY : Y.Before (N.strandSeq (adjLeft k)) (N.strandSeq (adjRight k))) :
    inversionDegree Y (N.afterCross k) =
      crossDegree P (N.strandSeq (adjLeft k)) (N.strandSeq (adjRight k)) +
        inversionDegree Y N := by
  classical
  simp only [inversionDegree, before_and_afterCross_before_iff hP hb hY, Finset.filter_or,
    Finset.filter_eq', Finset.mem_univ, ite_true]
  rw [← Finset.insert_eq, Finset.sum_insert]
  simp [(N.before_adjLeft_adjRight k).asymm hP]

/-- The degree of a reduced word of crossings from `Y` is the sum of the degrees of the crossings
of the pairs of strands that are in different orders at its two ends. -/
theorem strandGenSeqDegree_map_cross (hP : ∀ i, P.blackStrands i ≤ 1) (Y : KLRWObject P)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w) (hc : Y.IsCrossable w) :
    strandGenSeqDegree Y (w.map .cross) =
      inversionDegree Y (strandGenSeqEnd Y (w.map .cross)) := by
  induction w with
  | nil => exact (inversionDegree_self hP Y).symm
  | cons k w ih =>
    rw [List.map_cons, strandGenSeqDegree_cons, ih hw.1 hc.1, strandGenSeqEnd_cons,
      StrandGenOp.apply_cross, inversionDegree_afterCross hP hc.2, StrandGenOp.degree_cross]
    rw [strandSeq_strandGenSeqEnd_map_cross hc.1]
    exact ⟨_, _, hw.2, rfl, rfl⟩

omit [DecidableRel Γ.Adj] in
/-- The diagram without double crossings is the diagram of every reduced word of crossings from
`Y` to `M`. -/
lemma strandMorph_eq_wordMorph (hP : ∀ i, P.blackStrands i = 1) {Y M : KLRWObject P}
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w) (hc : Y.IsCrossable w)
    (hM : strandGenSeqEnd Y (w.map .cross) = M) :
    (strandMorph θ hP Y M : KLRWAlg θ P) = wordMorph θ Y (w.map .cross) := by
  subst hM
  refine congrArg Subtype.val ((sourceEquiv θ hP Y _).injective
    (a₂ := ⟨_, wordMorph_mem_klrwHom θ Y _⟩) ?_)
  rw [sourceEquiv_strandMorph, sourceEquiv_wordMorph θ hP Y _ rfl,
    wordWeight_before_map_cross θ Y hw hc]

/-- **The diagram without double crossings is homogeneous**, of degree the sum of the degrees of
the crossings of the pairs of strands that are in different orders in its two objects. -/
theorem strandMorph_mem_grading (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P) :
    (strandMorph θ hP Y M : KLRWAlg θ P) ∈ KLRWAlg.grading θ P (inversionDegree Y M) := by
  obtain ⟨w, hw, hc, rfl⟩ := exists_isNormalWord_strandGenSeqEnd_eq (fun i => (hP i).le) Y M
  rw [strandMorph_eq_wordMorph θ hP hw.isReducedWord hc rfl,
    ← strandGenSeqDegree_map_cross (fun i => (hP i).le) Y hw.isReducedWord hc]
  exact KLRWAlg.wordMorph_mem_grading θ Y _

end KLRW
