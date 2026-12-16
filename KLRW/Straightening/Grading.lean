/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Basic
public import KLRW.Straightening.Interpretation

/-! # Raw degrees and the grading of the KLRW algebra

The raw model of `KLRW.Straightening.RawWord` has a syntactic `q`-degree: `RawWord.degree` (the
sum of the degrees of the generators, each at the state where it is applied) and the test
`RawElt.IsHomogeneous`. This file shows that they compute the `q`-grading of the KLRW algebra
`KLRW.KLRWAlg.grading`.

## Main statements

* `KLRW.Straightening.gensDegree_toList`: raw generators that name the moves `ops`, started at
  the object `M`, have the degree `strandGenSeqDegree M ops` of the word of these moves.
* `KLRW.Straightening.RawWord.interp_mem_grading`: a raw word is homogeneous of its raw degree.
* `KLRW.Straightening.RawElt.interp_mem_grading`: a raw element that passes the test
  `RawElt.IsHomogeneous P d` is homogeneous of degree `d`.

No validity hypothesis is needed: a raw word that is not interpretable is `0`, which lies in
every degree.
-/

@[expose] public section

namespace KLRW.Straightening

open KLRWObject KLRWAlg

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## Degrees of raw generators at an object -/

/-- At an object, the raw degree of a raw generator is the degree of the move it names. -/
lemma RawGen.degree_toList (M : KLRWObject P) {g : RawGen} {op : StrandGenOp P}
    (h : g.toOp? P = some op) : g.degree P M.toList = op.degree M := by
  cases g with
  | dot p =>
    obtain ⟨q, -, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 h
    rfl
  | cross k =>
    obtain ⟨l, rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 h
    simp only [RawGen.degree, atCross_toList, StrandGenOp.degree_cross]

/-- **Raw degrees are degrees.** Raw generators that name the moves `ops`, started at the object
`M`, have the degree of the word of these moves. -/
theorem gensDegree_toList (M : KLRWObject P) {gens : List RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P gens = some ops) : gensDegree P M.toList gens = strandGenSeqDegree M ops := by
  induction gens generalizing ops with
  | nil =>
    cases h
    rfl
  | cons g gs ih =>
    obtain ⟨op, os, hg, hgs, rfl⟩ := toOps?_cons_eq_some_iff.1 h
    rw [gensDegree, strandGenSeqDegree_cons, ih hgs, endState_toList M hgs,
      RawGen.degree_toList _ hg, add_comm]

/-! ## Homogeneity of interpretations -/

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-- Raw generators started at the object `M` are homogeneous of their raw degree. -/
lemma interpGens_mem_grading (M : KLRWObject P) (gens : List RawGen) :
    interpGens θ M gens ∈ grading θ P (gensDegree P M.toList gens) := by
  cases h : toOps? P gens with
  | none =>
    rw [interpGens_of_toOps?_eq_none θ h]
    exact zero_mem _
  | some ops =>
    rw [interpGens_of_toOps?_eq_some θ h, gensDegree_toList M h]
    exact wordMorph_mem_grading θ M ops

/-- A raw word is homogeneous of its raw degree. -/
theorem RawWord.interp_mem_grading (w : RawWord V numRed) :
    RawWord.interp θ P w ∈ grading θ P (w.degree P) := by
  by_cases hex : ∃ M : KLRWObject P, M.toList = w.src
  · obtain ⟨M, hM⟩ := hex
    rw [RawWord.interp_of_src_eq θ hM.symm, RawWord.degree, ← hM]
    exact interpGens_mem_grading θ M w.gens
  · rw [RawWord.interp_of_forall_ne θ fun M hM => hex ⟨M, hM⟩]
    exact zero_mem _

/-- **The raw homogeneity test is sound.** A raw element all of whose words have raw degree `d`
is homogeneous of degree `d` in the KLRW algebra. -/
theorem RawElt.interp_mem_grading {x : RawElt S V numRed} {d : ℤ}
    (h : RawElt.IsHomogeneous P d x = true) : RawElt.interp θ P x ∈ grading θ P d := by
  induction x with
  | nil => exact zero_mem _
  | cons t x ih =>
    simp only [RawElt.IsHomogeneous, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [RawElt.interp_cons]
    exact add_mem (Submodule.smul_mem _ _ (h.1 ▸ RawWord.interp_mem_grading θ t.2)) (ih h.2)

end KLRW.Straightening
