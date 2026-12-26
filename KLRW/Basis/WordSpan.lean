/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations

/-! # The words span the KLRW algebra

Every element of the KLRW algebra is a combination of words of crossings and dots, each started at
an object.

## Main results

* `KLRW.span_wordMorph_eq_top`: the words span the KLRW algebra.
* `KLRW.mul_idemMorph_of_mem_span_wordMorph`: a combination of words started at `Y` is fixed by the
  idempotent of `Y` on the right.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-- The span of the words is closed under multiplication: a product of two words is `0` or a
word. -/
lemma mul_mem_span_wordMorph {x y : KLRWAlg θ P}
    (hx : x ∈ Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops})
    (hy : y ∈ Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops}) :
    x * y ∈ Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops} := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨N, ops₁, rfl⟩, _, ⟨M, ops₂, rfl⟩, rfl⟩
  change wordMorph θ N ops₁ * wordMorph θ M ops₂ ∈ _
  by_cases hM : strandGenSeqEnd M ops₂ = N
  · rw [wordMorph_mul_wordMorph θ M N hM]
    exact Submodule.subset_span ⟨M, _, rfl⟩
  · rw [wordMorph_mul_wordMorph_of_ne θ M N hM]
    exact zero_mem _

/-- The image of every element of the free algebra is a combination of words. -/
lemma mk'_mem_span_wordMorph (x : KLRWFreeAlg S P) :
    (klrwRel θ P).mk' x ∈ Submodule.span S
      {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)), z = wordMorph θ M ops} := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, klrwRel_mk'_smul, map_one,
      ← (completeOrthogonalIdempotents_idemMorph (θ := θ)).complete]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun M _ => Submodule.subset_span ⟨M, [], (wordMorph_nil θ M).symm⟩)
  | grade1 g =>
    refine Submodule.subset_span ⟨g.domain, [g.op], ?_⟩
    rw [wordMorph, strandGenSeq, strandGenSeq, map_mul]
    exact (generator_mul_idemMorph g).symm
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem_span_wordMorph θ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- **The words span the KLRW algebra.** -/
theorem span_wordMorph_eq_top :
    Submodule.span S {z | ∃ (M : KLRWObject P) (ops : List (StrandGenOp P)),
      z = wordMorph θ M ops} = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨x, rfl⟩ := (klrwRel θ P).mk'_surjective x
  exact mk'_mem_span_wordMorph θ x

variable {θ} in
/-- A combination of words started at `Y` starts at `Y`. -/
lemma mul_idemMorph_of_mem_span_wordMorph {Y : KLRWObject P} {g : KLRWAlg θ P}
    (hg : g ∈ Submodule.span S (Set.range (wordMorph θ Y))) : g * idemMorph θ Y = g := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight S (idemMorph θ Y)) (g := .id) ?_ hg
  rintro _ ⟨ops, rfl⟩
  exact wordMorph_mul_idemMorph θ Y ops

end KLRW
