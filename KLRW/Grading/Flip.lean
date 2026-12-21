/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip
public import KLRW.Grading.Basic

/-! # The reflection of the KLRW algebra preserves the `q`-grading

The anti-involution `KLRW.KLRWAlg.flip` reflects diagrams in a horizontal line. A reflected
generator is the same move, started where the generator ends; it crosses the same two strands in
the other order, and the degree of a crossing does not depend on the order of its strands
(`KLRW.crossDegree_comm`). So the reflection preserves the degree of every generator, and hence
the `q`-grading of the KLRW algebra.

This is what makes the projective left modules of a complex of the KLRW category graded: they are
built from the reflections of the idempotents and of the components of the differential
(`KLRW/Exactness/LeftModule.lean`).

## Main results

* `KLRW.StrandGenerator.degree_flip`: a reflected generator has the degree of the generator.
* `KLRW.KLRWAlg.unop_flip_mem_grading`: the reflection of an element of degree `n` has degree
  `n`.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {S : Type*} [CommRing S] {P : KLRWStructure Γ numRed}

/-- A move has the same degree at the object it starts from and at the object it leads to. -/
@[simp]
lemma StrandGenOp.degree_apply (M : KLRWObject P) (op : StrandGenOp P) :
    op.degree (op.apply M) = op.degree M := by
  cases op with
  | dot p => rfl
  | cross k => exact StrandGenOp.degree_cross_afterCross_self M k
  | idem => rfl

/-- A reflected generator has the degree of the generator. -/
@[simp]
lemma StrandGenerator.degree_flip (g : StrandGenerator P) : g.flip.degree = g.degree :=
  StrandGenOp.degree_apply g.domain g.op

namespace KLRWFreeAlg

variable (θ : KLRWParams S Γ)

/-- The reflection of a product of generators is homogeneous of the sum of their degrees. -/
lemma unop_flip_prod_map_ι_mem_grading (l : List (StrandGenerator P)) :
    (KLRWFreeAlg.flip θ (l.map (ι S)).prod).unop ∈
      KLRWAlg.grading θ P (l.map StrandGenerator.degree).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, MulOpposite.unop_one, List.sum_nil]
    exact SetLike.GradedOne.one_mem
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, MulOpposite.unop_mul,
      flip_ι, MulOpposite.unop_op]
    rw [add_comm]
    exact SetLike.GradedMul.mul_mem ih
      (g.degree_flip ▸ KLRWAlg.mk'_mem_grading (ι_mem_weightedHomogeneousSubmodule g.flip))

variable {θ}

/-- The reflection of a homogeneous element of the free algebra is homogeneous of the same
degree in the KLRW algebra. -/
theorem unop_flip_mem_grading {n : ℤ} {x : KLRWFreeAlg S P}
    (hx : x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n) :
    (KLRWFreeAlg.flip θ x).unop ∈ KLRWAlg.grading θ P n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, rfl, rfl⟩ := hy
    exact unop_flip_prod_map_ι_mem_grading θ l
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, MulOpposite.unop_add]
    exact add_mem hy hz
  | smul c y _ hy =>
    rw [map_smul, MulOpposite.unop_smul]
    exact Submodule.smul_mem _ c hy

end KLRWFreeAlg

namespace KLRWAlg

variable {θ : KLRWParams S Γ}

/-- **The reflection preserves the `q`-grading.** The reflection of an element of degree `n` of
the KLRW algebra has degree `n`. -/
theorem unop_flip_mem_grading {n : ℤ} {a : KLRWAlg θ P} (ha : a ∈ grading θ P n) :
    (KLRWAlg.flip θ a).unop ∈ grading θ P n := by
  obtain ⟨x, hx, rfl⟩ := mem_grading_iff.1 ha
  exact KLRWFreeAlg.unop_flip_mem_grading hx

end KLRWAlg

end KLRW
