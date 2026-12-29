/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip
public import KLRW.Grading.TotalGrading

/-! # The reflection preserves the total degree

This file is the companion of `KLRW/Grading/Flip.lean` for the gradings of
`KLRW/Grading/TotalGrading.lean`, in which the parameters may have a degree: the anti-involution
`KLRW.KLRWAlg.flip` of the KLRW algebra maps the elements of total degree `n` to elements of total
degree `n` (`KLRW.KLRWAlg.unop_flip_mem_totalGrading`). The parameters need not be homogeneous.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {P : KLRWStructure Γ numRed} (w : GeneratorWeights V)

/-- A move has the same degree at its target as at its source. -/
lemma GeneratorWeights.moveDegree_apply (M : KLRWObject P) (op : StrandGenOp P) :
    w.moveDegree (op.apply M) op = w.moveDegree M op := by
  cases op with
  | dot p => rfl
  | cross k =>
    rw [StrandGenOp.apply_cross]
    simp only [moveDegree_cross, KLRWObject.afterCross_strandSeq_apply, adjSwap_adjLeft,
      adjSwap_adjRight]
    split_ifs
    exacts [rfl, w.crossDegree_comm _ _ _]
  | idem => rfl

/-- A reflected generator has the degree of the generator. -/
lemma GeneratorWeights.generatorDegree_flip (g : StrandGenerator P) :
    w.generatorDegree g.flip = w.generatorDegree g :=
  w.moveDegree_apply g.domain g.op

variable {S τ : Type*} [CommRing S] [SetLike τ S] {ℛ : ℤ → τ} [SetLike.GradedMonoid ℛ]
  {θ : KLRWParams S Γ} {w}

open FreeAlgebra (ι)

/-- The reflection of a product of generators has the sum of their degrees. -/
lemma KLRWFreeAlg.unop_flip_prod_map_ι_mem_totalGrading (l : List (StrandGenerator P)) :
    (KLRWFreeAlg.flip θ (l.map (ι S)).prod).unop ∈
      KLRWAlg.totalGrading ℛ w θ P (l.map w.generatorDegree).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one, MulOpposite.unop_one, List.sum_nil]
    exact SetLike.GradedOne.one_mem
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, MulOpposite.unop_mul,
      flip_ι, MulOpposite.unop_op]
    rw [add_comm]
    exact SetLike.GradedMul.mul_mem ih (w.generatorDegree_flip g ▸
      KLRWAlg.mk'_mem_totalGrading (ι_mem_totalHomogeneousFree g.flip))

/-- **The reflection preserves the total degree.** -/
theorem KLRWAlg.unop_flip_mem_totalGrading {n : ℤ} {a : KLRWAlg θ P}
    (ha : a ∈ totalGrading ℛ w θ P n) : (KLRWAlg.flip θ a).unop ∈ totalGrading ℛ w θ P n := by
  obtain ⟨x, hx, rfl⟩ := ha
  change (KLRWFreeAlg.flip θ x).unop ∈ _
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, c, hc, l, rfl, rfl⟩ := hx
    rw [map_smul, MulOpposite.unop_smul]
    exact smul_mem_totalGrading hc (KLRWFreeAlg.unop_flip_prod_map_ι_mem_totalGrading l)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | neg x _ hx => simpa using hx

end KLRW
