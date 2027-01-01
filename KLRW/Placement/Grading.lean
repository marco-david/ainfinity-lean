/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Basic
public import KLRW.Placement.TensorProduct

/-! # The placing map preserves the grading

The degree of a crossing depends only on the two strands that cross, and on the label of a red
strand. So the placing map `KLRW.Placement.hom` (`KLRW/Placement/Hom.lean`) preserves the
`q`-grading of the KLRW algebras (`KLRW/Grading/Basic.lean`), and the degree of a product of
diagrams in two windows (`KLRW/Placement/TensorProduct.lean`) is the sum of the degrees.

## Main statements

* `KLRW.Placement.degree_op`: a placed move has the degree of the move.
* `KLRW.Placement.hom_mem_grading`: the placing map has degree `0`.
* `KLRW.BiPlacement.tmul_mem_grading`: the product of diagrams in two windows adds the degrees.
-/

@[expose] public section

namespace KLRW.Placement

open FreeAlgebra

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {n n' : ℕ} {P : KLRWStructure Γ n} {P' : KLRWStructure Γ n'} (κ : Placement P P')

/-- The degree of a crossing in the window is the degree of the crossing of `P`. -/
lemma crossDegree_mapRed (d d' : StrandData V n) :
    crossDegree P' (d.mapRed κ.redMap) (d'.mapRed κ.redMap) = crossDegree P d d' := by
  cases d <;> cases d' <;> simp [crossDegree, κ.redStrands_redMap]

/-- A placed move has the degree of the move. -/
@[simp] lemma degree_op (X : KLRWObject P) (a : StrandGenOp P) :
    (κ.op a).degree (κ.obj X) = a.degree X := by
  cases a with
  | cross k =>
    rw [op_cross, StrandGenOp.degree_cross, ← pos_adjLeft, ← pos_adjRight, strandSeq_obj_pos,
      strandSeq_obj_pos, crossDegree_mapRed, StrandGenOp.degree_cross]
  | _ => rfl

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-- The homomorphism on the free algebra maps a homogeneous element to a homogeneous element of the
same degree. -/
lemma freeHom_mem_grading {m : ℤ} {x : KLRWFreeAlg S P}
    (hx : x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree m) :
    κ.freeHom θ x ∈ KLRWAlg.grading θ P' m := by
  refine map_mem_of_forall_prod_mem (κ.freeHom θ).toLinearMap (fun l hl => ?_) hx
  rw [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, ← hl]
  refine SetLike.list_prod_map_mem_graded l _ _ fun g _ => ?_
  simpa [StrandGenerator.degree] using KLRWAlg.wordMorph_mem_grading θ (κ.obj g.domain) [κ.op g.op]

/-- **The placing map preserves the degree.** -/
theorem hom_mem_grading {m : ℤ} {a : KLRWAlg θ P} (ha : a ∈ KLRWAlg.grading θ P m) :
    κ.hom θ a ∈ KLRWAlg.grading θ P' m := by
  obtain ⟨x, hx, rfl⟩ := KLRWAlg.mem_grading_iff.1 ha
  have h : κ.idem θ ∈ KLRWAlg.grading θ P' 0 :=
    Submodule.sum_mem _ fun X _ => KLRWAlg.idemMorph_mem_grading θ (κ.obj X)
  exact zero_add m ▸ SetLike.GradedMul.mul_mem h (κ.freeHom_mem_grading hx)

end KLRW.Placement

/-- **The degree of a product of diagrams in two windows** is the sum of the degrees. -/
theorem KLRW.BiPlacement.tmul_mem_grading {V : Type*} [DecidableEq V] [Fintype V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {n₁ n₂ n' : ℕ} {P₁ : KLRWStructure Γ n₁}
    {P₂ : KLRWStructure Γ n₂} {P' : KLRWStructure Γ n'} (β : BiPlacement P₁ P₂ P')
    {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {m₁ m₂ : ℤ} {x : KLRWAlg θ P₁}
    {y : KLRWAlg θ P₂} (hx : x ∈ KLRWAlg.grading θ P₁ m₁) (hy : y ∈ KLRWAlg.grading θ P₂ m₂) :
    β.tmul θ x y ∈ KLRWAlg.grading θ P' (m₁ + m₂) :=
  SetLike.GradedMul.mul_mem (Submodule.sum_mem _ fun X₂ _ => (β.fst X₂).hom_mem_grading hx)
    (Submodule.sum_mem _ fun X₁ _ => (β.snd X₁).hom_mem_grading hy)
