/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.OfList
public import KLRW.Placement.StrandTower

/-! # Example: a tower with one step

The smallest example of `KLRW/Placement/StrandTower.lean`, in type `A₂` (the vertices `0` and `1` of
`SimpleGraph.pathGraph 2` are the colours `1` and `2`): the red strand `red₁` with the label `ω₁`,
to which the black strand `1` is added. The complex of the step has the two summands `A e` of the
states `red₁ 1` (degree zero) and `1 red₁` (degree one), and its differential is the crossing. By
the theorem on towers it is a resolution of the module of the state `red₁ 1`, next to all fixed
strands. In particular the definition of a step can be satisfied.

## Main definitions

* `KLRW.AugmentedBlock.singleMap`: the chain map between two placed summands given by one element.
* `KLRW.Placement.Examples.stepR1`: the step that adds the strand `1` to `red₁`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory IdempotentSumComplex

/-! ## Chain maps between single summands -/

section SingleMap

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n n' : ℕ}
variable {P : KLRWStructure Γ n} {P' : KLRWStructure Γ n'}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-- The chain map between two placements of `single θ Y` that is given by an element `x` of the KLRW
algebra. On left modules it is the right multiplication by `x`. -/
noncomputable def AugmentedBlock.singleMap {Y : KLRWObject P} {κ κ' : Placement P P'}
    {x : KLRWAlg θ P'} (hx : x ∈ klrwHom θ (κ'.obj Y) (κ.obj Y)) :
    ChainMap ((single θ Y).place κ).complex ((single θ Y).place κ').complex where
  app _ _ := ⟨(KLRWAlg.flip θ x).unop, KLRWAlg.unop_flip_mem_klrwHom θ hx⟩
  app_eq_zero _ _ h := absurd rfl h
  idem_comp_app _ _ :=
    (congrArg (· ≫ _) ((κ.functor θ).map_id _)).trans (Category.id_comp _)
  app_comp_idem _ _ :=
    (congrArg (_ ≫ ·) ((κ'.functor θ).map_id _)).trans (Category.comp_id _)
  sum_app_comp_d _ _ :=
    (Finset.sum_eq_zero fun _ _ => (congrArg (_ ≫ ·) ((κ'.functor θ).map_zero _ _)).trans
      Limits.comp_zero).trans (Finset.sum_eq_zero fun _ _ =>
        (congrArg (· ≫ _) ((κ.functor θ).map_zero _ _)).trans Limits.zero_comp).symm

/-- The matrix of the chain map given by `x` has the entry `x`. -/
@[simp] lemma AugmentedBlock.leftApp_singleMap {Y : KLRWObject P} {κ κ' : Placement P P'}
    {x : KLRWAlg θ P'} (hx : x ∈ klrwHom θ (κ'.obj Y) (κ.obj Y))
    (a : ((single θ Y).place κ).complex.ι) (b : ((single θ Y).place κ').complex.ι) :
    leftApp (singleMap hx) a b = x :=
  KLRWAlg.unop_flip_unop_flip θ x

end SingleMap

namespace Placement.Examples

open SimpleGraph

/-- One red strand with the label `ω₁`. -/
def structureR : KLRWStructure (pathGraph 2) 1 where
  blackStrands := 0
  redStrands := ![fundamentalWeight _ 0]

/-- One red strand with the label `ω₁` and one black strand `1`. -/
def structureR1 : KLRWStructure (pathGraph 2) 1 where
  blackStrands := simpleRoot _ 0
  redStrands := ![fundamentalWeight _ 0]

/-- The state `red₁`. -/
def stateR : KLRWObject structureR := .ofList [.red 0] (by decide +kernel)

/-- The window to the left of the strand `1`. -/
def windowR1 : Placement structureR structureR1 :=
  .ofList [] [.black 0] id (fun _ => rfl) (by decide +kernel) (by decide +kernel)

/-- The window to the right of the strand `1`. -/
def window1R : Placement structureR structureR1 :=
  .ofList [.black 0] [] id (fun _ => rfl) (by decide +kernel) (by decide +kernel)

/-- The crossing of the two strands. -/
def crossingR1 : Fin (structureR1.numStrands - 1) := ⟨0, by decide +kernel⟩

/-- The state `red₁ 1` is a minuscule word. -/
lemma isGluedMinuscule_windowR1 : (windowR1.obj stateR).IsGluedMinuscule {crossingR1} := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- The state `1 red₁` is the state `red₁ 1` with the last strand moved to the left. -/
lemma window1R_obj : window1R.obj stateR = (windowR1.obj stateR).pullLeft
    (adjLeft (lastBlockFirst {crossingR1} (Finset.singleton_nonempty _)))
    (adjRight (Finset.max' {crossingR1} (Finset.singleton_nonempty _))) := by
  decide +kernel

lemma lastBlockFirst_crossingR1 :
    lastBlockFirst {crossingR1} (Finset.singleton_nonempty _) = crossingR1 :=
  Finset.mem_singleton.1 (mem_of_lastBlockFirst_le _ le_rfl (lastBlockFirst_le_max' _))

variable {S : Type*} [CommRing S] (θ : KLRWParams S (pathGraph 2))

/-- The diagram in which the black strand moves from the right to the left of the red strand. -/
lemma pullLeftMorph_windowR1_mem :
    pullLeftMorph θ (windowR1.obj stateR)
        (adjLeft (lastBlockFirst {crossingR1} (Finset.singleton_nonempty _)))
        (adjRight (Finset.max' {crossingR1} (Finset.singleton_nonempty _))) ∈
      klrwHom θ (windowR1.obj stateR) (window1R.obj stateR) := by
  rw [window1R_obj]
  exact pullLeftMorph_mem_klrwHom θ _ _ _

/-- **The step that adds the strand `1` to the red strand.** The chain map is the crossing of the
two strands. -/
noncomputable def stepR1 : AugmentedBlock.StrandStep (.single θ stateR)
    (.cone (AugmentedBlock.singleMap (pullLeftMorph_windowR1_mem θ)) {crossingR1}) :=
  .ofCone (AugmentedBlock.isMinusculeResolution_single stateR).leftIdem_mul_augmentation windowR1
    window1R _ isGluedMinuscule_windowR1 (Finset.singleton_nonempty _) window1R_obj
    (by simp) ((congrArg _ lastBlockFirst_crossingR1).trans (Finset.erase_singleton _)).symm
    fun c b _ _ => by
      have h := pullLeftMorph_windowR1_mem θ
      change _ = window1R.hom θ (idemMorph θ stateR) * _ * windowR1.hom θ (idemMorph θ stateR)
      rw [AugmentedBlock.leftApp_singleMap, hom_idemMorph, hom_idemMorph]
      exact ((congrArg (· * _) (idemMorph_mul_of_mem _ h)).trans (mul_idemMorph_of_mem _ h)).symm

/-- The complex with the summands `red₁ 1` and `1 red₁` is a resolution, next to all fixed
strands. -/
example (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    (AugmentedBlock.cone (AugmentedBlock.singleMap (pullLeftMorph_windowR1_mem θ))
      {crossingR1}).IsUniversalResolution :=
  (((AugmentedBlock.IsStrandTower.single stateR).step (stepR1 θ)).isMinusculeResolution
    hr ht hu).isUniversalResolution

end Placement.Examples

end KLRW
