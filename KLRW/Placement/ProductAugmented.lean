/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.AugmentedBlockCone
public import KLRW.Placement.AugmentedBlock
public import KLRW.Placement.ProductChainMap

/-! # Cones and retracts in the second factor of a product of augmented blocks

Let `D₁` be an augmented block in the first of two windows. This file shows how the operations on an
augmented block `D₂` in the second window pass to the product of `D₁` with `D₂`.

* *Cone.* The product of `D₁` with the cone of `φ` is the cone of `1 ⊗ φ`, up to the names of the
  summands. So the first is a resolution if the second is one.
* *Retract.* If `E` is a retract of `K`, then the product with `E` is a retract of the product with
  `K`, and it is a resolution if the product with `K` is one.
* *The class of the lift.* If the product is a resolution, and `D₁` is a resolution next to the
  strands of the second state, then the lift of `D₂` is mapped to the class of the idempotent, in
  the second window next to the state of `D₁`.

## Main statements

* `KLRW.AugmentedBlock.IsResolution.prod_cone`, `KLRW.AugmentedBlock.IsResolution.prod_of_retract`,
  `KLRW.AugmentedBlock.IsResolution.tmul_sum_sub_mem`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory IdempotentSumComplex BiPlacement

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n₁ n₂ n' : ℕ}
variable {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂} {P' : KLRWStructure Γ n'}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

namespace AugmentedBlock

variable {D₁ : AugmentedBlock θ P₁} {β : BiPlacement P₁ P₂ P'}

/-! ## The product with a cone -/

/-- **The product with a cone is a resolution if the cone of the product is one.** -/
theorem IsResolution.prod_cone {R L : AugmentedBlock θ P₂} {φ : ChainMap L.complex R.complex}
    {B : Finset (Fin (P₂.numStrands - 1))}
    (h : (AugmentedBlock.cone (R := D₁.prod R β) (L := D₁.prod L β) (β.prodMap D₁.complex φ)
      (D₁.glued.image (β.fst R.state).crossing ∪
        B.image (β.snd D₁.state).crossing)).IsResolution) :
    (D₁.prod (AugmentedBlock.cone φ B) β).IsResolution := by
  refine h.of_equiv (β.prodConeEquiv D₁.complex φ) (β.deg_prod_cone D₁.complex φ)
    (β.leftIdem_prod_cone D₁.complex φ) (β.leftComponent_prod_cone D₁.complex φ) rfl rfl
    (funext fun a => ?_) (funext fun a => ?_)
  · rcases a with a | a
    · rfl
    · exact map_zero _
  · rcases a with a | a
    · rfl
    · exact map_zero _

/-! ## Retracts -/

/-- A product tuple times the matrix of `1 ⊗ f`. -/
lemma _root_.KLRW.BiPlacement.sum_tmul_mul_leftApp_prodMap
    {M₁ : IdempotentSumComplex (KLRWCat θ P₁)} {M T : IdempotentSumComplex (KLRWCat θ P₂)}
    {x₁ : M₁.ι → KLRWAlg θ P₁}
    (hx₁ : ∀ a, x₁ a * leftIdem M₁ a = x₁ a) (x : M.ι → KLRWAlg θ P₂) (f : ChainMap M T)
    (b : M₁.ι × T.ι) :
    ∑ a : M₁.ι × M.ι, β.tmul θ (x₁ a.1) (x a.2) * leftApp (β.prodMap M₁ f) a b =
      β.tmul θ (x₁ b.1) (∑ a, x a * leftApp f a b.2) := by
  classical
  simp only [leftApp_prodMap, mul_ite, mul_zero]
  rw [sum_prod_ite_eq']
  simp only [tmul_mul_tmul, hx₁, ← map_sum]

/-- The matrix of `1 ⊗ f` times a product tuple. -/
lemma _root_.KLRW.BiPlacement.sum_leftApp_prodMap_mul_tmul
    {M₁ : IdempotentSumComplex (KLRWCat θ P₁)} {M T : IdempotentSumComplex (KLRWCat θ P₂)}
    {x₁ : M₁.ι → KLRWAlg θ P₁} (hx₁ : ∀ a, leftIdem M₁ a * x₁ a = x₁ a) (x : T.ι → KLRWAlg θ P₂)
    (f : ChainMap M T) (a : M₁.ι × M.ι) :
    ∑ b : M₁.ι × T.ι, leftApp (β.prodMap M₁ f) a b * β.tmul θ (x₁ b.1) (x b.2) =
      β.tmul θ (x₁ a.1) (∑ b, leftApp f a.2 b * x b) := by
  classical
  simp only [leftApp_prodMap, ite_mul, zero_mul]
  rw [sum_prod_ite_eq]
  simp only [tmul_mul_tmul, hx₁, ← map_sum]

/-- **The product with a retract is a resolution if the product is one.** Let the complex of `E` be
a retract of that of `K` by the chain maps `f` and `g`, with the same state and glued crossings. Let
the augmentation of `E` be `f` times that of `K`, and let `f` map the lift of `E` to that of `K`, up
to the boundary of `h`. The entries of the augmentation of `D₁` have to absorb the idempotents of
the summands on the left. -/
theorem IsResolution.prod_of_retract {E K : AugmentedBlock θ P₂}
    (hK : (D₁.prod K β).IsResolution)
    (hu₁ : ∀ a, leftIdem D₁.complex a * D₁.augmentation a = D₁.augmentation a)
    (hstate : E.state = K.state) (hglued : E.glued = K.glued)
    {f : ChainMap E.complex K.complex} {g : ChainMap K.complex E.complex}
    (hfg : ∀ a, ∑ b, leftApp f a b * leftApp g b a = leftIdem E.complex a)
    (hfg' : ∀ a c, a ≠ c → ∑ b, leftApp f a b * leftApp g b c = 0)
    (hu : ∀ a, E.augmentation a = ∑ b, leftApp f a b * K.augmentation b)
    {h : K.complex.ι → KLRWAlg θ P₂} (hh : ∀ c, h c * leftIdem K.complex c = h c)
    (hv : ∀ b, K.complex.deg b = 0 →
      ∑ a, E.lift a * leftApp f a b + ∑ c, h c * leftComponent K.complex c b = K.lift b) :
    (D₁.prod E β).IsResolution := by
  classical
  refine hK.of_retract (rank := 0) (hi := 1) (h := fun a => β.tmul θ (D₁.lift a.1) (h a.2))
    (congrArg (β.obj D₁.state) hstate) ?_ (fun _ => one_pos)
    (isBlockRetract_of_chainMap (β.prodMap D₁.complex f) (β.prodMap D₁.complex g)
      (fun _ => one_pos) (β.sum_leftApp_prodMap_mul_self D₁.complex hfg)
      (β.sum_leftApp_prodMap_mul_of_ne D₁.complex hfg')) (fun a => ?_) fun b hb => ?_
  · rw [prod_glued, prod_glued, hglued]
    rfl
  · rw [prod_augmentation, hu]
    exact (β.sum_leftApp_prodMap_mul_tmul hu₁ K.augmentation f a).symm
  · have hD := leftD_eq_zero_of_mem_leftModule_zero D₁.lift_mem
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.1 hb
    refine (congrArg₂ (· + ·) (β.sum_tmul_mul_leftApp_prodMap D₁.lift_mem.1 E.lift f b)
      (β.leftD_prod_tmul D₁.lift_mem.1 hh b)).trans ?_
    rw [hD, h₁, pow_zero, one_smul, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add,
      ← map_add, leftD_apply, hv b.2 h₂]

/-! ## The class of the lift in the second window -/

/-- The augmentation of the lift of a placed block. -/
lemma sum_lift_mul_augmentation_place (D : AugmentedBlock θ P₁) (κ : Placement P₁ P') :
    ∑ a, (D.place κ).lift a * (D.place κ).augmentation a =
      κ.hom θ (∑ a, D.lift a * D.augmentation a) := by
  simp only [map_sum, map_mul]

/-- The augmentation of the lift of a product. -/
lemma sum_lift_mul_augmentation_prod (D₁ : AugmentedBlock θ P₁) (D₂ : AugmentedBlock θ P₂) :
    ∑ a, (D₁.prod D₂ β).lift a * (D₁.prod D₂ β).augmentation a =
      β.tmul θ (∑ a, D₁.lift a * D₁.augmentation a) (∑ b, D₂.lift b * D₂.augmentation b) := by
  simp only [tmul_mul_tmul, map_sum, LinearMap.sum_apply]
  exact Fintype.sum_prod_type_right _

/-- **The class of the lift in the second window.** Let the product of `D₁` and `D₂` be a
resolution, and `D₁` a resolution next to the strands of the state of `D₂`. Then, in the second
window next to the state of `D₁`, the augmentation of the lift of `D₂` is the idempotent of its
state modulo the ideal of the product. -/
theorem IsResolution.tmul_sum_sub_mem {D₂ : AugmentedBlock θ P₂}
    (h : (D₁.prod D₂ β).IsResolution) (h₁ : (D₁.place (β.fst D₂.state)).IsResolution) :
    β.tmul θ (idemMorph θ D₁.state)
      (∑ b, D₂.lift b * D₂.augmentation b - idemMorph θ D₂.state) ∈ (D₁.prod D₂ β).ideal := by
  have h₂ := h.sum_sub_mem
  have h₃ := (cyclotomicIdeal_mono (fun _ _ => gluedBlock_eq_of_subset Finset.subset_union_left) _ :
    (D₁.place (β.fst D₂.state)).ideal ≤ (D₁.prod D₂ β).ideal) h₁.sum_sub_mem
  rw [sum_lift_mul_augmentation_prod, prod_state, ← tmul_idemMorph_idemMorph] at h₂
  rw [sum_lift_mul_augmentation_place, place_state, ← Placement.hom_idemMorph, ← map_sub,
    ← tmul_idemMorph_right] at h₃
  have h₄ := sub_mem h₂ (Ideal.mul_mem_left _
    (β.tmul θ 1 (∑ b, D₂.lift b * D₂.augmentation b)) h₃)
  have hw : (∑ b, D₂.lift b * D₂.augmentation b) * idemMorph θ D₂.state =
      ∑ b, D₂.lift b * D₂.augmentation b := by
    simp only [Finset.sum_mul, mul_assoc, D₂.augmentation_mul_idemMorph]
  rw [tmul_mul_tmul, one_mul, hw] at h₄
  rw [map_sub, LinearMap.sub_apply, sub_sub_sub_cancel_left] at h₄
  rwa [map_sub]

end AugmentedBlock

end KLRW
