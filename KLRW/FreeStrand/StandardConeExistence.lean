/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.AugmentedConeExistence

/-! # The iterated cone of resolutions of the standard modules exists

Let `P` have two red strands and weight zero, and let the parameters `t` and `u` be units. Let `T`
be a complex whose summands are divided into blocks that are resolutions of the standard modules,
without components between different blocks, such that the block of the class `i` has one summand
`v i` of lowest degree, the module `A e_i`. Then there are components between the blocks for which
the complex is an iterated cone along the complex of standard modules (`KLRW.IsStandardCone`).

This is the case of `KLRW/FreeStrand/AugmentedConeExistence.lean` where the augmentation of the
block of `i` has the single entry `e_i` at the summand `v i`.

## Main statements

* `KLRW.IsStandardDecomposition.exists_isStandardCone`: the components between the blocks exist.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}
variable [LinearOrder V] {P : KLRWStructure Γ 2} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {rank : T.ι → ℕ} {lo hi : BlockRep P → ℕ} {v : BlockRep P → T.ι}

open Classical in
/-- **The iterated cone exists.** Let `P` have two red strands and weight zero, and let the
parameters `t` and `u` be units. Suppose that the blocks of `T` are resolutions of the standard
modules, and that `T` has no components between different blocks. Then there is a differential that
agrees with the one of `T` inside the blocks, for which the complex is an iterated cone along the
complex of standard modules. By `KLRW.IsStandardCone.projectiveResolution`, it gives a projective
resolution of the cup modules. -/
theorem IsStandardDecomposition.exists_isStandardCone
    (hD : IsStandardDecomposition T rank lo hi v) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hT : IsTriangular T rank)
    (hres : ∀ i, IsResolutionOn T rank (lo i) (hi i) i.1.lastBlockLength
      (Submodule.comap (LinearMap.proj (v i)) (standardIdeal θ i.1)))
    (h0 : ∀ i j, i ≠ j → ∀ a b, lo i ≤ rank a → rank a < hi i → lo j ≤ rank b → rank b < hi j →
      leftComponent T a b = 0) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ i a b, lo i ≤ rank a → rank a < hi i → lo i ≤ rank b → rank b < hi i →
        c a b = leftComponent T a b) ∧
      IsStandardCone (KLRW.withLeftComponents T c hc) rank lo hi v := by
  have hA := isAugmentedDecomposition_single hD.rank_mem hD.deg_eq hD.leftIdem_eq
    hD.exists_mem hD.disjoint hD.hi_le_lo hT (fun i j h _ => h0 i j h) hres
  have hx (i : BlockRep P) : Pi.single (v i) (idemMorph θ i.1) ∈
      leftModuleOn T rank (lo i) (hi i) i.1.lastBlockLength :=
    hD.single_mem_leftModuleOn i
  obtain ⟨c, hc, hcT, hcF, htri⟩ := hA.exists_isLeftDifferential_of_isLeadingMatrix hw ht hu
    (hA.isLeadingMatrix hx hD.leftIdem_mul_single fun i => by
      rw [sum_mul_single, Pi.single_eq_same, (isIdempotentElem_idemMorph i.1).eq, sub_self]
      exact zero_mem _) h0
  refine ⟨c, hc, fun i => hcT i i rfl, hD.withLeftComponents hc, htri, fun i =>
    (isResolutionOn_withLeftComponents_iff hc (hcT i i rfl)).2 (hres i),
    fun i j h hij a b h₁ h₂ h₃ h₄ => ?_, fun i j h => ?_⟩
  · rw [leftComponent_withLeftComponents, hcT i j hij a b h₁ h₂ h₃ h₄, h0 i j h a b h₁ h₂ h₃ h₄]
  · rw [leftComponent_withLeftComponents, hcF i j h _ _ (hD.rank_mem i).1 (hD.rank_mem i).2
      (hD.deg_eq i) (hD.rank_mem j).1 (hD.rank_mem j).2, hA.leadingMatrix_apply hx h (hD.rank_mem i)
      (hD.rank_mem j), Pi.single_eq_same, Pi.single_eq_same, idemMorph_mul_of_mem _
      (moveElt_mem_klrwHom θ _ _), mul_idemMorph_of_mem _ (moveElt_mem_klrwHom θ _ _)]

end KLRW
