/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RetractConeParams
public import KLRW.FreeStrand.BlockCone

/-! # Cones over given blocks: all unit parameters

Let `T` be a cone over augmented blocks that are resolutions of standard modules
(`KLRW.IsBlockCone`), for parameters `θ` that are units. Then `T` is a projective resolution of a
cup module (`KLRW.IsBlockCone.exists_projectiveResolution`). For other parameters `θ'` one does not
have to change the blocks: a rescaling of the generators from `θ` to `θ'` carries the complex `T` to
a resolution over the KLRW algebra with the parameters `θ'`. On an acyclic graph there is a
rescaling from the parameters `1` to every family of units
(`KLRW.KLRWRescaling.exists_isCompatible_one`).
Together with the base change of a cone over blocks (`KLRW.IsBlockCone.map_baseChange`) this gives
the statement over every ring to which the coefficients of the blocks map.

## Main statements

* `KLRW.IsBlockCone.exists_projectiveResolution_rescale`: the rescaled complex of a cone over blocks
  is a projective resolution.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S : Type u'} [CommRing S] {θ θ' : KLRWParams S Γ}
variable {P : KLRWStructure Γ 2} {κ : Type*} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {D : κ → AugmentedBlock θ P} {emb : ∀ k, (D k).complex.ι → T.ι}

/-- **Rescaling the resolution of a cone over given blocks.** Under the hypotheses of
`KLRW.IsBlockCone.exists_projectiveResolution`, the image of `T` under a rescaling with inverse
scalars from `θ` to `θ'` is a projective resolution of the cup module of the state of `D k₀` over
the KLRW algebra with the parameters `θ'`. -/
theorem IsBlockCone.exists_projectiveResolution_rescale (hT : IsBlockCone T D emb)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hN : IsNamedFamily fun k => (D k).state)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    (hw : P.weight = 0) {k₀ : κ} (h₀ : ∀ l, (D l).state.lastBlockLength = 0 → l = k₀)
    {ρ ρ' : KLRWRescaling S Γ} (hρ : ρ.IsCompatible θ θ') (hinv : ρ.IsInverse ρ') :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P) (Submodule.span (KLRWAlg θ' P)
        {(Submodule.Quotient.mk (idemMorph θ' (D k₀).state) :
          KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
      R.complex = leftChainComplex (T.map (KLRWCat.rescale hρ)) := by
  have := Finite.of_equiv _ hN.repEquiv.symm
  obtain ⟨rank, lo, hi, h⟩ := hT.exists_isAugmentedCone hr ht hu hN.isBlockMinuscule hB hD
  exact h.exists_projectiveResolution_rescale hN hw hr ht hu h₀ hρ hinv

end KLRW
