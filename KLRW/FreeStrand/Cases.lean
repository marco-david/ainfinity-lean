/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.ProjectiveDimension
public import KLRW.Standard.Cases

/-! # The cup modules of `E₆` and `E₇` have finite projective dimension

The theorem `KLRW.KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph` holds for
every structure with two red strands and weight zero. This file states it for the cup states of `E₆`
with `ω₁` and of `E₇` with `ω₇`: the cup module `A e_X / A f A e_X` has a finite projective
resolution, over every commutative ring and for all parameters that are units. Nothing here is a
compiled evaluation, and nothing is read from a data file: the only computations are the weight and
the number of strands of the structure, which the kernel evaluates.

The statements give a bound for the length of a projective resolution. They do not give a
resolution, and the bound is not sharp.

## Main statements

* `KLRW.Certificate.E6Omega1Presentation.hasProjectiveDimensionLT_span_mk_idemMorph_cupObject`: the
  cup module of `E₆` with `ω₁` has projective dimension less than `36`.
* `KLRW.Certificate.E7Omega7.hasProjectiveDimensionLT_span_mk_idemMorph_cupObject`: the cup module
  of `E₇` with `ω₇` has projective dimension less than `58`.
-/

public section

namespace KLRW.Certificate

open CategoryTheory

variable {S : Type*} [CommRing S]

namespace E6Omega1Presentation

/-- The cup state of `E₆` with `ω₁` has `18` strands. -/
theorem numStrands_structureE6 : structureE6.numStrands = 18 := by decide +kernel

/-- **The cup module of `E₆` with `ω₁` has finite projective dimension**: over every commutative
ring and for all parameters that are units, the module `A e_X / A f A e_X` of the cup state `X` has
projective dimension less than `36`, twice the number of strands. -/
theorem hasProjectiveDimensionLT_span_mk_idemMorph_cupObject {θ : KLRWParams S (dynkinE 6)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRWAlg θ structureE6)
      (Submodule.span (KLRWAlg θ structureE6) {(Submodule.Quotient.mk (idemMorph θ cupObject) :
        KLRWAlg θ structureE6 ⧸ (TwoSidedIdeal.span {violatedIdem θ structureE6}).asIdeal)}))
      36 := by
  have := isMinuscule_cupObject.isBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph
    hr ht hu weight_structureE6
  exact hasProjectiveDimensionLT_of_ge _ (2 * structureE6.numStrands) _
    (by rw [numStrands_structureE6])

end E6Omega1Presentation

namespace E7Omega7

/-- The cup state of `E₇` with `ω₇` has `29` strands. -/
theorem numStrands_structureE7 : structureE7.numStrands = 29 := by decide +kernel

/-- **The cup module of `E₇` with `ω₇` has finite projective dimension**: over every commutative
ring and for all parameters that are units, the module `A e_X / A f A e_X` of the cup state `X` has
projective dimension less than `58`, twice the number of strands. -/
theorem hasProjectiveDimensionLT_span_mk_idemMorph_cupObject {θ : KLRWParams S (dynkinE 7)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRWAlg θ structureE7)
      (Submodule.span (KLRWAlg θ structureE7) {(Submodule.Quotient.mk (idemMorph θ cupObject) :
        KLRWAlg θ structureE7 ⧸ (TwoSidedIdeal.span {violatedIdem θ structureE7}).asIdeal)}))
      58 := by
  have := isMinuscule_cupObject.isBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph
    hr ht hu weight_structureE7
  exact hasProjectiveDimensionLT_of_ge _ (2 * structureE7.numStrands) _
    (by rw [numStrands_structureE7])

end E7Omega7

end KLRW.Certificate
