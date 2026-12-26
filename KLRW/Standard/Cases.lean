/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Sl4Omega2
public import KLRW.Minuscule.TypeE
public import KLRW.Standard.Exact

/-! # The complex of standard modules for `𝔰𝔩₄`, `E₆` and `E₇`

The theorem `KLRW.standardComplex_exact` holds for every structure with two red strands and weight
zero. This file states it for three structures of cup states: `𝔰𝔩₄` with `ω₂`, where the label `2`
occurs twice, `E₆` with `ω₁` and `E₇` with `ω₇`. In each case the complex of standard modules is a
resolution of the cup modules, over every commutative ring and for all parameters that are units.
Nothing here is a compiled evaluation, and nothing is read from a data file: the only computation is
the weight of the structure, which the kernel evaluates.

The modules of the complex are standard modules, not projective modules. The minuscule states of
a structure form one far class (`KLRW.KLRWObject.IsMinuscule.isFarReachable` in
`KLRW/Minuscule/FarUnique.lean`), and the summands of the target at the other indices are zero
(`KLRW.mk_idemMorph_eq_zero_of_lastBlockLength_pos` in `KLRW/Standard/GradedExact.lean`). So the
complex resolves one cup module, `A e_X / A f A e_X` for a minuscule state `X`. In type `E`, `X`
is the cup state up to far crossings
(`existsUnique_blockRep_cupObject`); for `𝔰𝔩₄` this file does not single out a cup state.

## Main statements

* `KLRW.Certificate.Sl4Omega2.standardComplex_exact_structureA3`: the case `𝔰𝔩₄`, `ω₂`.
* `KLRW.Certificate.E6Omega1Presentation.standardComplex_exact_structureE6`: the case `E₆`, `ω₁`.
* `KLRW.Certificate.E7Omega7.standardComplex_exact_structureE7`: the case `E₇`, `ω₇`.
-/

@[expose] public section

namespace KLRW.Certificate

variable {S : Type*} [CommRing S]

namespace Sl4Omega2

/-- The structure of the cup state of `𝔰𝔩₄` with `ω₂` has weight zero. -/
theorem weight_structureA3 : structureA3.weight = 0 := by decide +kernel

/-- **The complex of standard modules for `𝔰𝔩₄` and `ω₂`** is a resolution of the cup modules, over
every commutative ring and for all parameters that are units. -/
theorem standardComplex_exact_structureA3 {θ : KLRWParams S (SimpleGraph.pathGraph 3)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    standardDifferential θ weight_structureA3 ht hu ∘ₗ
        standardDifferential θ weight_structureA3 ht hu = 0 ∧
      totalAugmentation hr ht hu ∘ₗ standardDifferential θ weight_structureA3 ht hu = 0 ∧
      Function.Surjective (totalAugmentation (P := structureA3) hr ht hu) ∧
      LinearMap.ker (standardDifferential θ weight_structureA3 ht hu) ⊓
          LinearMap.ker (totalAugmentation hr ht hu) =
        LinearMap.range (standardDifferential θ weight_structureA3 ht hu) :=
  standardComplex_exact weight_structureA3 hr ht hu

end Sl4Omega2

namespace E6Omega1Presentation

/-- The cup state of `E₆` with `ω₁` lies in the far class of exactly one index of the complex of
standard modules. -/
theorem existsUnique_blockRep_cupObject :
    ∃! i : BlockRep structureE6, i.1.IsFarReachable cupObject :=
  isMinuscule_cupObject.isBlockMinuscule.existsUnique_blockRep

/-- **The complex of standard modules for `E₆` and `ω₁`** is a resolution of the cup modules, over
every commutative ring and for all parameters that are units. -/
theorem standardComplex_exact_structureE6 {θ : KLRWParams S (dynkinE 6)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    standardDifferential θ weight_structureE6 ht hu ∘ₗ
        standardDifferential θ weight_structureE6 ht hu = 0 ∧
      totalAugmentation hr ht hu ∘ₗ standardDifferential θ weight_structureE6 ht hu = 0 ∧
      Function.Surjective (totalAugmentation (P := structureE6) hr ht hu) ∧
      LinearMap.ker (standardDifferential θ weight_structureE6 ht hu) ⊓
          LinearMap.ker (totalAugmentation hr ht hu) =
        LinearMap.range (standardDifferential θ weight_structureE6 ht hu) :=
  standardComplex_exact weight_structureE6 hr ht hu

end E6Omega1Presentation

namespace E7Omega7

/-- The cup state of `E₇` with `ω₇` lies in the far class of exactly one index of the complex of
standard modules. -/
theorem existsUnique_blockRep_cupObject :
    ∃! i : BlockRep structureE7, i.1.IsFarReachable cupObject :=
  isMinuscule_cupObject.isBlockMinuscule.existsUnique_blockRep

/-- **The complex of standard modules for `E₇` and `ω₇`** is a resolution of the cup modules, over
every commutative ring and for all parameters that are units. -/
theorem standardComplex_exact_structureE7 {θ : KLRWParams S (dynkinE 7)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    standardDifferential θ weight_structureE7 ht hu ∘ₗ
        standardDifferential θ weight_structureE7 ht hu = 0 ∧
      totalAugmentation hr ht hu ∘ₗ standardDifferential θ weight_structureE7 ht hu = 0 ∧
      Function.Surjective (totalAugmentation (P := structureE7) hr ht hu) ∧
      LinearMap.ker (standardDifferential θ weight_structureE7 ht hu) ⊓
          LinearMap.ker (totalAugmentation hr ht hu) =
        LinearMap.range (standardDifferential θ weight_structureE7 ht hu) :=
  standardComplex_exact weight_structureE7 hr ht hu

end E7Omega7

end KLRW.Certificate
