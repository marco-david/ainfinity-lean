/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cases.Sl4Omega2Cone
public import KLRW.Certificate.MinimalFarClass
public import KLRW.Certificate.RetractCommand
public import KLRW.Certificate.RetractSoundness
public import KLRW.Minuscule.Check
meta import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.Cases.Sl4Omega2Cone
meta import KLRW.Certificate.MinimalFarClass
meta import KLRW.Certificate.RetractCommand
meta import KLRW.Certificate.TypeA

/-! # The cup module of the case `A3, w2`: the minimal resolution

GENERATED FILE, do not edit: produced by `scripts/klrw_retract.py` with the option `--case`.

The certificate `cert` is the minimal complex of the cup module of the state

`W2 V2 V3 V1 V2 W2`,

the first named state of the cone of cubes of `KLRW/Certificate/Cases/Sl4Omega2Cone.lean`. It has
100 summands, 40 of them with an idempotent that is not an identity, and
435 components.
It is a retract of the cone of cubes, a complex of 96 summands that is a projective resolution
of the cup module.

* `cert`, `check_cert`: the minimal complex, read from
  `Sl4Omega2Retract/minimal.json` and checked: the differential squares to zero.
* `f`, `g`: the maps from the minimal complex to the cone of cubes and back, read from
  `Sl4Omega2Retract/maps.json`.
* `check_retraction`: `f` and `g` are chain maps, `f` followed by `g` is the identity, and `g`
  followed by `f` is the identity in degree `0` (`checkRetraction`).
* `resolution`: **the minimal complex is a projective resolution of the cup module**. There is
  no witness of exactness: a retract of a resolution, compatible with the augmentation, is a
  resolution (`KLRW/Exactness/LeftChainMap.lean`).
* `isMinuscule_cupState`: the state is minuscule.
* `check_minimal`: the components between two summands at states of the far class of the state
  lie in `A f A` (`checkMinimal`).
* `resolution_d_comp_eq_zero`: **the resolution is minimal**, in the sense of
  `KLRW/Exactness/Minimal.lean`. With the cup module `L` and the terms `P_n` of the resolution,
  the complex `Hom_A(P_•, L)` has zero differential.
* `resolution_extMk_bijective`: `Ext^n_A(L, L)` is `Hom_A(P_n, L)`, by the class map.

Minimality uses no witness of exactness either: a morphism to a minuscule state from a state
outside its far class lies in `A f A` (`KLRW/Minuscule/Minimal.lean`).
The far class of the state has 2 states. The 6 summands at these states have the homological
degrees `0`, `2`, `4`, `4`, `6`, `8`, and 0 components go between two of them, so `check_minimal`
holds trivially.

The data files are written by

    python3 scripts/klrw_retract.py A 3 2 "W2 V2 V1 V3 V2 W2" --case Sl4Omega2Retract \
        --package KLRW.Certificate.Cases --cone Sl4Omega2Cone --structure structureA3 \
        --params "KLRWParams.one ℤ (SimpleGraph.pathGraph 3)" --graph "SimpleGraph.pathGraph 3" \
        --imports KLRW.Certificate.Cases.Sl4Omega2,KLRW.Certificate.TypeA

The script is not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations
`cert_summands_length`, `check_cert`, `complex`, `check_retraction`, `check_minimal`,
`resolution`, `resolution_complex`, `resolution_d_comp_eq_zero` and `resolution_extMk_bijective`
depend on the axioms that `native_decide` adds for these evaluations, that is, on the
correctness of the Lean compiler. The last four also depend on those of
`Sl4Omega2Cone.check_cert` and `Sl4Omega2Cone.check_cone`.
The proof of `isMinuscule_cupState` is evaluated by the kernel and needs no such axiom.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module
is rebuilt when the data is regenerated:

* `minimal.json`: `c75736d36960f494d4eca143608a8d77b3e4029fb59d7911b4b9b5ba3e89d8a8`
* `maps.json`: `f5b29716aea962f80234e552f27d6a8a32ca95c9849fd585cab4fdcd3cad3a3a`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Retract

open CategoryTheory KLRW.Straightening Sl4Omega2

/-- The parameters of the case. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

klrw_certificate "Sl4Omega2Retract/minimal.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

klrw_retraction "Sl4Omega2Retract/maps.json" from cert to Sl4Omega2Cone.cert

/-- The minimal complex is a retract of the cone of cubes by the maps `f` and `g`. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_retraction :
    checkRetraction θ₁ structureA3 cert Sl4Omega2Cone.cert f g = true := by
  native_decide

/-- The cup module `L` of the first named state of the cone of cubes. -/
local notation "L₀" => ModuleCat.of (KLRWAlg θ₁ structureA3)
  (Submodule.span (KLRWAlg θ₁ structureA3)
    {(Submodule.Quotient.mk (idemMorph θ₁ (Sl4Omega2Cone.states[0]'(by decide))) :
      KLRWAlg θ₁ structureA3 ⧸
        TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {violatedIdem θ₁ structureA3}))})

/-- **The projective resolution of the cup module by the minimal complex.** It depends on the
`native_decide` axioms of `check_cert` and `check_retraction`, and on those of
`Sl4Omega2Cone.check_cert` and `Sl4Omega2Cone.check_cone`. -/
noncomputable def resolution : ProjectiveResolution L₀ :=
  retractCertificateResolution Sl4Omega2Cone.resolution Sl4Omega2Cone.check_cert
    Sl4Omega2Cone.resolution_complex check_cert check_retraction

/-- The complex of `resolution` is the complex of projective left modules of the minimal
complex. It depends on the `native_decide` axioms of `resolution`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

/-! ## Minimality -/

/-- The first named state of the cone of cubes is minuscule. -/
theorem isMinuscule_cupState : (Sl4Omega2Cone.states[0]'(by decide)).IsMinuscule :=
  (KLRWObject.isMinuscule_iff_rawState _).2 (by decide +kernel)

/-- The components of the minimal complex between two summands at states of the far class of
the cup state pass the test `checkMinimal`. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem check_minimal : checkMinimal θ₁ structureA3 cert
    (RawState.farClass (SimpleGraph.pathGraph 3)
      (Sl4Omega2Cone.states[0]'(by decide)).toList) = true := by
  native_decide

/-- **The resolution of the cup module is minimal.** The differential of `resolution`, followed
by any morphism to the cup module `L`, is zero: the cochain complex `Hom_A(P_•, L)` has zero
differential. It depends on the `native_decide` axioms of `resolution` and `check_minimal`. -/
theorem resolution_d_comp_eq_zero (i j : ℕ) (φ : resolution.complex.X j ⟶ L₀) :
    resolution.complex.d i j ≫ φ = 0 :=
  cert.d_comp_eq_zero_of_isMinuscule check_cert isMinuscule_cupState (fun _ => isUnit_one)
    (fun _ => isUnit_one) (fun _ => isUnit_one) check_minimal resolution resolution_complex i j φ

/-- **`Ext^n_A(L, L)` is `Hom_A(P_n, L)`** for the cup module `L` and the terms `P_n` of
`resolution`: every morphism `P_n ⟶ L` is a cocycle, and its class
(`ProjectiveResolution.extMk`) is a bijection onto `Ext^n_A(L, L)`. It depends on the
`native_decide` axioms of `resolution` and `check_minimal`. -/
theorem resolution_extMk_bijective (n : ℕ) :
    Function.Bijective fun φ : resolution.complex.X n ⟶ L₀ =>
      resolution.extMk φ (n + 1) rfl (resolution_d_comp_eq_zero _ _ φ) :=
  resolution.extMk_bijective_of_d_comp_eq_zero resolution_d_comp_eq_zero n

end KLRW.Certificate.Sl4Omega2Retract
