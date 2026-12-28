/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cases.D4Omega1Cone
public import KLRW.Certificate.MinimalFarClass
public import KLRW.Certificate.RetractCommand
public import KLRW.Certificate.RetractSoundness
public import KLRW.Minuscule.Check
meta import KLRW.Certificate.Cases.D4Omega1
meta import KLRW.Certificate.Cases.D4Omega1Cone
meta import KLRW.Certificate.MinimalFarClass
meta import KLRW.Certificate.RetractCommand
meta import KLRW.Certificate.TypeD

/-! # The cup module of the case `D4, w1`: the minimal resolution

GENERATED FILE, do not edit: produced by `scripts/klrw_retract.py` with the option `--case`.

The certificate `cert` is the minimal complex of the cup module of the state

`W1 V1 V2 V3 V4 V2 V1 W1`,

the first named state of the cone of cubes of `KLRW/Certificate/Cases/D4Omega1Cone.lean`. It has
554 summands, 372 of them with an idempotent that is not an identity, and
3770 components.
It is a retract of the cone of cubes, a complex of 512 summands that is a projective resolution
of the cup module.

* `cert`, `check_cert`: the minimal complex, read from
  `D4Omega1Retract/minimal.json` and checked: the differential squares to zero.
* `f`, `g`: the maps from the minimal complex to the cone of cubes and back, read from
  `D4Omega1Retract/maps.json`.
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
The far class of the state has 2 states. The 8 summands at these states have the homological
degrees `0`, `2`, `4`, `6`, `6`, `8`, `10`, `12`, and 0 components go between two of them, so
`check_minimal` holds trivially.

The data files are written by

    python3 scripts/klrw_retract.py D 4 1 "W1 V1 V2 V4 V3 V2 V1 W1" --case D4Omega1Retract \
        --package KLRW.Certificate.Cases --cone D4Omega1Cone --structure structureD4 \
        --params "KLRWParams.one ℤ (dynkinD 4)" --graph "dynkinD 4" \
        --imports KLRW.Certificate.Cases.D4Omega1,KLRW.Certificate.TypeD

The script is not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations
`cert_summands_length`, `check_cert`, `complex`, `check_retraction`, `check_minimal`,
`resolution`, `resolution_complex`, `resolution_d_comp_eq_zero` and `resolution_extMk_bijective`
depend on the axioms that `native_decide` adds for these evaluations, that is, on the
correctness of the Lean compiler. The last four also depend on those of
`D4Omega1Cone.check_cert` and `D4Omega1Cone.check_cone`.
The proof of `isMinuscule_cupState` is evaluated by the kernel and needs no such axiom.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module
is rebuilt when the data is regenerated:

* `minimal.json`: `6892afc4d349872024511916d7a9dd8775e65632df2eb3de0c5ffe4056db006b`
* `maps.json`: `6a1acb4db294e62703687def664011a942f0632380137530762fc31c01359ed2`
-/

@[expose] public section

namespace KLRW.Certificate.D4Omega1Retract

open CategoryTheory KLRW.Straightening D4Omega1

/-- The parameters of the case. -/
local notation "θ₁" => KLRWParams.one ℤ (dynkinD 4)

klrw_certificate "D4Omega1Retract/minimal.json" for structureD4
  with KLRWParams.one ℤ (dynkinD 4)

klrw_retraction "D4Omega1Retract/maps.json" from cert to D4Omega1Cone.cert

/-- The minimal complex is a retract of the cone of cubes by the maps `f` and `g`. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_retraction :
    checkRetraction θ₁ structureD4 cert D4Omega1Cone.cert f g = true := by
  native_decide

/-- The cup module `L` of the first named state of the cone of cubes. -/
local notation "L₀" => ModuleCat.of (KLRWAlg θ₁ structureD4)
  (Submodule.span (KLRWAlg θ₁ structureD4)
    {(Submodule.Quotient.mk (idemMorph θ₁ (D4Omega1Cone.states[0]'(by decide))) :
      KLRWAlg θ₁ structureD4 ⧸
        TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {violatedIdem θ₁ structureD4}))})

/-- **The projective resolution of the cup module by the minimal complex.** It depends on the
`native_decide` axioms of `check_cert` and `check_retraction`, and on those of
`D4Omega1Cone.check_cert` and `D4Omega1Cone.check_cone`. -/
noncomputable def resolution : ProjectiveResolution L₀ :=
  retractCertificateResolution D4Omega1Cone.resolution D4Omega1Cone.check_cert
    D4Omega1Cone.resolution_complex check_cert check_retraction

/-- The complex of `resolution` is the complex of projective left modules of the minimal
complex. It depends on the `native_decide` axioms of `resolution`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureD4 check_cert) := rfl

/-! ## Minimality -/

/-- The first named state of the cone of cubes is minuscule. -/
theorem isMinuscule_cupState : (D4Omega1Cone.states[0]'(by decide)).IsMinuscule :=
  (KLRWObject.isMinuscule_iff_rawState _).2 (by decide +kernel)

/-- The components of the minimal complex between two summands at states of the far class of
the cup state pass the test `checkMinimal`. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem check_minimal : checkMinimal θ₁ structureD4 cert
    (RawState.farClass (dynkinD 4)
      (D4Omega1Cone.states[0]'(by decide)).toList) = true := by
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

end KLRW.Certificate.D4Omega1Retract
