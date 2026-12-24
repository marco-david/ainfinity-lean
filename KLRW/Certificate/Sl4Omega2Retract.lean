/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RetractCommand
public import KLRW.Certificate.RetractSoundness
public import KLRW.Certificate.Sl4Omega2Cone
meta import KLRW.Certificate.RetractCommand
meta import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.Sl4Omega2Cone
meta import KLRW.Certificate.TypeA

/-! # The cup module for `sl₄`, `ω₂`: the minimal resolution as a retract of a cone of cubes

The KLRW algebra `A` of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands labeled
`ω₂`, over `ℤ` with all parameters equal to `1`, as in `KLRW/Certificate/Sl4Omega2.lean`. The
certificate of this file is the minimal complex, with 100 summands and 435 components. The
idempotents of 40 of its summands are not identities. It is a retract of the cone of cubes of
`KLRW/Certificate/Sl4Omega2Cone.lean`, a complex of 96 summands that is a projective resolution of
the cup module of the state `R 2 3 1 2 R`.

* `cert`, `check_cert`: the minimal complex, read from `Sl4Omega2Retract/minimal.json` and checked:
  the differential squares to zero.
* `f`, `g`: the maps from the minimal complex to the cone of cubes and back, read from
  `Sl4Omega2Retract/maps.json`.
* `check_retraction`: `f` and `g` are chain maps, `f` followed by `g` is the identity, and `g`
  followed by `f` is the identity in degree `0` (`checkRetraction`).
* `resolution`: **the minimal complex is a projective resolution of the cup module**. There is no
  witness of exactness: a retract of a resolution, compatible with the augmentation, is a resolution
  (`KLRW/Exactness/LeftChainMap.lean`).

The name "minimal complex" describes how the data is produced: minimality is not proved here.

The data files are written by `python3 scripts/study/cone_retract.py A 3 2 "W2 V2 V1 V3 V2 W2"
--out DIR`; then `minimal.json` and `maps.json` are copied from `DIR`. The script is not trusted:
the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations `cert_summands_length`,
`check_cert`, `complex`, `check_retraction`, `resolution` and `resolution_complex` depend on the
axioms that `native_decide` adds for these evaluations, that is, on the correctness of the Lean
compiler. The last two also depend on those of `Sl4Omega2Cone.check_cert` and
`Sl4Omega2Cone.check_cone`.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:

* `minimal.json`: `c75736d36960f494d4eca143608a8d77b3e4029fb59d7911b4b9b5ba3e89d8a8`
* `maps.json`: `3f05f062db6ec5f705f399ee1898ae97fd26e73b306839e4cc18f14df090d8bc`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Retract

open CategoryTheory Sl4Omega2

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

klrw_certificate "Sl4Omega2Retract/minimal.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

klrw_retraction "Sl4Omega2Retract/maps.json" from cert to Sl4Omega2Cone.cert

/-- The minimal complex is a retract of the cone of cubes by the maps `f` and `g`. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_retraction :
    checkRetraction θ₁ structureA3 cert Sl4Omega2Cone.cert f g = true := by
  native_decide

/-- **The projective resolution of the cup module of the state `R 2 3 1 2 R` by the minimal
complex.** It depends on the `native_decide` axioms of `check_cert` and `check_retraction`, and on
those of `Sl4Omega2Cone.check_cert` and `Sl4Omega2Cone.check_cone`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3)
      (Submodule.span (KLRWAlg θ₁ structureA3)
        {(Submodule.Quotient.mk (idemMorph θ₁ (Sl4Omega2Cone.states[0]'(by decide))) :
          KLRWAlg θ₁ structureA3 ⧸ (TwoSidedIdeal.span {violatedIdem θ₁ structureA3}).asIdeal)})) :=
  retractCertificateResolution Sl4Omega2Cone.resolution Sl4Omega2Cone.check_cert
    Sl4Omega2Cone.resolution_complex check_cert check_retraction

/-- The complex of `resolution` is the complex of projective left modules of the minimal complex.
It depends on the `native_decide` axioms of `resolution`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end KLRW.Certificate.Sl4Omega2Retract
