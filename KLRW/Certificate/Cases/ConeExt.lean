/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cases.D4Omega1Cone
public import KLRW.Certificate.Cases.Sl4Omega2Cone
public import KLRW.Certificate.ConeExt

/-! # The extensions from the cones of cubes of `𝔰𝔩₄` with `ω₂` and `D₄` with `ω₁`

The certificates `KLRW/Certificate/Cases/Sl4Omega2Cone.lean` and
`KLRW/Certificate/Cases/D4Omega1Cone.lean` give projective resolutions `P_•` of the cup module `L`
of the first named state, over `ℤ` with all parameters equal to `1`. By
`KLRW/Certificate/ConeExt.lean`, the complex `Hom_A(P_•, L)` has zero differential, so
`Ext^n_A(L, L)` is `Hom_A(P_n, L)`.

**The checks of the certificates are compiled evaluations** (`native_decide`), so every declaration
of this file depends on the axioms that `native_decide` adds for them. The ranks of `Ext^n_A(L, L)`
do not need the certificates: `KLRW/FreeStrand/ExtCases.lean` proves them in the kernel, over every
commutative ring that is not zero.

## Main statements

* `KLRW.Certificate.Sl4Omega2Cone.resolution_d_comp_eq_zero`,
  `KLRW.Certificate.D4Omega1Cone.resolution_d_comp_eq_zero`: **minimality** of the resolutions.
* `KLRW.Certificate.Sl4Omega2Cone.resolution_extMk_bijective`,
  `KLRW.Certificate.D4Omega1Cone.resolution_extMk_bijective`: `Ext^n_A(L, L)` is `Hom_A(P_n, L)`.
-/

public section

namespace KLRW.Certificate

open CategoryTheory

/-- The cup module `L = A e_X / A f A e_X`, as an object of the category of left modules. -/
local notation "𝕃(" θ ", " P ", " X ")" => ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
  {(Submodule.Quotient.mk (idemMorph θ X) : KLRWAlg θ P ⧸ TwoSidedIdeal.asIdeal
    (TwoSidedIdeal.span {violatedIdem θ P}))})

namespace Sl4Omega2Cone

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- **The resolution for `𝔰𝔩₄` with `ω₂` is minimal**: its differential, followed by any morphism to
the cup module, is zero. It depends on the `native_decide` axioms of `check_cert` and
`check_cone`. -/
theorem resolution_d_comp_eq_zero (i j : ℕ)
    (f : resolution.complex.X j ⟶ 𝕃(θ₁, Sl4Omega2.structureA3, (states[0]'(by decide)))) :
    resolution.complex.d i j ≫ f = 0 :=
  coneCertificateResolution_d_comp_eq_zero Sl4Omega2.weight_structureA3 (fun _ => isUnit_one)
    (fun _ => isUnit_one) (fun _ => isUnit_one) check_cert check_cone ⟨0, by decide⟩
    (by decide +kernel) i j f

/-- **`Ext^n_A(L, L)` for `𝔰𝔩₄` with `ω₂` is `Hom_A(P_n, L)`**, for the resolution `P_•` of the
certificate. It depends on the `native_decide` axioms of `check_cert` and `check_cone`. -/
theorem resolution_extMk_bijective (n : ℕ) : Function.Bijective
    fun f : resolution.complex.X n ⟶ 𝕃(θ₁, Sl4Omega2.structureA3, (states[0]'(by decide))) =>
      resolution.extMk f (n + 1) rfl (resolution_d_comp_eq_zero _ _ f) :=
  resolution.extMk_bijective_of_d_comp_eq_zero resolution_d_comp_eq_zero n

end Sl4Omega2Cone

namespace D4Omega1Cone

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (dynkinD 4)

/-- **The resolution for `D₄` with `ω₁` is minimal**: its differential, followed by any morphism to
the cup module, is zero. It depends on the `native_decide` axioms of `check_cert` and
`check_cone`. -/
theorem resolution_d_comp_eq_zero (i j : ℕ)
    (f : resolution.complex.X j ⟶ 𝕃(θ₁, D4Omega1.structureD4, (states[0]'(by decide)))) :
    resolution.complex.d i j ≫ f = 0 :=
  coneCertificateResolution_d_comp_eq_zero weight_eq_zero (fun _ => isUnit_one)
    (fun _ => isUnit_one) (fun _ => isUnit_one) check_cert check_cone ⟨0, by decide⟩
    (by decide +kernel) i j f

/-- **`Ext^n_A(L, L)` for `D₄` with `ω₁` is `Hom_A(P_n, L)`**, for the resolution `P_•` of the
certificate. It depends on the `native_decide` axioms of `check_cert` and `check_cone`. -/
theorem resolution_extMk_bijective (n : ℕ) : Function.Bijective
    fun f : resolution.complex.X n ⟶ 𝕃(θ₁, D4Omega1.structureD4, (states[0]'(by decide))) =>
      resolution.extMk f (n + 1) rfl (resolution_d_comp_eq_zero _ _ f) :=
  resolution.extMk_bijective_of_d_comp_eq_zero resolution_d_comp_eq_zero n

end D4Omega1Cone

end KLRW.Certificate
