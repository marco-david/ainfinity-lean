/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cases.Sl4Omega2Retract
public import KLRW.Certificate.ConeDeformation
meta import KLRW.Certificate.Cases.Sl4Omega2Cone
meta import KLRW.Certificate.ConeDeformation

/-! # The cone of stable envelopes for `sl₄` and `ω₂` deforms uniquely around unit parameters

The complex of `KLRW/Certificate/Cases/Sl4Omega2Cone.lean`, with 96 summands, is an iterated cone of
the cubes of the six named states, over `ℤ` with all parameters equal to `1`. This file shows that
its differential is rigid and unobstructed at these parameters. So it deforms, uniquely up to
conjugation and to every order, to all parameters in a polynomial ring over `ℤ` that specialize to
`1` at the origin, for example to `1 + x` with one variable `x` for every parameter.

**The checks are compiled evaluations** (`native_decide`): all theorems of this file depend on the
axioms that `native_decide` adds for `Sl4Omega2Cone.check_cert` and `Sl4Omega2Cone.check_cone`, and
for `check_shift` in this file, that is, on the correctness of the Lean compiler.

## Main statements

* `isRigid`, `isUnobstructed`: the first two cohomology groups of the graded endomorphisms vanish.
* `exists_deformation`, `exists_gauge`: the existence and the uniqueness of the deformations.
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeDeformation

open CategoryTheory Sl4Omega2Cone KLRWAlg KLRW.Straightening MvPolynomial
open Sl4Omega2 hiding cert check_cert

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The complex of the certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert

/-- No summand of homological degree `1` or `2` has the shift of the first summand. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it, and through its
statement on the one of `check_cone`. -/
theorem check_shift : checkConeShift cert
    (coneFirst (checkCone_iff.1 check_cone).2.1 ⟨0, by decide⟩) = true := by
  native_decide

/-- **The cone is rigid at the parameters `1`.** It depends on the `native_decide` axioms of
`check_cert`, `check_cone` and `check_shift`. -/
theorem isRigid : IsRigid (grading θ₁ structureA3) (fun a => ((𝕋).idem a).val) (𝕋).deg cert.shift
    (dMatrix (𝕋)) :=
  isRigid_of_checkCone (k₀ := ⟨0, by decide⟩) weight_structureA3
    (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one) check_cert check_cone
    (by decide +kernel) Sl4Omega2Retract.isMinuscule_cupState check_shift

/-- **The cone is unobstructed at the parameters `1`.** It depends on the `native_decide` axioms of
`check_cert`, `check_cone` and `check_shift`. -/
theorem isUnobstructed : IsUnobstructed (grading θ₁ structureA3) (fun a => ((𝕋).idem a).val)
    (𝕋).deg cert.shift (dMatrix (𝕋)) :=
  isUnobstructed_of_checkCone (k₀ := ⟨0, by decide⟩) weight_structureA3
    (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one) check_cert check_cone
    (by decide +kernel) Sl4Omega2Retract.isMinuscule_cupState check_shift

variable {σ : Type*} {θ : KLRWParams (MvPolynomial σ ℤ) (SimpleGraph.pathGraph 3)}
  (hθ : θ.map constantCoeff = θ₁)
include hθ

/-- **The existence of deformations of the cone** to every order, over parameters with the value `1`
at the origin. It depends on the `native_decide` axioms of `check_cert`, `check_cone` and
`check_shift`. -/
theorem exists_deformation (N : ℕ) :
    ∃ D ∈ gradedEnd (grading θ structureA3) (cert.stateIdem θ structureA3)
        (fun a => cert.summands[a.1].hdeg) cert.shift 1,
      (∀ b a, baseChange constantCoeff θ (D b a) =
        RawElt.interp (θ.map constantCoeff) structureA3 (cert.dElt a b)) ∧
      ∀ b a, (D * D) b a ∈
        idealOfVars σ ℤ ^ N • (⊤ : Submodule (MvPolynomial σ ℤ) (KLRWAlg θ structureA3)) :=
  exists_deformation_of_checkCone (k₀ := ⟨0, by decide⟩) weight_structureA3
    (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one) check_cert check_cone
    (by decide +kernel) Sl4Omega2Retract.isMinuscule_cupState check_shift hθ N

/-- **The uniqueness of the deformations of the cone** up to conjugation, to every order. It depends
on the `native_decide` axioms of `check_cert`, `check_cone` and `check_shift`. -/
theorem exists_gauge
    {D D' : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ structureA3)}
    (hD : cert.IsDeformation θ structureA3 D) (hD' : cert.IsDeformation θ structureA3 D') (N : ℕ) :
    ∃ H ∈ gradedEnd (grading θ structureA3) (cert.stateIdem θ structureA3)
        (fun a => cert.summands[a.1].hdeg) cert.shift 0,
      H.map (baseChange constantCoeff θ) = 0 ∧
      ∀ b a, (D' * (1 + H) - (1 + H) * D) b a ∈
        idealOfVars σ ℤ ^ N • (⊤ : Submodule (MvPolynomial σ ℤ) (KLRWAlg θ structureA3)) :=
  exists_gauge_of_checkCone (k₀ := ⟨0, by decide⟩) weight_structureA3
    (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one) check_cert check_cone
    (by decide +kernel) Sl4Omega2Retract.isMinuscule_cupState check_shift hθ hD hD' N

end KLRW.Certificate.Sl4Omega2ConeDeformation
