/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.CubeSoundness
public import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cube
meta import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.TypeA

/-! # The standard modules for `sl₄`, `ω₂`: explicit projective resolutions

The KLRW algebra `A` of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands labeled
`ω₂`, over `ℤ` with all parameters equal to `1`, as in `KLRW/Certificate/Cases/Sl4Omega2.lean`. This
file treats six states of this algebra whose blocks are minuscule words, one for each weight of the
representation. With `R` for a red strand and the colours `1, 2, 3` for the black strands, they are

`R 2 3 1 2 R`, `R 2 3 1 R 2`, `R 2 1 R 2 3`, `R 2 3 R 2 1`, `R 2 R 2 1 3` and `R R 2 1 3 2`.

Every state whose blocks are minuscule words is one of them, up to exchanging distant strands: the
test `KLRW.checkNamedStates`, a part of `Sl4Omega2Cone.check_cone`
(`KLRW/Certificate/Cases/Sl4Omega2Cone.lean`).

For each of them, in this order, the namespace `CubeN` has

* `CubeN.cert`, `CubeN.check_cert`: a complex of 16 summands, read from
  `Sl4Omega2Cubes/cube_N.json` and checked: the differential squares to zero.
* `CubeN.base`, `CubeN.isBlockMinuscule_base`: the state, and the proof that its blocks are
  minuscule words.
* `CubeN.check_cube`: the complex is the cube of the state (`checkCube`).
* `CubeN.resolution`: **the complex is a projective resolution of the standard module of the
  state.** There is no witness of exactness: a complex that is a cube is a resolution
  (`KLRW/FreeStrand/CubeResolution.lean`).

The complexes `0` and `5` have 36 components, the others 32. In a cube with 16 summands, 32
components are edges of the cube. The other four are corrections, without which the differential
does not square to zero.

The data files are written by `python3 scripts/klrw_cube.py A 3 2 "W2 V2 V1 V3 V2 W2" --weight N
--out KLRW/Certificate/Cases/Sl4Omega2Cubes/cube_N.json`. The script is not trusted: the theorems
are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): in every namespace `CubeN`, the
declarations `cert_summands_length`, `check_cert`, `complex`, `check_cube`, `resolution` and
`resolution_complex` depend on the axioms that `native_decide` adds for these evaluations, that is,
on the correctness of the Lean compiler. The kernel cannot evaluate these checks: the straightening
and `KLRW.KLRWObject.cubeStates` are defined by well-founded recursion. The proofs of
`isBlockMinuscule_base` are evaluated by the kernel.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`cube_0.json`, ..., `cube_5.json`):
`2a175b9bf635e75a83c8bd873c088f2d0a7f6bf574d1d08dcb0511ca3208d927`
`c6ff351f7ec19ee659eefcfab53720bfe6d0b8f5fbf309a1a364a56eb38c3a78`
`de51eedf9a4f6d6785cab19ce8512c70e1fb6e95f975e17711b116b2c60d25aa`
`55f3611abfeecf0959d951fdda9b8f3a1b3395fc88eda70df4e47d2bef33c084`
`b026e407497092aa8af1043255822da41fbd1d3afa394b38b68ef735e78c9140`
`dd03703fe87d8005584f14b163ccad5ddd401e8ba05a1184b9ba96e878efd3e6`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Cubes

open CategoryTheory Sl4Omega2

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-! ## The state `R 2 3 1 2 R` -/

namespace Cube0

klrw_certificate "Sl4Omega2Cubes/cube_0.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state `R 2 3 1 2 R`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 2, .black 0, .black 1, .red 1] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The certificate is the cube of the state and of all crossings with a black right strand. This is
a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 3 1 2 R`** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the certificate. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Cube0

/-! ## The state `R 2 3 1 R 2` -/

namespace Cube1

klrw_certificate "Sl4Omega2Cubes/cube_1.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state `R 2 3 1 R 2`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 2, .black 0, .red 1, .black 1] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The certificate is the cube of the state and of all crossings with a black right strand. This is
a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 3 1 R 2`** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the certificate. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Cube1

/-! ## The state `R 2 1 R 2 3` -/

namespace Cube2

klrw_certificate "Sl4Omega2Cubes/cube_2.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state `R 2 1 R 2 3`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 0, .red 1, .black 1, .black 2] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The certificate is the cube of the state and of all crossings with a black right strand. This is
a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 1 R 2 3`** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the certificate. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Cube2

/-! ## The state `R 2 3 R 2 1` -/

namespace Cube3

klrw_certificate "Sl4Omega2Cubes/cube_3.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state `R 2 3 R 2 1`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 2, .red 1, .black 1, .black 0] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The certificate is the cube of the state and of all crossings with a black right strand. This is
a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 3 R 2 1`** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the certificate. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Cube3

/-! ## The state `R 2 R 2 1 3` -/

namespace Cube4

klrw_certificate "Sl4Omega2Cubes/cube_4.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state `R 2 R 2 1 3`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .red 1, .black 1, .black 0, .black 2] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The certificate is the cube of the state and of all crossings with a black right strand. This is
a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 R 2 1 3`** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the certificate. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Cube4

/-! ## The state `R R 2 1 3 2` -/

namespace Cube5

klrw_certificate "Sl4Omega2Cubes/cube_5.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state `R R 2 1 3 2`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .red 1, .black 1, .black 0, .black 2, .black 1] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The certificate is the cube of the state and of all crossings with a black right strand. This is
a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R R 2 1 3 2`** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the certificate. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Cube5

end KLRW.Certificate.Sl4Omega2Cubes
