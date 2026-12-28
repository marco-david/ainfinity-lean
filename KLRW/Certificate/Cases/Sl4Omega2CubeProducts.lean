/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.CubeProduct
public import KLRW.Certificate.CubeSoundness
public import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.CubeProduct
meta import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.TypeA

/-! # The standard modules for `sl₄`, `ω₂`: cubes as products of the cubes of their blocks

The KLRW algebra `A` of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands labeled
`ω₂`, over `ℤ` with all parameters equal to `1`, as in `KLRW/Certificate/Cases/Sl4Omega2.lean`. This
file treats the four states of `KLRW/Certificate/Cases/Sl4Omega2Cubes.lean` in which both red
strands have black strands in their blocks:

`R 2 3 1 R 2`, `R 2 1 R 2 3`, `R 2 3 R 2 1`, `R 2 R 2 1 3`.

For each of them, the data are two certificates: the cube of the block of the second red strand
(`Last.cert`) and the cube of the block of the first (`First.cert`), each with the strands of the
other block bound. Their product (`KLRW.Certificate.RawCertificate.cubeProduct`) is a certificate
with `16` summands. It passes `RawCertificate.check` and `checkCube`, so its complex of projective
left modules is a projective resolution of the standard module of the state
(`KLRW.Certificate.cubeCertificateResolution`). The checks are applied to the product, not to the
factors; they need no witness of exactness.

**The checks are compiled evaluations** (`native_decide`): in every namespace `WeightN`, the
declarations `check_cert`, `check_cube`, `resolution` and `resolution_complex`, and
`cert_summands_length`, `check_cert` and `complex` of `Last` and `First`, depend on the axioms that
`native_decide` adds for these evaluations, that is, on the correctness of the Lean compiler. The
kernel cannot evaluate the straightening, which is defined by well-founded recursion. The
resolutions do not depend on the checks of the blocks.

The data files are written by `python3 scripts/klrw_cube.py A 3 2 "W2 V2 V1 V3 V2 W2" --weight N
--blocks --out KLRW/Certificate/Cases/Sl4Omega2CubeProducts/weightN`, for `N = 1, 2, 3, 4`. The
script is not trusted: the theorems are about the data that Lean read and checked.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`weight1_last.json`, `weight1_first.json`,
`weight2_last.json`, ...):

`e6a91bcfa9a3dceffb91c1b271a98a46a132ad9e23466747facaf691c75a7b68`
`ebbf293579ccef409b264cde4875a8ad42eb1e39f617fb520c57b7aff57744bb`
`c58784223b5744f6056611de4580c982158450ea66d2bb217f4c19afe4a0f3a3`
`a48d24ddc12ed157618526c584980f2e99c47b1272dc2a71e19cc7091b0db071`
`5a1abd91b263940f3ae6cba95386245ca05710478a6d6f76b1f90af79a7d4657`
`e6b15b6c6e8bcb18870ae055b0793c6dc64ff2ee35d8660ddb44b412a0fbf5f7`
`b4d32723e623b6641548ac93d31695a22ade2fcc932c580e633eff26d0bf8031`
`4fbc4cbf4a5838b6d3498cd114144d831573b6426801251633ef8935d0d01814`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2CubeProducts

open CategoryTheory Sl4Omega2

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-! ## The state `R 2 3 1 R 2` -/

namespace Weight1

namespace Last

klrw_certificate "Sl4Omega2CubeProducts/weight1_last.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end Last

namespace First

klrw_certificate "Sl4Omega2CubeProducts/weight1_first.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end First

/-- The state `R 2 3 1 R 2`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 2, .black 0, .red 1, .black 1] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The cube of the state `R 2 3 1 R 2`: the product of the cubes of its two blocks. -/
def cert : RawCertificate ℤ (Fin 3) 2 :=
  Last.cert.cubeProduct First.cert ((base.cubeStates base.blackCrossings).map (·.1.toList))

/-- The product is a complex. This is a compiled evaluation: it depends on an axiom that
`native_decide` adds for it. -/
theorem check_cert : cert.check θ₁ structureA3 = true := by native_decide

/-- The product is the cube of the state and of all crossings with a black right strand. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 3 1 R 2`** that the
product of the two certificates describes. It depends on the `native_decide` axioms of `check_cert`
and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the product. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Weight1

/-! ## The state `R 2 1 R 2 3` -/

namespace Weight2

namespace Last

klrw_certificate "Sl4Omega2CubeProducts/weight2_last.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end Last

namespace First

klrw_certificate "Sl4Omega2CubeProducts/weight2_first.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end First

/-- The state `R 2 1 R 2 3`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 0, .red 1, .black 1, .black 2] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The cube of the state `R 2 1 R 2 3`: the product of the cubes of its two blocks. -/
def cert : RawCertificate ℤ (Fin 3) 2 :=
  Last.cert.cubeProduct First.cert ((base.cubeStates base.blackCrossings).map (·.1.toList))

/-- The product is a complex. This is a compiled evaluation: it depends on an axiom that
`native_decide` adds for it. -/
theorem check_cert : cert.check θ₁ structureA3 = true := by native_decide

/-- The product is the cube of the state and of all crossings with a black right strand. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 1 R 2 3`** that the
product of the two certificates describes. It depends on the `native_decide` axioms of `check_cert`
and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the product. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Weight2

/-! ## The state `R 2 3 R 2 1` -/

namespace Weight3

namespace Last

klrw_certificate "Sl4Omega2CubeProducts/weight3_last.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end Last

namespace First

klrw_certificate "Sl4Omega2CubeProducts/weight3_first.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end First

/-- The state `R 2 3 R 2 1`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 2, .red 1, .black 1, .black 0] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The cube of the state `R 2 3 R 2 1`: the product of the cubes of its two blocks. -/
def cert : RawCertificate ℤ (Fin 3) 2 :=
  Last.cert.cubeProduct First.cert ((base.cubeStates base.blackCrossings).map (·.1.toList))

/-- The product is a complex. This is a compiled evaluation: it depends on an axiom that
`native_decide` adds for it. -/
theorem check_cert : cert.check θ₁ structureA3 = true := by native_decide

/-- The product is the cube of the state and of all crossings with a black right strand. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 3 R 2 1`** that the
product of the two certificates describes. It depends on the `native_decide` axioms of `check_cert`
and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the product. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Weight3

/-! ## The state `R 2 R 2 1 3` -/

namespace Weight4

namespace Last

klrw_certificate "Sl4Omega2CubeProducts/weight4_last.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end Last

namespace First

klrw_certificate "Sl4Omega2CubeProducts/weight4_first.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

end First

/-- The state `R 2 R 2 1 3`. -/
def base : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .red 1, .black 1, .black 0, .black 2] (by decide +kernel)

/-- The blocks of the state are minuscule words. -/
theorem isBlockMinuscule_base : base.IsBlockMinuscule :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The cube of the state `R 2 R 2 1 3`: the product of the cubes of its two blocks. -/
def cert : RawCertificate ℤ (Fin 3) 2 :=
  Last.cert.cubeProduct First.cert ((base.cubeStates base.blackCrossings).map (·.1.toList))

/-- The product is a complex. This is a compiled evaluation: it depends on an axiom that
`native_decide` adds for it. -/
theorem check_cert : cert.check θ₁ structureA3 = true := by native_decide

/-- The product is the cube of the state and of all crossings with a black right strand. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem check_cube : checkCube θ₁ structureA3 cert base base.blackCrossings = true := by
  native_decide

/-- **The projective resolution of the standard module of the state `R 2 R 2 1 3`** that the
product of the two certificates describes. It depends on the `native_decide` axioms of `check_cert`
and `check_cube`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3) (standardModule θ₁ base)) :=
  cubeCertificateResolution (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
    check_cert isBlockMinuscule_base check_cube

/-- The complex of `resolution` is the complex of projective left modules of the product. It
depends on the `native_decide` axioms of `check_cert` and `check_cube`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ structureA3 check_cert) := rfl

end Weight4

end KLRW.Certificate.Sl4Omega2CubeProducts
