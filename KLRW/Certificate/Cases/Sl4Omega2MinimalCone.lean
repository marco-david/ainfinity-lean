/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Cases.Sl4Omega2Cubes
public import KLRW.Certificate.RetractConeExport
public import KLRW.Certificate.RetractConeSoundness
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.Cases.Sl4Omega2Cubes
meta import KLRW.Certificate.RetractConeExport
meta import KLRW.Certificate.TypeA

/-! # The cup module for `sl₄`, `ω₂`: a cone over retracts of cubes, over `ℚ`-algebras

The KLRW algebra `A` of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands labeled
`ω₂`, as in `KLRW/Certificate/Cases/Sl4Omega2.lean`, and the cup module of the state `R 2 3 1 2 R`.
This is the test case for `KLRW/Certificate/RetractCone.lean`. The cone of the six cubes
(`KLRW/Certificate/Cases/Sl4Omega2Cone.lean`) is not used here.

* The six cubes are those of `KLRW/Certificate/Cases/Sl4Omega2Cubes.lean`, with 16 summands each,
  checked over `ℤ`.
* `cert`, `check_cert`: a complex over `ℚ` with 100 summands and 426 components, whose summands have
  idempotents that are not all identities.
* `block0`, …, `block5`: the retracts of the six cubes.
* `check_retractCone`: `cert` is a cone over retracts of the cubes (`checkRetractCone`).
* `resolution`: **over every commutative `ℚ`-algebra, `cert` is a projective resolution of the cup
  module**, for all parameters equal to `1` (and for weight zero, which is part of `structureA3`).
  Other parameters are treated in `KLRW/Certificate/Cases/Sl4Omega2MinimalConeAway.lean`.

The data is meant to be minimal: the program cancels all pairs of isomorphic pieces that it finds.
This is not checked here, and no theorem of this file states it.

One summand of each block is rescaled by `2`, so that the coefficient `1 / 2` occurs in the
differential and in the maps. This case does not need it (all data can be chosen integral), but it
tests the treatment of denominators, which other cases need.

The files `Sl4Omega2MinimalCone/minimal.json` and `Sl4Omega2MinimalCone/block_0.json`, …,
`block_5.json` were computed from the cone of cubes: its summands were split by idempotents, and
pairs of isomorphic pieces were cancelled inside each cube. The program is not trusted: the theorems
are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations `cert_summands_length`,
`check_cert`, `complex`, `check_retractCone`, `check_cubes_cert`, `check_cubes`, their forms
`…_of_mem`, `resolution` and `resolution_complex` depend on the axioms that `native_decide` adds
for these evaluations, that is, on the correctness of the Lean compiler. All but the first four
depend on those of `check_cert` and `check_cube` of the six cubes.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`minimal.json`, `block_0.json`, …, `block_5.json`):

`49e18c38d75c7a497bef36f2026132694911c456510206894a4f6901a69d4b86`
`ab9d1e164792de33e77d1e18909f374bd1c55b7a523aec2932ad477c8b807998`
`45f470d4d54891a90309a86151fe41321f8a0215418bfc4d830a85b93d6c82a6`
`6f52843f05ac74495afaf859bacd575756a8ad53fc97d515229173f607c1901d`
`2e0337450be38cf9e0133a90845e1bad350406abfaad15e61f2d747e9b311094`
`f6d0ae9ec743159d4a71a8422b0beaeb358ac896d4a12c2157d61c940bbe4cf2`
`0559c3c7b01f6e67d5b12b2f4da1797a4bd06f8b71b79d9508d1448506711a1a`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2MinimalCone

open CategoryTheory Sl4Omega2 Sl4Omega2Cubes

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₀" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

klrw_certificate "Sl4Omega2MinimalCone/minimal.json" for structureA3
  with (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)).map (Int.castRingHom ℚ)

/-- The block of `Cube0.base`: the summands from `0` to `15`. -/
def block0 : RetractBlock ℤ ℚ structureA3 :=
  retractBlockOfExport (finOfNat? 3) (Int.castRingHom ℚ) cert Cube0.cert Cube0.base 0 16
    (include_str "Sl4Omega2MinimalCone/block_0.json")

/-- The block of `Cube1.base`: the summands from `16` to `32`. -/
def block1 : RetractBlock ℤ ℚ structureA3 :=
  retractBlockOfExport (finOfNat? 3) (Int.castRingHom ℚ) cert Cube1.cert Cube1.base 16 33
    (include_str "Sl4Omega2MinimalCone/block_1.json")

/-- The block of `Cube2.base`: the summands from `33` to `49`. -/
def block2 : RetractBlock ℤ ℚ structureA3 :=
  retractBlockOfExport (finOfNat? 3) (Int.castRingHom ℚ) cert Cube2.cert Cube2.base 33 50
    (include_str "Sl4Omega2MinimalCone/block_2.json")

/-- The block of `Cube3.base`: the summands from `50` to `66`. -/
def block3 : RetractBlock ℤ ℚ structureA3 :=
  retractBlockOfExport (finOfNat? 3) (Int.castRingHom ℚ) cert Cube3.cert Cube3.base 50 67
    (include_str "Sl4Omega2MinimalCone/block_3.json")

/-- The block of `Cube4.base`: the summands from `67` to `83`. -/
def block4 : RetractBlock ℤ ℚ structureA3 :=
  retractBlockOfExport (finOfNat? 3) (Int.castRingHom ℚ) cert Cube4.cert Cube4.base 67 84
    (include_str "Sl4Omega2MinimalCone/block_4.json")

/-- The block of `Cube5.base`: the summands from `84` to `99`. -/
def block5 : RetractBlock ℤ ℚ structureA3 :=
  retractBlockOfExport (finOfNat? 3) (Int.castRingHom ℚ) cert Cube5.cert Cube5.base 84 100
    (include_str "Sl4Omega2MinimalCone/block_5.json")

/-- The six blocks, in the order of the summands of the certificate. -/
def blocks : List (RetractBlock ℤ ℚ structureA3) :=
  [block0, block1, block2, block3, block4, block5]

/-- The certificate is a cone over retracts of the six cubes. This is a compiled evaluation: it
depends on an axiom that `native_decide` adds for it. -/
theorem check_retractCone : checkRetractCone (Int.castRingHom ℚ)
    ((θ₀).map (Int.castRingHom ℚ)) structureA3 cert blocks = true := by
  native_decide

/-- The six cubes are complexes over `ℤ`. It depends on the `native_decide` axioms of the
theorems `check_cert` of the cubes. -/
theorem check_cubes_cert_of_mem :
    ∀ B ∈ blocks, B.cube.check θ₀ structureA3 = true := by
  simp only [blocks, List.forall_mem_cons]
  exact ⟨Cube0.check_cert, Cube1.check_cert, Cube2.check_cert, Cube3.check_cert, Cube4.check_cert,
    Cube5.check_cert, fun _ h => nomatch h⟩

/-- The form of `check_cubes_cert_of_mem` for the `k`-th cube, with the same axioms. -/
theorem check_cubes_cert (k : Fin blocks.length) :
    blocks[k].cube.check θ₀ structureA3 = true :=
  check_cubes_cert_of_mem _ (List.getElem_mem k.isLt)

/-- The six cubes are the cubes of the named states. It depends on the `native_decide` axioms of
the theorems `check_cube` of the cubes. -/
theorem check_cubes_of_mem :
    ∀ B ∈ blocks, checkCube θ₀ structureA3 B.cube B.state B.state.blackCrossings = true := by
  simp only [blocks, List.forall_mem_cons]
  exact ⟨Cube0.check_cube, Cube1.check_cube, Cube2.check_cube, Cube3.check_cube, Cube4.check_cube,
    Cube5.check_cube, fun _ h => nomatch h⟩

/-- The form of `check_cubes_of_mem` for the `k`-th cube, with the same axioms. -/
theorem check_cubes (k : Fin blocks.length) : checkCube θ₀ structureA3 blocks[k].cube
    blocks[k].state blocks[k].state.blackCrossings = true :=
  check_cubes_of_mem _ (List.getElem_mem k.isLt)

universe v

variable (R : Type v) [CommRing R] [Algebra ℚ R]

/-- All parameters equal to `1` over `R` (`KLRWParams.one_map`): the image of the parameters over
`ℤ`. -/
local notation "θ[" R "]" =>
  KLRWParams.map (algebraMap ℚ R) (KLRWParams.map (Int.castRingHom ℚ) θ₀)

/-- **The projective resolution of the cup module of the state `R 2 3 1 2 R` over a `ℚ`-algebra**,
for all parameters equal to `1`, by the cone over retracts of the cubes. It depends on the
`native_decide` axioms of `check_cert` and `check_retractCone`, and on those of the six
cubes. -/
noncomputable def resolution : ProjectiveResolution (ModuleCat.of (KLRWAlg θ[R] structureA3)
    (Submodule.span (KLRWAlg θ[R] structureA3)
      {(Submodule.Quotient.mk (idemMorph θ[R] Cube0.base) : KLRWAlg θ[R] structureA3 ⧸
        (TwoSidedIdeal.span {violatedIdem θ[R] structureA3}).asIdeal)})) :=
  retractConeResolution check_cert check_cubes_cert check_cubes (algebraMap ℚ R)
    (by decide +kernel) (fun _ => (isUnit_one.map _).map _) (fun _ => (isUnit_one.map _).map _)
    (fun _ => (isUnit_one.map _).map _) check_retractCone ⟨0, by decide⟩ (by decide +kernel)

/-- The complex of `resolution` is the complex of projective left modules of the base change of the
certificate to `R`. It depends on the `native_decide` axioms of `resolution`. -/
theorem resolution_complex : (resolution R).complex =
    leftChainComplex ((cert.toIdempotentSumComplexOfCheck _ structureA3 check_cert).map
      (KLRWCat.baseChange (algebraMap ℚ R) ((θ₀).map (Int.castRingHom ℚ)))) := rfl

end KLRW.Certificate.Sl4Omega2MinimalCone
