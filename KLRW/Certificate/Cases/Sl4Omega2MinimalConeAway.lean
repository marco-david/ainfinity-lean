/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Cases.Sl4Omega2Cubes
public import KLRW.Certificate.RetractConeExport
public import KLRW.Certificate.RetractConeParams
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cases.Sl4Omega2Cubes
meta import KLRW.Certificate.RetractConeExport
meta import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.TypeA
meta import KLRW.Certificate.IntAway

/-! # The cup module for `sl₄`, `ω₂`: retracts of cubes, over rings in which `2` is a unit

The KLRW algebra of type `A₃` and the cup module of the state `R 2 3 1 2 R`, as in
`KLRW/Certificate/Cases/Sl4Omega2MinimalCone.lean`: a complex with 100 summands and 426 components,
whose blocks are retracts of the six cubes of `KLRW/Certificate/Cases/Sl4Omega2Cubes.lean`. The
cubes are checked over `ℤ`. The data is meant to be minimal; this is not checked here.

The data is that of `Sl4Omega2MinimalCone.lean`, with rational coefficients. Here it is read and
checked over `ℤ[1 / 2]` instead of `ℚ` (`KLRW.Certificate.intAway`): the reader accepts it since all
denominators are powers of `2`. So the resolution exists over every commutative ring in which `2`
is a unit, and not only over `ℚ`-algebras.

* `exists_projectiveResolution`: **the resolution over every commutative ring in which `2` and the
  parameters are units**.
* `nonempty_projectiveResolution_of_algebraRat`: the case of a `ℚ`-algebra.

**The checks are compiled evaluations** (`native_decide`): all theorems of this file depend on the
axioms that `native_decide` adds for them, that is, on the correctness of the Lean compiler.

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

namespace KLRW.Certificate.Sl4Omega2MinimalConeAway

open CategoryTheory Sl4Omega2 Sl4Omega2Cubes

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₀" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

klrw_certificate "Sl4Omega2MinimalCone/minimal.json" for structureA3
  with (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)).map (Int.castRingHom (intAway 2))

/-- The six blocks, in the order of the summands of the certificate. -/
def blocks : List (RetractBlock ℤ (intAway 2) structureA3) :=
  let read := retractBlockOfExport (finOfNat? 3) (Int.castRingHom (intAway 2)) cert
  [read Cube0.cert Cube0.base 0 16 (include_str "Sl4Omega2MinimalCone/block_0.json"),
   read Cube1.cert Cube1.base 16 33 (include_str "Sl4Omega2MinimalCone/block_1.json"),
   read Cube2.cert Cube2.base 33 50 (include_str "Sl4Omega2MinimalCone/block_2.json"),
   read Cube3.cert Cube3.base 50 67 (include_str "Sl4Omega2MinimalCone/block_3.json"),
   read Cube4.cert Cube4.base 67 84 (include_str "Sl4Omega2MinimalCone/block_4.json"),
   read Cube5.cert Cube5.base 84 100 (include_str "Sl4Omega2MinimalCone/block_5.json")]

/-- The certificate is a cone over retracts of the six cubes. This is a compiled evaluation: it
depends on an axiom that `native_decide` adds for it. -/
theorem check_retractCone : checkRetractCone (Int.castRingHom (intAway 2))
    ((θ₀).map (Int.castRingHom (intAway 2))) structureA3 cert blocks = true := by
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

/-- **The projective resolution of the cup module of the state `R 2 3 1 2 R` over every commutative
ring in which `2` and the parameters are units**, by the cone over retracts of the cubes.

It depends on the `native_decide` axioms of `check_cert` and `check_retractCone`, and on those of
the six cubes. -/
theorem exists_projectiveResolution {R : Type v} [CommRing R] (h2 : IsUnit ((2 : ℕ) : R))
    {θ : KLRWParams R (SimpleGraph.pathGraph 3)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ (ρ ρ' : KLRWRescaling R (SimpleGraph.pathGraph 3)) (hρ : ρ.IsCompatible _ θ),
      ρ.IsInverse ρ' ∧
      ∃ Q : ProjectiveResolution (ModuleCat.of (KLRWAlg θ structureA3)
          (Submodule.span (KLRWAlg θ structureA3)
            {(Submodule.Quotient.mk (idemMorph θ Cube0.base) : KLRWAlg θ structureA3 ⧸
              (TwoSidedIdeal.span {violatedIdem θ structureA3}).asIdeal)})),
        Q.complex = leftChainComplex
          (((cert.toIdempotentSumComplexOfCheck _ structureA3 check_cert).map
            (KLRWCat.baseChange (intAwayLift two_ne_zero h2) _)).map (KLRWCat.rescale hρ)) :=
  exists_projectiveResolution_of_isUnit_natCast (SimpleGraph.isAcyclic_pathGraph 3) check_cert
    check_cubes_cert check_cubes check_retractCone two_ne_zero h2 (by decide +kernel) ⟨0, by decide⟩
    (by decide +kernel) hr ht hu

/-- **The resolution over every `ℚ`-algebra**, for all parameters that are units: the number `2`
is a unit there. It depends on the `native_decide` axioms of `exists_projectiveResolution`. -/
theorem nonempty_projectiveResolution_of_algebraRat {R : Type v} [CommRing R] [Algebra ℚ R]
    {θ : KLRWParams R (SimpleGraph.pathGraph 3)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Nonempty (ProjectiveResolution (ModuleCat.of (KLRWAlg θ structureA3)
      (Submodule.span (KLRWAlg θ structureA3)
        {(Submodule.Quotient.mk (idemMorph θ Cube0.base) : KLRWAlg θ structureA3 ⧸
          (TwoSidedIdeal.span {violatedIdem θ structureA3}).asIdeal)}))) :=
  let ⟨_, _, _, _, Q, _⟩ :=
    exists_projectiveResolution (isUnit_natCast_of_algebraRat two_ne_zero) hr ht hu
  ⟨Q⟩

end KLRW.Certificate.Sl4Omega2MinimalConeAway
