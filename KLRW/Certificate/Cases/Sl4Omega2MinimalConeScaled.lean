/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Cases.Sl4Omega2MinimalCone
public import KLRW.Certificate.Cases.Sl4Omega2MinimalConeAway
public import KLRW.Certificate.RetractConeScaled
public import KLRW.Certificate.RetractConeParams
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cases.Sl4Omega2MinimalCone
meta import KLRW.Certificate.Cases.Sl4Omega2MinimalConeAway
meta import KLRW.Certificate.RetractConeScaled
meta import KLRW.Certificate.IntAway

/-! # The cup module for `sl₄`, `ω₂`: retracts of cubes, from integers with scaled rows

The KLRW algebra of type `A₃` and the cup module of the state `R 2 3 1 2 R`, as in
`KLRW/Certificate/Cases/Sl4Omega2MinimalCone.lean`: a complex with 100 summands and 426 components,
whose blocks are retracts of the six cubes of `KLRW/Certificate/Cases/Sl4Omega2Cubes.lean`. The
cubes are checked over `ℤ`. The data is meant to be minimal; this is not checked here.

The data has integral coefficients and a scale for every row
(`KLRW/Certificate/RetractConeScaled.lean`). The rows divided by their scales are a certificate over
`ℤ[1 / 2]`, which is checked as in `Sl4Omega2MinimalConeAway.lean`.

* `cert_eq`: the divided data is the certificate of `Sl4Omega2MinimalConeAway.lean`, which was read
  from rational coefficients.
* `mapCoeff_cert`: its image over `ℚ` is the certificate of `Sl4Omega2MinimalCone.lean`. So the
  three files are about the same complex.
* `exists_projectiveResolution`: the resolution over every commutative ring in which `2` and the
  parameters are units, from this data.

**The checks are compiled evaluations** (`native_decide`): all theorems of this file depend on the
axioms that `native_decide` adds for them, that is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`minimal.json`, `block_0.json`, …, `block_5.json`):

`5542233a726716eb92137b6da8b1cef05e4f6a87dc30860e78cd96512a345548`
`58d741471e805afcb3b66073c37e419be7edb2d422f2e8e1a18e224e3a9a9e08`
`3d80171bcacffa17f3b6cfb982f0c2e7551599441e9bb13c0edc86e98c30df43`
`291b889d0d61bee76dd67aeb39d3c5ef52b701971571d80edf920da9bb92fe99`
`f42666d5e367afc7ea97f0ccfe377aefa539157ebc87f652a3afdee049c3744b`
`e2e79de20d4d7b1eb66e3ecf3bf1d9a0c9cd3312989a3284f6694bfa4a44e5d3`
`ba2753452b355e5b05234862c467a18c4d8df9c995c229096ff2e7cf6cb85861`

-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2MinimalConeScaled

open CategoryTheory Sl4Omega2 Sl4Omega2Cubes

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₀" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The integral certificate, before the rows are divided. -/
def scaledCert : RawCertificate ℤ (Fin 3) 2 :=
  certificateOfExport (finOfNat? 3) (include_str "Sl4Omega2MinimalConeScaled/minimal.json")

/-- The scales of the summands. -/
def scales : List ℤ :=
  scalesOfExport "scales" (include_str "Sl4Omega2MinimalConeScaled/minimal.json")

/-- The certificate over `ℤ[1 / 2]`: the rows of `scaledCert` divided by their scales. -/
def cert : RawCertificate (intAway 2) (Fin 3) 2 := scaledCert.divRows 2 scales

/-- The divided certificate is the one that was read from rational coefficients. This is a compiled
evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem cert_eq : cert = Sl4Omega2MinimalConeAway.cert := by
  native_decide

/-- The certificate over `ℤ[1 / 2]` is the one over `ℚ`: the coefficients agree in `ℚ`. This is a
compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem mapCoeff_cert : cert.mapCoeff (intAway 2).subtype = Sl4Omega2MinimalCone.cert := by
  native_decide

/-- The certificate passes the check, since it is the one of `Sl4Omega2MinimalConeAway.lean`
(`cert_eq`). It depends on the `native_decide` axioms of that check and of `cert_eq`. -/
theorem check_cert : cert.check ((θ₀).map (Int.castRingHom (intAway 2))) structureA3 = true :=
  cert_eq ▸ Sl4Omega2MinimalConeAway.check_cert

/-- The block `lo, …, hi - 1` of the cube `cube`, read from the JSON text `s` with integral
coefficients, with its rows divided by their scales. -/
def readBlock (cube : RawCertificate ℤ (Fin 3) 2) (state : KLRWObject structureA3) (lo hi : ℕ)
    (s : String) : RetractBlock ℤ (intAway 2) structureA3 :=
  (retractBlockOfExport (finOfNat? 3) (RingHom.id ℤ) scaledCert cube state lo hi s).divRows 2
    scales (scalesOfExport "cube_scales" s)

/-- The six blocks, in the order of the summands of the certificate. -/
def blocks : List (RetractBlock ℤ (intAway 2) structureA3) :=
  [readBlock Cube0.cert Cube0.base 0 16 (include_str "Sl4Omega2MinimalConeScaled/block_0.json"),
   readBlock Cube1.cert Cube1.base 16 33 (include_str "Sl4Omega2MinimalConeScaled/block_1.json"),
   readBlock Cube2.cert Cube2.base 33 50 (include_str "Sl4Omega2MinimalConeScaled/block_2.json"),
   readBlock Cube3.cert Cube3.base 50 67 (include_str "Sl4Omega2MinimalConeScaled/block_3.json"),
   readBlock Cube4.cert Cube4.base 67 84 (include_str "Sl4Omega2MinimalConeScaled/block_4.json"),
   readBlock Cube5.cert Cube5.base 84 100 (include_str "Sl4Omega2MinimalConeScaled/block_5.json")]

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
ring in which `2` and the parameters are units**, from integral data with scaled rows.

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

end KLRW.Certificate.Sl4Omega2MinimalConeScaled
