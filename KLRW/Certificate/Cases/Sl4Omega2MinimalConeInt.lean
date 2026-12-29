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

/-! # The cup module for `sl₄`, `ω₂`: retracts of cubes, over all commutative rings

The KLRW algebra of type `A₃` and the cup module of the state `R 2 3 1 2 R`, as in
`KLRW/Certificate/Cases/Sl4Omega2MinimalCone.lean`: a complex with 100 summands and 426 components,
whose blocks are retracts of the six cubes of `KLRW/Certificate/Cases/Sl4Omega2Cubes.lean`. The
cubes are checked over `ℤ`. The data is meant to be minimal; this is not checked here.

Here the summands are not rescaled, and all coefficients are integers. So the data is checked over
`ℤ`, and the resolution exists over every commutative ring.

* `exists_projectiveResolution`: **the resolution over every commutative ring in which the
  parameters are units**.

**The checks are compiled evaluations** (`native_decide`): all theorems of this file depend on the
axioms that `native_decide` adds for them, that is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`minimal.json`, `block_0.json`, …, `block_5.json`):

`ccf8c70e568ca06b60d317424adc1e4ed218381538d3a9f6f38bf3080e5d8410`
`3e0dfc1ad4e61ca3c83780cdc449b1190dffbf4a7f2eca6240b9103bc6c54dcf`
`88428a08ae3ce88d56bc662a6b0347397552343cd1ea98b7f124b1c7dcd84703`
`2a9202569de0e13b686bbcf9d3a5239bf32d3e36b792e451ef93008f5b67391b`
`057d3be69b3d1630f3efed9027117075a2f8c92ba01be3664b7516cd6ca393d7`
`d1928f3bee448bedb592f505b79f6a5aa26cb49e2b2f70a13060baf687879a92`
`5906683e8977ef8e56438797f48824414b3ebd8f6359596eb42e33a892ffcb73`

-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2MinimalConeInt

open CategoryTheory Sl4Omega2 Sl4Omega2Cubes

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₀" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

klrw_certificate "Sl4Omega2MinimalConeInt/minimal.json" for structureA3
  with (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)).map (RingHom.id ℤ)

/-- The six blocks, in the order of the summands of the certificate. -/
def blocks : List (RetractBlock ℤ ℤ structureA3) :=
  let read := retractBlockOfExport (finOfNat? 3) (RingHom.id ℤ) cert
  [read Cube0.cert Cube0.base 0 16 (include_str "Sl4Omega2MinimalConeInt/block_0.json"),
   read Cube1.cert Cube1.base 16 33 (include_str "Sl4Omega2MinimalConeInt/block_1.json"),
   read Cube2.cert Cube2.base 33 50 (include_str "Sl4Omega2MinimalConeInt/block_2.json"),
   read Cube3.cert Cube3.base 50 67 (include_str "Sl4Omega2MinimalConeInt/block_3.json"),
   read Cube4.cert Cube4.base 67 84 (include_str "Sl4Omega2MinimalConeInt/block_4.json"),
   read Cube5.cert Cube5.base 84 100 (include_str "Sl4Omega2MinimalConeInt/block_5.json")]

/-- The certificate is a cone over retracts of the six cubes. This is a compiled evaluation: it
depends on an axiom that `native_decide` adds for it. -/
theorem check_retractCone : checkRetractCone (RingHom.id ℤ)
    ((θ₀).map (RingHom.id ℤ)) structureA3 cert blocks = true := by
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
ring in which the parameters are units**, by the cone over retracts of the cubes.

It depends on the `native_decide` axioms of `check_cert` and `check_retractCone`, and on those of
the six cubes. -/
theorem exists_projectiveResolution {R : Type v} [CommRing R]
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
            (KLRWCat.baseChange (Int.castRingHom R) _)).map (KLRWCat.rescale hρ)) :=
  exists_projectiveResolution_of_checkRetractCone_int (SimpleGraph.isAcyclic_pathGraph 3) check_cert
    check_cubes_cert check_cubes check_retractCone (by decide +kernel) ⟨0, by decide⟩
    (by decide +kernel) hr ht hu

end KLRW.Certificate.Sl4Omega2MinimalConeInt
