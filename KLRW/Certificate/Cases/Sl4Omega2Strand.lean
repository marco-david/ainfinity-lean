/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cases.Sl4Omega2Structure
public import KLRW.Certificate.Strand.Json
meta import KLRW.Certificate.Cases.Sl4Omega2Structure
meta import KLRW.Certificate.Strand.Json

/-! # The cup module for `sl₄`, `ω₂`: blocks built one strand at a time

The KLRW algebra of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands labeled `ω₂`,
as in `KLRW/Certificate/Cases/Sl4Omega2.lean`, over `ℤ` with all parameters equal to `1`, and the
cup module of the state `R 2 3 1 2 R`. This is the test case for
`KLRW/Certificate/Strand/RawBlockCone.lean`.

* `blockCone` is the data. The six states are those of `KLRW/Certificate/Cases/Sl4Omega2Cubes.lean`.
  Their blocks have 14, 15, 15, 15, 15 and 14 summands. They come from two towers of four steps,
  for the words `2 3 1 2` and `2 1 3 2`, and the whole complex has 88 summands.
* `check_blocks`, `check_blockCone`: the tests of the blocks and of the whole complex.
* `exists_projectiveResolution`: **the complex is the complex of a projective resolution of the cup
  module.** There is no witness of exactness.
* `exists_projectiveResolution_of_blocks`: a projective resolution with the same 88 summands exists,
  from `check_blocks` and the list of states alone. The matrices between different blocks and
  `check_blockCone` are not used.

The theorems do not say that the resolutions are minimal.

The file `Sl4Omega2Strand/blocks.json` is written by
`python3 scripts/klrw_strand_blocks.py A 3 2 "W2 V2 V1 V3 V2 W2" --out
KLRW/Certificate/Cases/Sl4Omega2Strand/blocks.json`. The script is not trusted: the theorems are
about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): the declarations `check_blocks`,
`check_blockCone`, `cupState_mem`, `checkNamedStates_blocks`, `complex`,
`exists_projectiveResolution`, `exists_projectiveResolution_of_blocks` and the controls
`check_blockCone_dropLast` and `check_blockCone_neg` depend on the axioms that `native_decide` adds
for these evaluations, that is, on the correctness of the Lean compiler. The kernel cannot evaluate
these checks: the straightening is defined by well-founded recursion.

Lake does not track the data file. Its SHA-256 hash is recorded here, so that this module is rebuilt
when the data is regenerated:
`9f255af43c55944088317ad404b859bc0b9796e9fa014a53117297e284e33d43`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Strand

open CategoryTheory Sl4Omega2

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The data: the two towers, the blocks of the six states and the matrices between them. -/
def blockCone : RawBlockCone ℤ structureA3 :=
  blockConeOfString (finOfNat? 3) (include_str "Sl4Omega2Strand/blocks.json")

/-- The state `R 2 3 1 2 R` of the cup module. -/
def cupState : KLRWObject structureA3 :=
  .ofList [.red 0, .black 1, .black 2, .black 0, .black 1, .red 1] (by decide +kernel)

/-- The two towers and the retract of every block pass their tests. This is a compiled evaluation:
it depends on an axiom that `native_decide` adds for it. -/
theorem check_blocks : ∀ b ∈ blockCone.blocks,
    checkTower θ₁ (structureA3.redStrands 0) b.fst = true ∧
      checkTower θ₁ (structureA3.redStrands 1) b.snd = true ∧ b.check θ₁ = true := by
  native_decide

/-- The whole complex passes its test. This is a compiled evaluation: it depends on an axiom that
`native_decide` adds for it. -/
theorem check_blockCone : blockCone.check θ₁ = true := by
  native_decide

/-- The state of the cup module is the state of a block. This is a compiled evaluation: it depends
on an axiom that `native_decide` adds for it. -/
theorem cupState_mem : cupState ∈ blockCone.blocks.map (·.state) := by
  native_decide

/-- The complex of the certificate. It depends on the `native_decide` axiom of `check_blockCone`. -/
noncomputable def complex : IdempotentSumComplex (KLRWCat θ₁ structureA3) :=
  RawBlockCone.complexOfCheck check_blockCone

/-- **The projective resolution of the cup module of the state `R 2 3 1 2 R`**: its complex is the
complex of projective left modules of the certificate. It depends on the `native_decide` axioms of
`check_blocks`, `check_blockCone` and `cupState_mem`. -/
theorem exists_projectiveResolution :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3)
        (Submodule.span (KLRWAlg θ₁ structureA3)
          {(Submodule.Quotient.mk (idemMorph θ₁ cupState) : KLRWAlg θ₁ structureA3 ⧸
            (TwoSidedIdeal.span {violatedIdem θ₁ structureA3}).asIdeal)})),
      R.complex = leftChainComplex complex :=
  RawBlockCone.exists_projectiveResolution (fun _ => isUnit_one) (fun _ => isUnit_one)
    (fun _ => isUnit_one) weight_structureA3 check_blocks check_blockCone cupState_mem
    (by decide +kernel)

/-- The states of the blocks are a complete list of named states. This is a compiled evaluation: it
depends on an axiom that `native_decide` adds for it. -/
theorem checkNamedStates_blocks : checkNamedStates (blockCone.blocks.map (·.state)) = true := by
  native_decide

/-- **A projective resolution from the blocks alone**: the cup module of the state `R 2 3 1 2 R` has
a projective resolution whose 88 summands are those of the six blocks, with the degrees raised by
the length of the last part of the state. The matrices between different blocks are not used. It
depends on the `native_decide` axioms of `check_blocks`, `checkNamedStates_blocks` and
`cupState_mem`. -/
theorem exists_projectiveResolution_of_blocks :
    ∃ (T : IdempotentSumComplex (KLRWCat θ₁ structureA3)) (t : T.ι → ℕ),
      IsNumbering t (RawBlockCone.cert ⟨blockCone.blocks, []⟩).summands.length ∧
      (∀ a, ∃ s, (RawBlockCone.cert ⟨blockCone.blocks, []⟩).summands[t a]? = some s ∧
        T.deg a = s.hdeg ∧ leftIdem T a = s.idem.leftInterp θ₁ structureA3) ∧
      ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ structureA3)
          (Submodule.span (KLRWAlg θ₁ structureA3)
            {(Submodule.Quotient.mk (idemMorph θ₁ cupState) : KLRWAlg θ₁ structureA3 ⧸
              (TwoSidedIdeal.span {violatedIdem θ₁ structureA3}).asIdeal)})),
        R.complex = leftChainComplex T :=
  RawBlockCone.exists_projectiveResolution_of_blocks (fun _ => isUnit_one) (fun _ => isUnit_one)
    (fun _ => isUnit_one) weight_structureA3 check_blocks checkNamedStates_blocks cupState_mem
    (by decide +kernel)

/-! ## Negative controls -/

/-- The data without the last block are still a complex, but the states are not a complete list, and
the test fails. This is a compiled evaluation: it depends on an axiom that `native_decide` adds for
it. -/
theorem check_blockCone_dropLast :
    let c : RawBlockCone ℤ structureA3 := { blockCone with
      blocks := blockCone.blocks.dropLast
      maps := blockCone.maps.filter (·.1 ≠ 5) }
    c.cert.checkIsComplex θ₁ structureA3 = true ∧ c.check θ₁ = false := by
  native_decide

/-- If the second block is multiplied by `-1`, then the data are still a complex, but its components
in the lowest degree are not the prescribed ones, and the test fails. This is a compiled evaluation:
it depends on an axiom that `native_decide` adds for it. -/
theorem check_blockCone_neg :
    let c : RawBlockCone ℤ structureA3 := { blockCone with
      maps := blockCone.maps.map fun m => if m.1 = 1 ∨ m.2.1 = 1 then
        (m.1, m.2.1, m.2.2.map fun u => { u with elt := u.elt.smul (-1) }) else m }
    c.cert.checkIsComplex θ₁ structureA3 = true ∧ c.check θ₁ = false := by
  native_decide

end KLRW.Certificate.Sl4Omega2Strand
