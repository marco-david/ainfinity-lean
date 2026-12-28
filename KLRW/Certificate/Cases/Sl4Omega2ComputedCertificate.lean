/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeA

/-! # The certificate of the cup module for `sl₄`, `ω₂`, computed from the state

The certificate `cert` of `KLRW/Certificate/Cases/Sl4Omega2Computed.lean`, with its structure
`structureA3`, its check `check_cert` and the state `cupState`, without the witnesses of exactness.
So a file that uses only the certificate does not wait for the check of the resolution. The complex
is computed from the type and the state alone (`scripts/klrw_complex.py`). It has 100 summands and
435 components of the differential. The script is not trusted: the theorems are about the data that
Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): `cert_summands_length`, `check_cert` and
`complex` depend on the axioms that `native_decide` adds, that is, on the correctness of the Lean
compiler.

Lake does not track the data file. Its SHA-256 hash is recorded here, so that this module is
rebuilt when the data is regenerated (`complex.json`):
`58d05bd670ece090853ef88adbd33c142b87fc3718b2c3e000276bf5210fa8fd`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Computed

open KLRW

klrw_complex "Sl4Omega2Computed/complex.json" for "A3_w2" at "W2 V2 V1 V3 V2 W2"

/-- The KLRW structure of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands
labeled `ω₂`. -/
def structureA3 : KLRWStructure (SimpleGraph.pathGraph 3) 2 where
  blackStrands := simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2
  redStrands := ![fundamentalWeight _ 1, fundamentalWeight _ 1]

klrw_certificate "Sl4Omega2Computed/complex.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state of the first summand of the complex: the black strands `2, 1, 3, 2` between the
two red strands. -/
def cupState : List (StrandData (Fin 3) 2) :=
  [.red 0, .black 1, .black 0, .black 2, .black 1, .red 1]

end KLRW.Certificate.Sl4Omega2Computed
