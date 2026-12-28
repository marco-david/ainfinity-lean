/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.TypeA
public import KLRW.KLRWObjects

/-! # The structure of the cup state of `𝔰𝔩₄` with `ω₂`

The KLRW structure of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands labeled by
the fundamental weight `ω₂`, and its weight. The certificate `KLRW/Certificate/Cases/Sl4Omega2.lean`
and the theorems for this structure that need no certificate (`KLRW/Standard/Cases.lean`) both use
it. Nothing here is a compiled evaluation: the kernel evaluates the weight.

## Main definitions

* `KLRW.Certificate.Sl4Omega2.structureA3`: the structure.

## Main statements

* `KLRW.Certificate.Sl4Omega2.weight_structureA3`: its weight is zero.
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2

open SimpleGraph

/-- The KLRW structure of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands
labeled `ω₂`. -/
def structureA3 : KLRWStructure (pathGraph 3) 2 where
  blackStrands := simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2
  redStrands _ := fundamentalWeight _ 1

/-- The structure of the cup state of `𝔰𝔩₄` with `ω₂` has weight zero. -/
theorem weight_structureA3 : structureA3.weight = 0 := by decide +kernel

end KLRW.Certificate.Sl4Omega2
