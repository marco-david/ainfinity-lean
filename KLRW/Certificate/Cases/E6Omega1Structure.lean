/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.TypeE
public import KLRW.Straightening.RawObject

/-! # The cup state of `E₆` with `ω₁`

The KLRW structure of type `E₆` with the black strands `2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆` and two
red strands labeled `ω₁` and `ω₆`, its cup state, and the object of this state. The presentation of
the cup module by a certificate (`KLRW/Certificate/Cases/E6Omega1Presentation.lean`) and the
theorems that need no certificate (`KLRW/Minuscule/TypeE.lean`) both use them. Nothing here is a
compiled evaluation: the kernel evaluates that the cup state is a state of the structure.

The command `klrw_presentation` declares `isValid_cupState` and `cupObject` in a namespace that does
not have them. They have the type and the value that it gives them, so it uses these.

## Main definitions

* `KLRW.Certificate.E6Omega1Presentation.structureE6`: the structure.
* `KLRW.Certificate.E6Omega1Presentation.cupState`: the cup state, as a list of strands.
* `KLRW.Certificate.E6Omega1Presentation.cupObject`: the object of the cup state.

## Main statements

* `KLRW.Certificate.E6Omega1Presentation.isValid_cupState`: the cup state is a state of the
  structure.
-/

@[expose] public section

namespace KLRW.Certificate.E6Omega1Presentation

open KLRW.Straightening

/-- The KLRW structure of type `E₆` with the black strands
`2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆` and two red strands labeled `ω₁` and `ω₆`. -/
def structureE6 : KLRWStructure (dynkinE 6) 2 where
  blackStrands := 2 • simpleRoot _ 0 + 2 • simpleRoot _ 1 + 3 • simpleRoot _ 2 +
    4 • simpleRoot _ 3 + 3 • simpleRoot _ 4 + 2 • simpleRoot _ 5
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 5]

/-- The cup state: the red strand `ω₁`, the black strands `1 3 4 2 5 4 3 1 6 5 4 2 3 4 5 6`,
and the red strand `ω₆`. -/
def cupState : List (StrandData (Fin 6) 2) :=
  [.red 0, .black 0, .black 2, .black 3, .black 1, .black 4, .black 3, .black 2, .black 0,
    .black 5, .black 4, .black 3, .black 1, .black 2, .black 3, .black 4, .black 5, .red 1]

/-- The cup state is a state of the structure. -/
theorem isValid_cupState : RawState.isValid structureE6 cupState = true := by decide +kernel

/-- The object of the cup state of `E₆` with `ω₁`. -/
def cupObject : KLRWObject structureE6 := KLRWObject.ofList cupState isValid_cupState

end KLRW.Certificate.E6Omega1Presentation
