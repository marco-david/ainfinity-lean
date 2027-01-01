/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.OfList
public import KLRW.Placement.ProductComplex

/-! # Examples of placements

Small examples for the placing map and for the product of diagrams in two windows, in type `A₂` (the
vertices `0` and `1` of `SimpleGraph.pathGraph 2` are the colours `1` and `2`). The conditions of
the placements are decided, and the placed words are computed.

* `KLRW.Placement.Examples.oneWindow`: two black strands `1 2` between the fixed strands
  `red₁ 1` on the left and `2 red₂` on the right.
* `KLRW.Placement.Examples.twoWindows`: the states `red₁ x red₂ y` for the states `x` of the black
  strands `1 2` and the states `y` of the black strands `1 1`.
-/

@[expose] public section

namespace KLRW.Placement.Examples

open SimpleGraph

variable {S : Type*} [CommRing S] (θ : KLRWParams S (pathGraph 2))

/-- The black strands `α₁ + α₂`, without red strands. -/
def structure12 : KLRWStructure (pathGraph 2) 0 where
  blackStrands := simpleRoot _ 0 + simpleRoot _ 1
  redStrands := ![]

/-- The black strands `2α₁`, without red strands. -/
def structure11 : KLRWStructure (pathGraph 2) 0 where
  blackStrands := 2 • simpleRoot _ 0
  redStrands := ![]

/-- The state `1 2`. -/
def state12 : KLRWObject structure12 := .ofList [.black 0, .black 1] (by decide +kernel)

/-- The state `1 1`. -/
def state11 : KLRWObject structure11 := .ofList [.black 0, .black 0] (by decide +kernel)

/-! ## One window -/

/-- The black strands `2α₁ + 2α₂` and two red strands with the labels `ω₁` and `ω₂`. -/
def structure1122 : KLRWStructure (pathGraph 2) 2 where
  blackStrands := 2 • simpleRoot _ 0 + 2 • simpleRoot _ 1
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 1]

/-- The states `red₁ 1 x 2 red₂` for the states `x` of the black strands `1 2`. -/
def oneWindow : Placement structure12 structure1122 :=
  .ofList [.red 0, .black 0] [.black 1, .red 1] Fin.elim0 (fun m => m.elim0) (by decide +kernel)
    (by decide +kernel)

example : (oneWindow.obj state12).toList =
    [.red 0, .black 0, .black 0, .black 1, .black 1, .red 1] := by
  decide +kernel

/-- The crossing of the two strands and a dot on the strand `2` are placed at the positions `2` and
`3`. -/
example : oneWindow.hom θ (wordMorph θ state12 [.cross ⟨0, by decide⟩, .dot ⟨1, by decide⟩]) =
    wordMorph θ (oneWindow.obj state12) [.cross ⟨2, by decide⟩, .dot ⟨3, by decide⟩] :=
  oneWindow.hom_wordMorph θ _ _

/-! ## Two windows -/

/-- The black strands `3α₁ + α₂` and two red strands with the labels `ω₁` and `ω₂`. -/
def structure1112 : KLRWStructure (pathGraph 2) 2 where
  blackStrands := 3 • simpleRoot _ 0 + simpleRoot _ 1
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 1]

/-- The states `red₁ x red₂ y` for the states `x` of the black strands `1 2` and the states `y` of
the black strands `1 1`. -/
def twoWindows : BiPlacement structure12 structure11 structure1112 :=
  .ofList [.red 0] [.red 1] [] Fin.elim0 Fin.elim0 (fun m => m.elim0) (fun m => m.elim0)
    (by decide +kernel) (by decide +kernel)

example : (twoWindows.obj state12 state11).toList =
    [.red 0, .black 0, .black 1, .red 1, .black 0, .black 0] := by
  decide +kernel

/-- The crossing in the first window next to a crossing after a dot in the second one. -/
example : twoWindows.tmul θ (wordMorph θ state12 [.cross ⟨0, by decide⟩])
      (wordMorph θ state11 [.cross ⟨0, by decide⟩, .dot ⟨0, by decide⟩]) =
    wordMorph θ (twoWindows.obj state12 state11)
      [.cross ⟨1, by decide⟩, .cross ⟨4, by decide⟩, .dot ⟨4, by decide⟩] :=
  twoWindows.tmul_wordMorph θ _ _ _ _

end KLRW.Placement.Examples
