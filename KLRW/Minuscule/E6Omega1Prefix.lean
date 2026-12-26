/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.TypeE
public import KLRW.Minuscule.Check
public import KLRW.Minuscule.FarClassCheck
public import KLRW.Minuscule.Rank

/-! # A minuscule state with one red strand, for `E₆` and `ω₁`

The state with the red strand `ω₁` on the left, followed by the black strands `1 3 4 5 6 2 4 5 3`
(labels as in Bourbaki). The labels `3`, `4` and `5` occur twice. The black strands are the first
nine of `1 3 4 5 6 2 4 5 3 4 1 3 2 4 5 6`, a state of the far class of the cup state of
`KLRW/Certificate/E6Omega1Presentation.lean` (this is not proved here), and a path from the weight
`ω₁` to another weight of the minuscule representation with the highest weight `ω₁`.

The last strand is black, so the state is violated, and the quotient `A e_X / A f A e_X` by the
violated idempotent `f` is zero. Its far class is homogeneous, so the KLRW algebra acts on the free
module on this class (`KLRW.homogeneousRep`), for every commutative ring and all parameters. The
kernel evaluates the check that the state is minuscule and the number of states of the class.

## Main statements

* `KLRW.Certificate.E6Omega1Prefix.isMinuscule_prefixObject`: the state is minuscule.
* `KLRW.Certificate.E6Omega1Prefix.isHomogeneousClass_prefixObject`: its far class is homogeneous.
* `KLRW.Certificate.E6Omega1Prefix.card_isFarReachable_prefixObject`: its far class has `12`
  states.
-/

@[expose] public section

namespace KLRW.Certificate.E6Omega1Prefix

open KLRW.Straightening

/-- The KLRW structure of type `E₆` with the black strands `α₁ + α₂ + 2α₃ + 2α₄ + 2α₅ + α₆` and
one red strand labeled `ω₁`. -/
def structurePrefix : KLRWStructure (dynkinE 6) 1 where
  blackStrands := simpleRoot _ 0 + simpleRoot _ 1 + 2 • simpleRoot _ 2 + 2 • simpleRoot _ 3 +
    2 • simpleRoot _ 4 + simpleRoot _ 5
  redStrands := ![fundamentalWeight _ 0]

/-- The state with the red strand `ω₁` and the black strands `1 3 4 5 6 2 4 5 3`. -/
def prefixState : List (StrandData (Fin 6) 1) :=
  [.red 0, .black 0, .black 2, .black 3, .black 4, .black 5, .black 1, .black 3, .black 4,
    .black 2]

/-- The list `prefixState` is a state of the structure. -/
theorem isValid_prefixState : RawState.isValid structurePrefix prefixState = true := by
  decide +kernel

/-- The object of the state `prefixState`. -/
def prefixObject : KLRWObject structurePrefix := KLRWObject.ofList prefixState isValid_prefixState

/-- The state with the red strand `ω₁` and the black strands `1 3 4 5 6 2 4 5 3` is minuscule. -/
theorem isMinuscule_prefixObject : prefixObject.IsMinuscule :=
  KLRWObject.isMinuscule_ofList _ (by decide +kernel)

/-- The far class of `prefixObject` is a homogeneous set of states. So `KLRW.homogeneousRep` is an
action of the KLRW algebra on the free module on this class. -/
theorem isHomogeneousClass_prefixObject : IsHomogeneousClass {Y | prefixObject.IsFarReachable Y} :=
  isMinuscule_prefixObject.isHomogeneousClass (.inr rfl)

/-- The far class of `prefixObject` has `12` states. -/
theorem card_isFarReachable_prefixObject :
    Nat.card {Y // prefixObject.IsFarReachable Y} = 12 := by
  rw [KLRWObject.card_isFarReachable, prefixObject, KLRWObject.toList_ofList]
  decide +kernel

end KLRW.Certificate.E6Omega1Prefix
