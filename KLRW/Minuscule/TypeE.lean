/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.E6Omega1Presentation
public import KLRW.Minuscule.Check
public import KLRW.Minuscule.HeapCheck
public import KLRW.Minuscule.Presentation

/-! # The cup states of type `E` are minuscule

The cup states of the minuscule weights of type `E`, the weight `ω₁` of `E₆` and the weight `ω₇`
of `E₇`, are minuscule states. So the theorems of `KLRW/Minuscule/Presentation.lean` hold for
them, over every commutative ring and for all parameters that are units:

* `KLRW.KLRWObject.IsMinuscule.cokernelEquiv`: the cup module `A e_X / A f A e_X` is presented by
  every family of exits of the far class of the cup state `X` that generates;
* `KLRW.KLRWObject.IsMinuscule.pairCokernelEquiv`: in particular, it is presented by one exit for
  each pair of strands that some exit crosses, that is, for each covering pair of the heap of `X`
  (`KLRW.KLRWObject.Exit.mem_range_pair_iff`);
* `KLRW.KLRWObject.IsMinuscule.exists_sub_mem_span_violatedIdem`: the right module `e_X A` is
  spanned modulo `A f A` by one isomorphism from each state of the far class;
* `KLRW.KLRWObject.IsMinuscule.mem_span_violatedIdem_of_not_isFarReachable`: the morphisms to `X`
  from the states outside the class lie in `A f A`.

That a state is minuscule is a computation on its list of strands
(`KLRW/Minuscule/Check.lean`), and so is the number of pairs of strands that the exits cross
(`KLRW/Minuscule/HeapCheck.lean`). The kernel evaluates both. Nothing here is a compiled evaluation,
and nothing is read from a data file. For `E₆` the state is the one of the certificate
`KLRW/Certificate/E6Omega1Presentation.lean`, which proves the case of the ring `ℤ` with all
parameters `1`, with `22` relations as well. For `E₇` the algebra has `29` strands.

## Main statements

* `KLRW.Certificate.E6Omega1Presentation.isMinuscule_cupObject`: the cup state of `E₆` with `ω₁`
  is minuscule.
* `KLRW.Certificate.E7Omega7.isMinuscule_cupObject`: the cup state of `E₇` with `ω₇` is minuscule.
* `KLRW.Certificate.E6Omega1Presentation.card_range_pair_cupObject`: the exits of the far class of
  the cup state of `E₆` with `ω₁` have `22` pairs of strands, so the cup module is presented by
  `22` relations.
* `KLRW.Certificate.E7Omega7.card_range_pair_cupObject`: the exits of the far class of the cup
  state of `E₇` with `ω₇` have `38` pairs of strands, so the cup module is presented by `38`
  relations.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

namespace E6Omega1Presentation

/-- The cup state of `E₆` with `ω₁` is a minuscule state. -/
theorem isMinuscule_cupObject : cupObject.IsMinuscule :=
  KLRWObject.isMinuscule_ofList _ (by decide +kernel)

/-- The exits of the far class of the cup state of `E₆` with `ω₁` have `22` pairs of strands: the
covering pairs of the heap of the cup state. -/
theorem card_range_pair_cupObject :
    Nat.card (Set.range (KLRWObject.Exit.pair (X := cupObject))) = 22 := by
  rw [KLRWObject.Exit.card_range_pair, cupObject, KLRWObject.toList_ofList]
  decide +kernel

end E6Omega1Presentation

namespace E7Omega7

/-- The KLRW structure of type `E₇` with the black strands
`2α₁ + 3α₂ + 4α₃ + 6α₄ + 5α₅ + 4α₆ + 3α₇` and two red strands labeled `ω₇`. -/
def structureE7 : KLRWStructure (dynkinE 7) 2 where
  blackStrands := 2 • simpleRoot _ 0 + 3 • simpleRoot _ 1 + 4 • simpleRoot _ 2 +
    6 • simpleRoot _ 3 + 5 • simpleRoot _ 4 + 4 • simpleRoot _ 5 + 3 • simpleRoot _ 6
  redStrands := ![fundamentalWeight _ 6, fundamentalWeight _ 6]

/-- The cup state of `E₇` with `ω₇`: a red strand `ω₇`, the black strands
`7 6 5 4 2 3 1 4 3 5 4 2 6 5 4 3 1 7 6 5 4 2 3 4 5 6 7`, and a red strand `ω₇`. The black
strands are a path from the weight `ω₇` to the weight `-ω₇`. -/
def cupState : List (StrandData (Fin 7) 2) :=
  [.red 0, .black 6, .black 5, .black 4, .black 3, .black 1, .black 2, .black 0, .black 3,
    .black 2, .black 4, .black 3, .black 1, .black 5, .black 4, .black 3, .black 2, .black 0,
    .black 6, .black 5, .black 4, .black 3, .black 1, .black 2, .black 3, .black 4, .black 5,
    .black 6, .red 1]

/-- The cup state is a state of the structure. -/
theorem isValid_cupState : RawState.isValid structureE7 cupState = true := by decide +kernel

/-- The object of the cup state of `E₇` with `ω₇`. -/
def cupObject : KLRWObject structureE7 := KLRWObject.ofList cupState isValid_cupState

/-- The cup state of `E₇` with `ω₇` is a minuscule state. -/
theorem isMinuscule_cupObject : cupObject.IsMinuscule :=
  KLRWObject.isMinuscule_ofList _ (by decide +kernel)

/-- The exits of the far class of the cup state of `E₇` with `ω₇` have `38` pairs of strands: the
covering pairs of the heap of the cup state. -/
theorem card_range_pair_cupObject :
    Nat.card (Set.range (KLRWObject.Exit.pair (X := cupObject))) = 38 := by
  rw [KLRWObject.Exit.card_range_pair, cupObject, KLRWObject.toList_ofList]
  decide +kernel

end E7Omega7

end KLRW.Certificate
