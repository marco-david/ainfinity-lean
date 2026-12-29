/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cases.D4Omega1
public import KLRW.Certificate.Cases.Sl4Omega2Structure
public import KLRW.FreeStrand.ConeExt
public import KLRW.Minuscule.TypeE
public import KLRW.Standard.BlockWords

/-! # The extensions of the cup modules of `𝔰𝔩₄`, `D₄`, `E₆` and `E₇` by themselves

This file evaluates the ranks of `KLRW/FreeStrand/ConeExt.lean` for four structures with two red
strands: `𝔰𝔩₄` with `ω₂`, `D₄` with `ω₁`, `E₆` with `ω₁` and `E₇` with `ω₇`. Let `L` be the cup
module of a minuscule state, over the KLRW algebra `A` with coefficients in a commutative ring `S`
that is not zero, and let the parameters be units. The modules `Ext^n_A(L, L)` are free over `S`
(`KLRW.KLRWObject.IsMinuscule.free_ext`), they are zero for odd `n`
(`KLRW.KLRWObject.IsMinuscule.subsingleton_ext_of_odd`), and the rank of `Ext^{2r}_A(L, L)` is the
number of entries `r` in the list

* `𝔰𝔩₄`, `ω₂`: `0, 1, 2, 2, 3, 4`, of length `6`;
* `D₄`, `ω₁`: `0, 1, 2, 3, 3, 4, 5, 6`, of length `8`;
* `E₆`, `ω₁`: `0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 14,
  15, 16`, of length `27`;
* `E₇`, `ω₇`: from `0` to `27`, of length `56`.

These are the degrees of the weights of the minuscule representation, so the ranks are the even
Betti numbers of the Grassmannian of planes in a space of dimension `4`, of the quadric of dimension
`6`, of the Cayley plane, and of the Freudenthal variety of dimension `27`; this comparison is a
remark, not a theorem of this file.

The input is a list of named states: for every weight of the minuscule representation a pair of
words `(w, u)`, for the state `R w R u`. The lists were computed outside Lean, and
`KLRW.checkBlockWords` checks that they are complete. The kernel evaluates the test: nothing here is
a compiled evaluation. The module `KLRW/Certificate/Cases/D4Omega1.lean` is imported for the
structure of `D₄` only, and its certificate is not used.

## Main definitions

* `blockWords`, in the namespaces `KLRW.Certificate.Sl4Omega2`, `KLRW.Certificate.D4Omega1`,
  `KLRW.Certificate.E6Omega1Presentation` and `KLRW.Certificate.E7Omega7`: the words of the blocks
  of the named states.

## Main statements

In the same namespaces:

* `checkBlockWords_blockWords`: the lists of named states are complete.
* `finrank_ext_two_mul`: the rank of `Ext^{2r}_A(L, L)`.
* `finrank_directSum_ext`: the total rank, which is `6`, `8`, `27` and `56`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory
open scoped ModuleCat.Algebra DirectSum

universe v

variable {S : Type v} [CommRing S]

/-- The cup module `L = A e_X / A f A e_X`, as an object of the category of left modules. -/
local notation "𝕃(" θ ", " P ", " X ")" => ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
  {(Submodule.Quotient.mk (idemMorph θ X) : KLRWAlg θ P ⧸ TwoSidedIdeal.asIdeal
    (TwoSidedIdeal.span {violatedIdem θ P}))})

namespace Sl4Omega2

/-- The words `(w, u)` of the blocks of the 6 named states `R w R u` of `𝔰𝔩₄` with `ω₂`. -/
def blockWords : List (List (Fin 3) × List (Fin 3)) :=
  [([1, 0, 2, 1], []),
   ([1, 0, 2], [1]),
   ([1, 2], [1, 0]),
   ([1, 0], [1, 2]),
   ([1], [1, 0, 2]),
   ([], [1, 0, 2, 1])]

/-- **The list of the named states of `𝔰𝔩₄` with `ω₂` is complete.** -/
theorem checkBlockWords_blockWords : checkBlockWords structureA3 blockWords = true := by
  decide +kernel

/-- The numbers of black strands of the last blocks of the named states of `𝔰𝔩₄` with `ω₂`. -/
theorem map_length_blockWords : blockWords.map (·.2.length) =
    [0, 1, 2, 2, 3, 4] := by
  decide +kernel

/-- **The ranks of the extensions for `𝔰𝔩₄` with `ω₂`**, over every commutative ring that is not
zero and for all parameters that are units: `Ext^{2r}_A(L, L)`, for the cup module `L` of every
minuscule state `X`, is free of rank the number of entries `r` in the list. The other extensions are
zero. -/
theorem finrank_ext_two_mul [Nontrivial S]
    {X : KLRWObject structureA3} (hX : X.IsMinuscule)
    {θ : KLRWParams S (SimpleGraph.pathGraph 3)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (r : ℕ) :
    Module.finrank S (Abelian.Ext.{v} 𝕃(θ, structureA3, X)
      𝕃(θ, structureA3, X) (2 * r)) =
      ([0, 1, 2, 2, 3, 4] : List ℕ).count r := by
  rw [hX.finrank_ext_two_mul_of_checkNamedStates weight_structureA3 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords) r,
    map_lastBlockLength_blockWordStates, map_length_blockWords]

/-- **The total rank of the extensions for `𝔰𝔩₄` with `ω₂`** is `6`, over every commutative ring
that is not zero and for all parameters that are units. -/
theorem finrank_directSum_ext [Nontrivial S]
    {X : KLRWObject structureA3} (hX : X.IsMinuscule)
    {θ : KLRWParams S (SimpleGraph.pathGraph 3)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Module.finrank S (⨁ n, Abelian.Ext.{v} 𝕃(θ, structureA3, X)
      𝕃(θ, structureA3, X) n) = 6 := by
  rw [hX.finrank_directSum_ext_of_checkNamedStates weight_structureA3 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords), length_blockWordStates]
  rfl

end Sl4Omega2

namespace D4Omega1

/-- The structure of the cup state of `D₄` with `ω₁` has weight zero. -/
theorem weight_structureD4 : structureD4.weight = 0 := by decide +kernel

/-- The words `(w, u)` of the blocks of the 8 named states `R w R u` of `D₄` with `ω₁`. -/
def blockWords : List (List (Fin 4) × List (Fin 4)) :=
  [([0, 1, 2, 3, 1, 0], []),
   ([0, 1, 2, 3, 1], [0]),
   ([0, 1, 2, 3], [0, 1]),
   ([0, 1, 3], [0, 1, 2]),
   ([0, 1, 2], [0, 1, 3]),
   ([0, 1], [0, 1, 2, 3]),
   ([0], [0, 1, 2, 3, 1]),
   ([], [0, 1, 2, 3, 1, 0])]

/-- **The list of the named states of `D₄` with `ω₁` is complete.** -/
theorem checkBlockWords_blockWords : checkBlockWords structureD4 blockWords = true := by
  decide +kernel

/-- The numbers of black strands of the last blocks of the named states of `D₄` with `ω₁`. -/
theorem map_length_blockWords : blockWords.map (·.2.length) =
    [0, 1, 2, 3, 3, 4, 5, 6] := by
  decide +kernel

/-- **The ranks of the extensions for `D₄` with `ω₁`**, over every commutative ring that is not zero
and for all parameters that are units: `Ext^{2r}_A(L, L)`, for the cup module `L` of every minuscule
state `X`, is free of rank the number of entries `r` in the list. The other extensions are zero. -/
theorem finrank_ext_two_mul [Nontrivial S]
    {X : KLRWObject structureD4} (hX : X.IsMinuscule)
    {θ : KLRWParams S (dynkinD 4)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (r : ℕ) :
    Module.finrank S (Abelian.Ext.{v} 𝕃(θ, structureD4, X)
      𝕃(θ, structureD4, X) (2 * r)) =
      ([0, 1, 2, 3, 3, 4, 5, 6] : List ℕ).count r := by
  rw [hX.finrank_ext_two_mul_of_checkNamedStates weight_structureD4 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords) r,
    map_lastBlockLength_blockWordStates, map_length_blockWords]

/-- **The total rank of the extensions for `D₄` with `ω₁`** is `8`, over every commutative ring that
is not zero and for all parameters that are units. -/
theorem finrank_directSum_ext [Nontrivial S]
    {X : KLRWObject structureD4} (hX : X.IsMinuscule)
    {θ : KLRWParams S (dynkinD 4)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Module.finrank S (⨁ n, Abelian.Ext.{v} 𝕃(θ, structureD4, X)
      𝕃(θ, structureD4, X) n) = 8 := by
  rw [hX.finrank_directSum_ext_of_checkNamedStates weight_structureD4 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords), length_blockWordStates]
  rfl

end D4Omega1

namespace E6Omega1Presentation

/-- The words `(w, u)` of the blocks of the 27 named states `R w R u` of `E₆` with `ω₁`. -/
def blockWords : List (List (Fin 6) × List (Fin 6)) :=
  [([0, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5], []),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4], [5]),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3, 1, 2, 3], [5, 4]),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3, 1, 2], [5, 4, 3]),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3, 2], [5, 4, 3, 1]),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3, 1], [5, 4, 3, 2]),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5, 4, 3], [5, 4, 3, 1, 2]),
   ([0, 2, 3, 1, 4, 3, 2, 5, 4, 3, 1], [5, 4, 3, 2, 0]),
   ([0, 2, 3, 1, 4, 3, 2, 5, 4, 3], [5, 4, 3, 1, 2, 0]),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5, 4], [5, 4, 3, 1, 2, 3]),
   ([0, 2, 3, 1, 4, 3, 2, 5, 4], [5, 4, 3, 1, 2, 0, 3]),
   ([0, 2, 3, 1, 4, 3, 2, 0, 5], [5, 4, 3, 1, 2, 3, 4]),
   ([0, 2, 3, 1, 4, 3, 5, 4], [5, 4, 3, 1, 2, 0, 3, 2]),
   ([0, 2, 3, 1, 4, 3, 2, 5], [5, 4, 3, 1, 2, 0, 3, 4]),
   ([0, 2, 3, 1, 4, 3, 2, 0], [5, 4, 3, 1, 2, 3, 4, 5]),
   ([0, 2, 3, 1, 4, 3, 5], [5, 4, 3, 1, 2, 0, 3, 2, 4]),
   ([0, 2, 3, 1, 4, 3, 2], [5, 4, 3, 1, 2, 0, 3, 4, 5]),
   ([0, 2, 3, 1, 4, 5], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3]),
   ([0, 2, 3, 1, 4, 3], [5, 4, 3, 1, 2, 0, 3, 2, 4, 5]),
   ([0, 2, 3, 4, 5], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1]),
   ([0, 2, 3, 1, 4], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5]),
   ([0, 2, 3, 4], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5]),
   ([0, 2, 3, 1], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4]),
   ([0, 2, 3], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4]),
   ([0, 2], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3]),
   ([0], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2]),
   ([], [5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0])]

/-- **The list of the named states of `E₆` with `ω₁` is complete.** -/
theorem checkBlockWords_blockWords : checkBlockWords structureE6 blockWords = true := by
  decide +kernel

/-- The numbers of black strands of the last blocks of the named states of `E₆` with `ω₁`. -/
theorem map_length_blockWords : blockWords.map (·.2.length) =
    [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12,
     12, 13, 14, 15, 16] := by
  decide +kernel

/-- **The ranks of the extensions for `E₆` with `ω₁`**, over every commutative ring that is not zero
and for all parameters that are units: `Ext^{2r}_A(L, L)`, for the cup module `L` of the cup state,
is free of rank the number of entries `r` in the list. The other extensions are zero. -/
theorem finrank_ext_two_mul [Nontrivial S]
    {θ : KLRWParams S (dynkinE 6)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (r : ℕ) :
    Module.finrank S (Abelian.Ext.{v} 𝕃(θ, structureE6, cupObject)
      𝕃(θ, structureE6, cupObject) (2 * r)) =
      ([0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 10, 10, 11, 11, 12,
       12, 13, 14, 15, 16] : List ℕ).count r := by
  rw [isMinuscule_cupObject.finrank_ext_two_mul_of_checkNamedStates weight_structureE6 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords) r,
    map_lastBlockLength_blockWordStates, map_length_blockWords]

/-- **The total rank of the extensions for `E₆` with `ω₁`** is `27`, over every commutative ring
that is not zero and for all parameters that are units. -/
theorem finrank_directSum_ext [Nontrivial S]
    {θ : KLRWParams S (dynkinE 6)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Module.finrank S (⨁ n, Abelian.Ext.{v} 𝕃(θ, structureE6, cupObject)
      𝕃(θ, structureE6, cupObject) n) = 27 := by
  rw [isMinuscule_cupObject.finrank_directSum_ext_of_checkNamedStates weight_structureE6 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords), length_blockWordStates]
  rfl

end E6Omega1Presentation

namespace E7Omega7

/-- The words `(w, u)` of the blocks of the 56 named states `R w R u` of `E₇` with `ω₇`. -/
def blockWords : List (List (Fin 7) × List (Fin 7)) :=
  [([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], []),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5], [6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4], [6, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3], [6, 5, 4]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2], [6, 5, 4, 3]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 2], [6, 5, 4, 3, 1]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1], [6, 5, 4, 3, 2]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3], [6, 5, 4, 3, 1, 2]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 1], [6, 5, 4, 3, 2, 0]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3], [6, 5, 4, 3, 1, 2, 0]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4], [6, 5, 4, 3, 1, 2, 3]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4], [6, 5, 4, 3, 1, 2, 0, 3]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5], [6, 5, 4, 3, 1, 2, 3, 4]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6, 5, 4], [6, 5, 4, 3, 1, 2, 0, 3, 2]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5], [6, 5, 4, 3, 1, 2, 0, 3, 4]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6], [6, 5, 4, 3, 1, 2, 3, 4, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6], [6, 5, 4, 3, 1, 2, 0, 3, 4, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0], [6, 5, 4, 3, 1, 2, 3, 4, 5, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 6, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2], [6, 5, 4, 3, 1, 2, 0, 3, 4, 5, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 6, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 5, 4, 6, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 4, 5, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 6, 5]),
   ([6, 5, 4, 3, 1, 2, 3, 4, 5, 6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 4, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6, 5]),
   ([6, 5, 4, 3, 1, 2, 3, 4, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 4], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3, 2], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 6, 5, 4]),
   ([6, 5, 4, 3, 1, 2, 3, 4], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5]),
   ([6, 5, 4, 3, 1, 2, 0, 3], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4]),
   ([6, 5, 4, 3, 1, 2, 3], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4]),
   ([6, 5, 4, 3, 1, 2, 0], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3]),
   ([6, 5, 4, 3, 1, 2], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3]),
   ([6, 5, 4, 3, 2, 0], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 6, 5, 4, 3, 1]),
   ([6, 5, 4, 3, 2], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1]),
   ([6, 5, 4, 3, 1], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 2]),
   ([6, 5, 4, 3], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2]),
   ([6, 5, 4], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3]),
   ([6, 5], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4]),
   ([6], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5]),
   ([], [6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6])]

/-- **The list of the named states of `E₇` with `ω₇` is complete.** -/
theorem checkBlockWords_blockWords : checkBlockWords structureE7 blockWords = true := by
  decide +kernel

/-- The numbers of black strands of the last blocks of the named states of `E₇` with `ω₇`. -/
theorem map_length_blockWords : blockWords.map (·.2.length) =
    [0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11,
     12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17,
     18, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 24, 25, 26, 27] := by
  decide +kernel

/-- **The ranks of the extensions for `E₇` with `ω₇`**, over every commutative ring that is not zero
and for all parameters that are units: `Ext^{2r}_A(L, L)`, for the cup module `L` of the cup state,
is free of rank the number of entries `r` in the list. The other extensions are zero. -/
theorem finrank_ext_two_mul [Nontrivial S]
    {θ : KLRWParams S (dynkinE 7)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (r : ℕ) :
    Module.finrank S (Abelian.Ext.{v} 𝕃(θ, structureE7, cupObject)
      𝕃(θ, structureE7, cupObject) (2 * r)) =
      ([0, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11,
       12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17,
       18, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 24, 25, 26, 27] : List ℕ).count r := by
  rw [isMinuscule_cupObject.finrank_ext_two_mul_of_checkNamedStates weight_structureE7 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords) r,
    map_lastBlockLength_blockWordStates, map_length_blockWords]

/-- **The total rank of the extensions for `E₇` with `ω₇`** is `56`, over every commutative ring
that is not zero and for all parameters that are units. -/
theorem finrank_directSum_ext [Nontrivial S]
    {θ : KLRWParams S (dynkinE 7)} (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Module.finrank S (⨁ n, Abelian.Ext.{v} 𝕃(θ, structureE7, cupObject)
      𝕃(θ, structureE7, cupObject) n) = 56 := by
  rw [isMinuscule_cupObject.finrank_directSum_ext_of_checkNamedStates weight_structureE7 hr ht hu
    (checkNamedStates_blockWordStates checkBlockWords_blockWords), length_blockWordStates]
  rfl

end E7Omega7

end KLRW.Certificate
