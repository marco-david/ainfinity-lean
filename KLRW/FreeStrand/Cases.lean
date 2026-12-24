/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.CubeExistence
public import KLRW.FreeStrand.CupResolution
public import KLRW.FreeStrand.ProjectiveDimension
public import KLRW.Standard.Cases

/-! # The cup modules of `E₆` and `E₇` have finite projective dimension

The theorem `KLRW.KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph` holds for
every structure with two red strands and weight zero. This file states it for the cup states of `E₆`
with `ω₁` and of `E₇` with `ω₇`: the cup module `A e_X / A f A e_X` has a finite projective
resolution, over every commutative ring and for all parameters that are units. Nothing here is a
compiled evaluation, and nothing is read from a data file: the only computations are the weight and
the number of strands of the structure, which the kernel evaluates.

The statements on the cup modules give a bound for the length of a projective resolution. They do
not give a resolution, and the bound is not sharp.

For the standard module of the cup state, the file also states the explicit resolution of
`KLRW.exists_projectiveResolution_standardModule`: its summands are the entries of the cube of the
cup state (`KLRW.KLRWObject.cubeStates`), `2 ^ 16` of them for `E₆` and `2 ^ 27` for `E₇`, and
`Nat.choose 16 i`, respectively `Nat.choose 27 i`, in the degree `i`. The summands and the leading
components of the differential are explicit. The other components exist, by a lifting argument,
and are not computed.

The file also states the explicit resolution `KLRW.exists_projectiveResolution_cupModules` for the
two structures. It resolves the product of the cup modules of all far classes of states whose blocks
are minuscule words, and the cup state lies in one of these classes. Only the classes with a red
last strand have a cup module that is not zero, and the class of the cup state is the only one of
them (`KLRW.BlockRep.eq_of_lastBlockLength_eq_zero`). So the same complex is a projective resolution
of the cup module of the cup state itself.

## Main statements

* `KLRW.Certificate.E6Omega1Presentation.hasProjectiveDimensionLT_span_mk_idemMorph_cupObject`: the
  cup module of `E₆` with `ω₁` has projective dimension less than `36`.
* `KLRW.Certificate.E7Omega7.hasProjectiveDimensionLT_span_mk_idemMorph_cupObject`: the cup module
  of `E₇` with `ω₇` has projective dimension less than `58`.
* `KLRW.Certificate.E6Omega1Presentation.exists_projectiveResolution_standardModule_cupObject`,
  `KLRW.Certificate.E7Omega7.exists_projectiveResolution_standardModule_cupObject`: the cube of the
  cup state is a projective resolution of its standard module.
* `KLRW.Certificate.E6Omega1Presentation.exists_projectiveResolution_cupModules_structureE6`,
  `KLRW.Certificate.E7Omega7.exists_projectiveResolution_cupModules_structureE7`: the cubes of all
  classes, glued along the complex of standard modules, are a projective resolution of the cup
  modules.
* `KLRW.Certificate.E6Omega1Presentation.exists_projectiveResolution_cupModule_cupObject`,
  `KLRW.Certificate.E7Omega7.exists_projectiveResolution_cupModule_cupObject`: this complex is a
  projective resolution of the cup module of the cup state.
-/

public section

namespace KLRW.Certificate

open CategoryTheory

variable {S : Type*} [CommRing S]

namespace E6Omega1Presentation

/-- The cup state of `E₆` with `ω₁` has `18` strands. -/
theorem numStrands_structureE6 : structureE6.numStrands = 18 := by decide +kernel

/-- **The cup module of `E₆` with `ω₁` has finite projective dimension**: over every commutative
ring and for all parameters that are units, the module `A e_X / A f A e_X` of the cup state `X` has
projective dimension less than `36`, twice the number of strands. -/
theorem hasProjectiveDimensionLT_span_mk_idemMorph_cupObject {θ : KLRWParams S (dynkinE 6)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRWAlg θ structureE6)
      (Submodule.span (KLRWAlg θ structureE6) {(Submodule.Quotient.mk (idemMorph θ cupObject) :
        KLRWAlg θ structureE6 ⧸ (TwoSidedIdeal.span {violatedIdem θ structureE6}).asIdeal)}))
      36 := by
  have := isMinuscule_cupObject.isBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph
    hr ht hu weight_structureE6
  exact hasProjectiveDimensionLT_of_ge _ (2 * structureE6.numStrands) _
    (by rw [numStrands_structureE6])

/-- The cup state of `E₆` with `ω₁` has `16` crossings with a black right strand: one for
each black strand. -/
theorem card_blackCrossings_cupObject : cupObject.blackCrossings.card = 16 := by
  decide +kernel

/-- **The cube of the cup state of `E₆` with `ω₁`** is a projective resolution of its standard
module, over every commutative ring and for all parameters that are units: the complex with the
summands `A e_Z` in the degree `i`, for the entries `(Z, i)` of the cube of the cup state, has a
triangular differential with the leading maps of the cube that makes it a projective resolution.
It has `2 ^ 16` summands (`card_deg_blankComplex_cubeStates_cupObject`). -/
theorem exists_projectiveResolution_standardModule_cupObject {θ : KLRWParams S (dynkinE 6)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ (c : _) (hc : IsLeftDifferential
        (blankComplex θ (cupObject.cubeStates cupObject.blackCrossings)) c)
      (R : ProjectiveResolution
        (ModuleCat.of (KLRWAlg θ structureE6) (standardModule θ cupObject))),
      IsTriangular (withLeftComponents _ c hc) Fin.val ∧
      HasCubeMaps (withLeftComponents _ c hc) Fin.val 0 cupObject cupObject.blackCrossings ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  exists_projectiveResolution_standardModule hr ht hu isMinuscule_cupObject.isBlockMinuscule

/-- The resolution of `exists_projectiveResolution_standardModule_cupObject` has
`Nat.choose 16 i` summands of degree `i`. -/
theorem card_deg_blankComplex_cubeStates_cupObject (θ : KLRWParams S (dynkinE 6)) (i : ℕ) :
    (Finset.univ.filter fun a =>
      (blankComplex θ (cupObject.cubeStates cupObject.blackCrossings)).deg a = i).card =
        Nat.choose 16 i := by
  rw [card_deg_blankComplex_cubeStates, card_blackCrossings_cupObject]

/-- **The explicit projective resolution of the cup modules for `E₆` with `ω₁`**, over every
commutative ring and for all parameters that are units. The summands are the modules `A e_Z` in the
degree `d`, for the entries `(Z, d)` of `cupStates structureE6`: the cubes of all classes of states
whose blocks are minuscule words. The differential has the leading maps of every cube, and the
components `moveElt` between the first summands of the cubes. The number of summands of degree `d`
is given by `KLRW.card_deg_blankComplex_cupStates`. -/
theorem exists_projectiveResolution_cupModules_structureE6 {θ : KLRWParams S (dynkinE 6)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (cupStates structureE6)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ structureE6)
        ((i : BlockRep structureE6) → Submodule.span (KLRWAlg θ structureE6)
          {(Submodule.Quotient.mk (idemMorph θ i.1) : KLRWAlg θ structureE6 ⧸
            (TwoSidedIdeal.span {violatedIdem θ structureE6}).asIdeal)}))),
      IsStandardCone (withLeftComponents _ c hc) Fin.val cupStart
        (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst ∧
      (∀ i : BlockRep structureE6,
        HasCubeMaps (withLeftComponents _ c hc) Fin.val (cupStart i) i.1 i.1.blackCrossings) ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  exists_projectiveResolution_cupModules hr ht hu weight_structureE6

/-- **The explicit projective resolution of the cup module of `E₆` with `ω₁`**, over every
commutative ring and for all parameters that are units: the complex of
`exists_projectiveResolution_cupModules_structureE6` is a projective resolution of the module
`A e_X / A f A e_X` of the cup state `X`. -/
theorem exists_projectiveResolution_cupModule_cupObject {θ : KLRWParams S (dynkinE 6)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (cupStates structureE6)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ structureE6)
        (Submodule.span (KLRWAlg θ structureE6)
          {(Submodule.Quotient.mk (idemMorph θ cupObject) : KLRWAlg θ structureE6 ⧸
            (TwoSidedIdeal.span {violatedIdem θ structureE6}).asIdeal)}))),
      IsStandardCone (withLeftComponents _ c hc) Fin.val cupStart
        (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst ∧
      (∀ i : BlockRep structureE6,
        HasCubeMaps (withLeftComponents _ c hc) Fin.val (cupStart i) i.1 i.1.blackCrossings) ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  isMinuscule_cupObject.exists_projectiveResolution_cupModule hr ht hu weight_structureE6

end E6Omega1Presentation

namespace E7Omega7

/-- The cup state of `E₇` with `ω₇` has `29` strands. -/
theorem numStrands_structureE7 : structureE7.numStrands = 29 := by decide +kernel

/-- **The cup module of `E₇` with `ω₇` has finite projective dimension**: over every commutative
ring and for all parameters that are units, the module `A e_X / A f A e_X` of the cup state `X` has
projective dimension less than `58`, twice the number of strands. -/
theorem hasProjectiveDimensionLT_span_mk_idemMorph_cupObject {θ : KLRWParams S (dynkinE 7)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRWAlg θ structureE7)
      (Submodule.span (KLRWAlg θ structureE7) {(Submodule.Quotient.mk (idemMorph θ cupObject) :
        KLRWAlg θ structureE7 ⧸ (TwoSidedIdeal.span {violatedIdem θ structureE7}).asIdeal)}))
      58 := by
  have := isMinuscule_cupObject.isBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph
    hr ht hu weight_structureE7
  exact hasProjectiveDimensionLT_of_ge _ (2 * structureE7.numStrands) _
    (by rw [numStrands_structureE7])

/-- The cup state of `E₇` with `ω₇` has `27` crossings with a black right strand: one for
each black strand. -/
theorem card_blackCrossings_cupObject : cupObject.blackCrossings.card = 27 := by
  decide +kernel

/-- **The cube of the cup state of `E₇` with `ω₇`** is a projective resolution of its standard
module, over every commutative ring and for all parameters that are units: the complex with the
summands `A e_Z` in the degree `i`, for the entries `(Z, i)` of the cube of the cup state, has a
triangular differential with the leading maps of the cube that makes it a projective resolution.
It has `2 ^ 27` summands (`card_deg_blankComplex_cubeStates_cupObject`). -/
theorem exists_projectiveResolution_standardModule_cupObject {θ : KLRWParams S (dynkinE 7)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ (c : _) (hc : IsLeftDifferential
        (blankComplex θ (cupObject.cubeStates cupObject.blackCrossings)) c)
      (R : ProjectiveResolution
        (ModuleCat.of (KLRWAlg θ structureE7) (standardModule θ cupObject))),
      IsTriangular (withLeftComponents _ c hc) Fin.val ∧
      HasCubeMaps (withLeftComponents _ c hc) Fin.val 0 cupObject cupObject.blackCrossings ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  exists_projectiveResolution_standardModule hr ht hu isMinuscule_cupObject.isBlockMinuscule

/-- The resolution of `exists_projectiveResolution_standardModule_cupObject` has
`Nat.choose 27 i` summands of degree `i`. -/
theorem card_deg_blankComplex_cubeStates_cupObject (θ : KLRWParams S (dynkinE 7)) (i : ℕ) :
    (Finset.univ.filter fun a =>
      (blankComplex θ (cupObject.cubeStates cupObject.blackCrossings)).deg a = i).card =
        Nat.choose 27 i := by
  rw [card_deg_blankComplex_cubeStates, card_blackCrossings_cupObject]

/-- **The explicit projective resolution of the cup modules for `E₇` with `ω₇`**, over every
commutative ring and for all parameters that are units. The summands are the modules `A e_Z` in the
degree `d`, for the entries `(Z, d)` of `cupStates structureE7`: the cubes of all classes of states
whose blocks are minuscule words. The differential has the leading maps of every cube, and the
components `moveElt` between the first summands of the cubes. The number of summands of degree `d`
is given by `KLRW.card_deg_blankComplex_cupStates`. -/
theorem exists_projectiveResolution_cupModules_structureE7 {θ : KLRWParams S (dynkinE 7)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (cupStates structureE7)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ structureE7)
        ((i : BlockRep structureE7) → Submodule.span (KLRWAlg θ structureE7)
          {(Submodule.Quotient.mk (idemMorph θ i.1) : KLRWAlg θ structureE7 ⧸
            (TwoSidedIdeal.span {violatedIdem θ structureE7}).asIdeal)}))),
      IsStandardCone (withLeftComponents _ c hc) Fin.val cupStart
        (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst ∧
      (∀ i : BlockRep structureE7,
        HasCubeMaps (withLeftComponents _ c hc) Fin.val (cupStart i) i.1 i.1.blackCrossings) ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  exists_projectiveResolution_cupModules hr ht hu weight_structureE7

/-- **The explicit projective resolution of the cup module of `E₇` with `ω₇`**, over every
commutative ring and for all parameters that are units: the complex of
`exists_projectiveResolution_cupModules_structureE7` is a projective resolution of the module
`A e_X / A f A e_X` of the cup state `X`. -/
theorem exists_projectiveResolution_cupModule_cupObject {θ : KLRWParams S (dynkinE 7)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ (c : _) (hc : IsLeftDifferential (blankComplex θ (cupStates structureE7)) c)
      (R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ structureE7)
        (Submodule.span (KLRWAlg θ structureE7)
          {(Submodule.Quotient.mk (idemMorph θ cupObject) : KLRWAlg θ structureE7 ⧸
            (TwoSidedIdeal.span {violatedIdem θ structureE7}).asIdeal)}))),
      IsStandardCone (withLeftComponents _ c hc) Fin.val cupStart
        (fun i => cupStart i + 2 ^ i.1.blackCrossings.card) cupFirst ∧
      (∀ i : BlockRep structureE7,
        HasCubeMaps (withLeftComponents _ c hc) Fin.val (cupStart i) i.1 i.1.blackCrossings) ∧
      R.complex = leftChainComplex (withLeftComponents _ c hc) :=
  isMinuscule_cupObject.exists_projectiveResolution_cupModule hr ht hu weight_structureE7

end E7Omega7

end KLRW.Certificate
