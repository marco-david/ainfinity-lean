/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.IntAway
public import KLRW.Certificate.RetractConeSoundness
public import KLRW.Exactness.RescaleResolution
public import KLRW.Rescaling.Normalization

/-! # Cones over retracts of cubes: all unit parameters, over rings with finitely many inverses

A certificate that passes `KLRW.Certificate.checkRetractCone` with all parameters `1` over a ring
`S` gives a projective resolution of a cup module over every commutative ring `R` with a
homomorphism `ψ : S →+* R` (`KLRW.Certificate.retractConeResolution`). This file extends this in two
directions.

* On an acyclic graph, such as a Dynkin diagram of finite type, the parameters over `R` can be
  arbitrary units: a rescaling of the generators carries the parameters `1` to them.
* For `S = ℤ[1 / N]` (`KLRW.Certificate.intAway N`), the ring `R` can be any commutative ring in
  which `N` is a unit. Here `N` is a number such that every denominator of the certificate divides a
  power of `N`. For `N = 1`, or for `S = ℤ`, this is every commutative ring.

The cubes are checked over `ℤ` in all cases. The soundness of the checks is used only through
`KLRW.Certificate.isRetractCone_of_checkRetractCone`.

## Main statements

* `KLRW.IsAugmentedCone.exists_projectiveResolution_rescale`: the rescaled complex of an iterated
  cone is a projective resolution.
* `KLRW.Certificate.exists_projectiveResolution_of_checkRetractCone`: the resolution for all unit
  parameters over `R`, for a homomorphism `ψ : S →+* R`.
* `KLRW.Certificate.exists_projectiveResolution_of_isUnit_natCast`: **the resolution over every
  commutative ring in which `N` and the parameters are units**.
* `KLRW.Certificate.exists_projectiveResolution_of_checkRetractCone_int`: the resolution over every
  commutative ring in which the parameters are units, for a certificate over `ℤ`.
-/

@[expose] public section

universe u u' v

namespace KLRW

open CategoryTheory KLRWObject KLRW.Straightening

section Abstract

variable {V : Type u} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S : Type u'} [CommRing S] {θ θ' : KLRWParams S Γ}
variable {P : KLRWStructure Γ 2} {κ : Type*} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {rank : T.ι → ℕ} {Y : κ → KLRWObject P} {lo hi : κ → ℕ} {w : κ → T.ι → KLRWAlg θ P}

/-- **Rescaling the resolution of an iterated cone.** Under the hypotheses of
`KLRW.IsAugmentedCone.projectiveResolution`, the image of `T` under a rescaling with inverse
scalars from `θ` to `θ'` is a projective resolution of the cup module of `Y k₀` over the KLRW
algebra with the parameters `θ'`. -/
theorem IsAugmentedCone.exists_projectiveResolution_rescale
    (hT : IsAugmentedCone T rank Y lo hi w) (hY : IsNamedFamily Y) (hw : P.weight = 0)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) {k₀ : κ}
    (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) {ρ ρ' : KLRWRescaling S Γ}
    (hρ : ρ.IsCompatible θ θ') (hinv : ρ.IsInverse ρ') :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P) (Submodule.span (KLRWAlg θ' P)
        {(Submodule.Quotient.mk (idemMorph θ' (Y k₀)) :
          KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
      R.complex = leftChainComplex (T.map (KLRWCat.rescale hρ)) :=
  KLRWRescaling.exists_projectiveResolution_map_rescale hρ hinv
    ((hT.withFarReps hY).exists_leftD_eq hw ht hu)
    (hT.namedCupAugmentation_surjective hY hr ht hu k₀)
    (hT.ker_namedCupAugmentation hY hw hr ht hu h₀)

end Abstract

namespace Certificate

variable {V : Type u} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S₀ S : Type*} {R : Type v} [CommRing S₀] [DecidableEq S₀]
variable [CommRing S] [DecidableEq S] [CommRing R] {P : KLRWStructure Γ 2}

/-- **The resolution of a cup module by a cone over retracts of cubes, for all unit parameters.**
Let `Γ` be acyclic and let `P` have weight zero. Let the cubes pass `RawCertificate.check` and
`checkCube` over `S₀`, and let `cert` pass `RawCertificate.check` and `checkRetractCone` over `S`,
all with the parameters `1`. Let `ψ : S →+* R` be a homomorphism to a commutative ring, and let `θ'`
be parameters over `R` whose values are units. Then there is a rescaling `ρ`, with inverse scalars
`ρ'`, from the parameters `1` to `θ'`, and the image of the complex under base change along `ψ` and
this rescaling is a projective resolution of the cup module of the named state of degree zero. -/
theorem exists_projectiveResolution_of_checkRetractCone (hΓ : Γ.IsAcyclic) {φ : S₀ →+* S}
    {cert : RawCertificate S V 2} {blocks : List (RetractBlock S₀ S P)}
    (hcert : cert.check ((KLRWParams.one S₀ Γ).map φ) P = true)
    (hB : ∀ k : Fin blocks.length, blocks[k].cube.check (KLRWParams.one S₀ Γ) P = true)
    (hc : ∀ k : Fin blocks.length, checkCube (KLRWParams.one S₀ Γ) P blocks[k].cube
      blocks[k].state blocks[k].state.blackCrossings = true)
    (h : checkRetractCone φ ((KLRWParams.one S₀ Γ).map φ) P cert blocks = true)
    (ψ : S →+* R) (hw : P.weight = 0) (k₀ : Fin blocks.length)
    (hk₀ : blocks[k₀].state.lastBlockLength = 0) {θ' : KLRWParams R Γ}
    (hr : ∀ i, IsUnit (θ'.r i)) (ht : ∀ d, IsUnit (θ'.t d)) (hu : ∀ i, IsUnit (θ'.u i)) :
    ∃ (ρ ρ' : KLRWRescaling R Γ)
      (hρ : ρ.IsCompatible (((KLRWParams.one S₀ Γ).map φ).map ψ) θ'), ρ.IsInverse ρ' ∧
      ∃ Q : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P) (Submodule.span (KLRWAlg θ' P)
          {(Submodule.Quotient.mk (idemMorph θ' blocks[k₀].state) :
            KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
        Q.complex = leftChainComplex
          (((cert.toIdempotentSumComplexOfCheck _ P hcert).map (KLRWCat.baseChange ψ _)).map
            (KLRWCat.rescale hρ)) := by
  obtain ⟨ρ, ρ', hρ, hinv⟩ := KLRWRescaling.exists_isCompatible_one hΓ hr ht hu
  have hρ' : ρ'.IsCompatible (((KLRWParams.one S₀ Γ).map φ).map ψ) θ' := by
    rw [KLRWParams.one_map, KLRWParams.one_map]
    exact hρ.symm hinv
  have hN := (checkRetractCone_iff.1 h).1
  have hY := isNamedFamily_state_of_checkNamedStates hN
  have hr' (i : V) : IsUnit ((((KLRWParams.one S₀ Γ).map φ).map ψ).r i) := (isUnit_one.map φ).map ψ
  have ht' (d) : IsUnit ((((KLRWParams.one S₀ Γ).map φ).map ψ).t d) := (isUnit_one.map φ).map ψ
  have hu' (i : V) : IsUnit ((((KLRWParams.one S₀ Γ).map φ).map ψ).u i) := (isUnit_one.map φ).map ψ
  have hT := ((isRetractCone_of_checkRetractCone hcert hB hc h).map_baseChange ψ).isAugmentedCone
    fun k => isStandardResolution_map_complex (hB k) (hc k) ψ hr' ht' hu' (hY.isBlockMinuscule k)
  exact ⟨ρ', ρ, hρ', hinv.symm, hT.exists_projectiveResolution_rescale hY hw hr' ht' hu'
    (eq_of_lastBlockLength_state_eq_zero k₀ hk₀ hN) hρ' hinv.symm⟩

variable {N : ℕ} {cert : RawCertificate (intAway N) V 2}
variable {blocks : List (RetractBlock ℤ (intAway N) P)}

/-- **The resolution of a cup module over every commutative ring in which `N` and the parameters are
units.** Let `Γ` be acyclic and let `P` have weight zero. Let the cubes pass their checks over `ℤ`,
and let `cert`, whose coefficients are in `ℤ[1 / N]`, pass `RawCertificate.check` and
`checkRetractCone`, all with the parameters `1`. Then for every commutative ring `R` in which `N`
is a unit and for all parameters `θ'` over `R` whose values are units, the image of the complex
under base change and a rescaling is a projective resolution of the cup module of the named state of
degree zero. For a `ℚ`-algebra `R`, `N` is a unit by `isUnit_natCast_of_algebraRat`. -/
theorem exists_projectiveResolution_of_isUnit_natCast (hΓ : Γ.IsAcyclic)
    (hcert : cert.check ((KLRWParams.one ℤ Γ).map (Int.castRingHom (intAway N))) P = true)
    (hB : ∀ k : Fin blocks.length, blocks[k].cube.check (KLRWParams.one ℤ Γ) P = true)
    (hc : ∀ k : Fin blocks.length, checkCube (KLRWParams.one ℤ Γ) P blocks[k].cube
      blocks[k].state blocks[k].state.blackCrossings = true)
    (h : checkRetractCone (Int.castRingHom (intAway N))
      ((KLRWParams.one ℤ Γ).map (Int.castRingHom (intAway N))) P cert blocks = true)
    (hN : N ≠ 0) (hR : IsUnit (N : R)) (hw : P.weight = 0) (k₀ : Fin blocks.length)
    (hk₀ : blocks[k₀].state.lastBlockLength = 0) {θ' : KLRWParams R Γ}
    (hr : ∀ i, IsUnit (θ'.r i)) (ht : ∀ d, IsUnit (θ'.t d)) (hu : ∀ i, IsUnit (θ'.u i)) :
    ∃ (ρ ρ' : KLRWRescaling R Γ) (hρ : ρ.IsCompatible (((KLRWParams.one ℤ Γ).map
        (Int.castRingHom (intAway N))).map (intAwayLift hN hR)) θ'), ρ.IsInverse ρ' ∧
      ∃ Q : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P) (Submodule.span (KLRWAlg θ' P)
          {(Submodule.Quotient.mk (idemMorph θ' blocks[k₀].state) :
            KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
        Q.complex = leftChainComplex (((cert.toIdempotentSumComplexOfCheck _ P hcert).map
          (KLRWCat.baseChange (intAwayLift hN hR) _)).map (KLRWCat.rescale hρ)) :=
  exists_projectiveResolution_of_checkRetractCone hΓ hcert hB hc h (intAwayLift hN hR) hw k₀ hk₀
    hr ht hu

/-- **The resolution of a cup module over every commutative ring in which the parameters are
units**, for a certificate over `ℤ`: the case `S₀ = S = ℤ` of
`exists_projectiveResolution_of_checkRetractCone`. -/
theorem exists_projectiveResolution_of_checkRetractCone_int (hΓ : Γ.IsAcyclic)
    {cert : RawCertificate ℤ V 2} {blocks : List (RetractBlock ℤ ℤ P)}
    (hcert : cert.check ((KLRWParams.one ℤ Γ).map (RingHom.id ℤ)) P = true)
    (hB : ∀ k : Fin blocks.length, blocks[k].cube.check (KLRWParams.one ℤ Γ) P = true)
    (hc : ∀ k : Fin blocks.length, checkCube (KLRWParams.one ℤ Γ) P blocks[k].cube
      blocks[k].state blocks[k].state.blackCrossings = true)
    (h : checkRetractCone (RingHom.id ℤ) ((KLRWParams.one ℤ Γ).map (RingHom.id ℤ)) P cert
      blocks = true) (hw : P.weight = 0) (k₀ : Fin blocks.length)
    (hk₀ : blocks[k₀].state.lastBlockLength = 0) {θ' : KLRWParams R Γ}
    (hr : ∀ i, IsUnit (θ'.r i)) (ht : ∀ d, IsUnit (θ'.t d)) (hu : ∀ i, IsUnit (θ'.u i)) :
    ∃ (ρ ρ' : KLRWRescaling R Γ) (hρ : ρ.IsCompatible (((KLRWParams.one ℤ Γ).map
        (RingHom.id ℤ)).map (Int.castRingHom R)) θ'), ρ.IsInverse ρ' ∧
      ∃ Q : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P) (Submodule.span (KLRWAlg θ' P)
          {(Submodule.Quotient.mk (idemMorph θ' blocks[k₀].state) :
            KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
        Q.complex = leftChainComplex (((cert.toIdempotentSumComplexOfCheck _ P hcert).map
          (KLRWCat.baseChange (Int.castRingHom R) _)).map (KLRWCat.rescale hρ)) :=
  exists_projectiveResolution_of_checkRetractCone hΓ hcert hB hc h (Int.castRingHom R) hw k₀ hk₀
    hr ht hu

end Certificate

end KLRW
