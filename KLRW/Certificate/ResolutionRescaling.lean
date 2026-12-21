/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.DynkinAcyclic
public import KLRW.Certificate.ResolutionBaseChange
public import KLRW.Rescaling.Normalization

/-! # The projective resolution of a certificate for all unit parameters

A certificate is checked over a ring `S`, such as `ℤ`, for parameters `θ`, in practice all equal
to `1`. Its complex is then a projective resolution over every commutative ring `T` with a
homomorphism `f : S →+* T`, for the parameters `θ.map f`
(`RawCertificate.exists_projectiveResolution_baseChange`). This file transports it along a
rescaling of the generators (`KLRW/Rescaling/`) to every parameters `θ'` over `T` that a
rescaling with inverse scalars relates to `θ.map f`. On an acyclic graph, such as a Dynkin
diagram of finite type, these are all parameters whose values are units
(`KLRWRescaling.exists_isCompatible_one`).

The rescaling is an equivalence of KLRW categories that is the identity on objects
(`KLRWCat.rescaleEquiv`). The image of the complex under it is the complex of projective left
modules over the KLRW algebra with the parameters `θ'`: its differentials in degree `1` still lie
in the two-sided ideal of the violated idempotent, and the complexes of morphisms from all
objects are still exact, since a fully faithful linear functor preserves exactness of these
complexes (`IdempotentSumComplex.IsExactInDegree.map_of_full_of_faithful`).

## Main statements

* `CategoryTheory.IdempotentSumComplex.IsExactInDegree.map_of_full_of_faithful`: a fully
  faithful linear functor preserves exactness of the complexes of morphisms.
* `KLRW.IsExactAt.map_rescale`: the rescaling equivalence preserves exactness at an object.
* `KLRW.Certificate.RawCertificate.exists_projectiveResolution_rescale`: the complex of a
  certificate, base changed along `f` and rescaled, is a projective resolution over the KLRW
  algebra with the parameters `θ'`.
* `KLRW.Certificate.RawCertificate.exists_projectiveResolution_of_isUnit`: for a certificate
  checked with the parameters `1` on an acyclic graph, the same for all parameters `θ'` over `T`
  that are units, with some rescaling.

The checks are Boolean functions. This file does not evaluate them; a file that evaluates them
with `native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace CategoryTheory.IdempotentSumComplex

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
variable {R : Type*} [Semiring R] [Linear R C] [Linear R D]

/-- **Exactness under a fully faithful functor.** A fully faithful `R`-linear functor `F`
preserves exactness of the complex of morphisms from `Y` into `T` in degree `n`: the complex of
morphisms from `F.obj Y` into `T.map F` is exact in degree `n`. -/
theorem IsExactInDegree.map_of_full_of_faithful (F : C ⥤ D) [F.Additive] [F.Linear R]
    [F.Full] [F.Faithful] {T : IdempotentSumComplex C} {Y : C} {n : ℕ}
    (h : T.IsExactInDegree R Y n) : (T.map F).IsExactInDegree R (F.obj Y) n := by
  let φ := homMap (RingHom.id R) F (fun c g => F.map_smul c g) T Y
  have hφ : Function.Injective φ := fun z w e => funext fun a => F.map_injective (congrFun e a)
  intro z' hdeg hidem hd
  obtain ⟨z, rfl⟩ : ∃ z, φ z = z' := ⟨fun a => F.preimage (z' a), funext fun a => F.map_preimage _⟩
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := h z
    (fun a ha => F.map_injective ((hdeg a ha).trans (F.map_zero _ _).symm))
    (hφ (by rw [← homIdem_homMap, hidem])) (hφ (by rw [← homD_homMap, hd, map_zero]))
  refine ⟨φ w, fun a ha => ?_, by rw [homIdem_homMap, hw₂], by rw [homD_homMap, hw₃]⟩
  rw [homMap_apply, hw₁ a ha, F.map_zero]

end CategoryTheory.IdempotentSumComplex

namespace KLRW

open CategoryTheory CategoryTheory.IdempotentSumComplex

variable {S T V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S] [CommRing T] {P : KLRWStructure Γ numRed}

/-- The rescaling equivalence preserves exactness at an object: if the complexes of morphisms
from `Y` into a complex of formal direct summands of the KLRW category with parameters `θ` are
exact (`IsExactAt`), so are those into its image under the rescaling. -/
theorem IsExactAt.map_rescale {θ θ' : KLRWParams T Γ} {ρ ρ' : KLRWRescaling T Γ}
    (hρ : ρ.IsCompatible θ θ') (hinv : ρ.IsInverse ρ') {𝕋 : IdempotentSumComplex (KLRWCat θ P)}
    {Y : KLRWObject P} (h : IsExactAt 𝕋 Y) : IsExactAt (𝕋.map (KLRWCat.rescale hρ)) Y := by
  have := KLRWCat.full_rescale (P := P) hρ hinv
  have := KLRWCat.faithful_rescale (P := P) hρ hinv
  exact ⟨fun n => (h.1 n).map_of_full_of_faithful _,
    fun hY => (h.2 hY).map_of_full_of_faithful _⟩

namespace Certificate

open KLRW.Straightening

variable (f : S →+* T) {θ : KLRWParams S Γ}
variable [DecidableRel Γ.Adj] [DecidableEq S] {cert : RawCertificate S V numRed}
variable (hcert : cert.check θ P = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- **The complex of a certificate is a projective resolution for rescaled parameters.** Let a
certificate pass `RawCertificate.check` and `checkDegreeZero` over `S` with the parameters `θ`,
and let the complexes of morphisms from all objects into the base change of its complex along
`f : S →+* T` be exact (see `RawCertificate.isExactAt_map_of_checkStateReductions`). Let `ρ` be a
rescaling, with inverse scalars `ρ'`, that carries the parameters `θ.map f` to `θ'`. Then the
image of the complex under base change and rescaling is a complex of projective left modules over
the KLRW algebra `A` over `T` with the parameters `θ'`, and it is the complex of a projective
resolution of the left ideal generated by `e_X` in the quotient of `A` by the two-sided ideal of
the violated idempotent, for an object `X` with the state of the first summand. -/
theorem RawCertificate.exists_projectiveResolution_rescale {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt ((𝕋).map (KLRWCat.baseChange f θ)) Y)
    {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state)
    {θ' : KLRWParams T Γ} {ρ ρ' : KLRWRescaling T Γ} (hρ : ρ.IsCompatible (θ.map f) θ')
    (hinv : ρ.IsInverse ρ') :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P)
        (Submodule.span (KLRWAlg θ' P)
          {(Submodule.Quotient.mk (idemMorph θ' X) : KLRWAlg θ' P ⧸
            (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
      R.complex = leftChainComplex
        (((𝕋).map (KLRWCat.baseChange f θ)).map (KLRWCat.rescale hρ)) := by
  have hpos := length_pos_of_checkDegreeZero hdz
  have hd : ∀ a b, ((𝕋).map (KLRWCat.baseChange f θ)).deg a = 1 →
      ((𝕋).map (KLRWCat.baseChange f θ)).deg b = 0 →
      ((((𝕋).map (KLRWCat.baseChange f θ)).map (KLRWCat.rescale hρ)).d a b).val ∈
        TwoSidedIdeal.span {violatedIdem θ' P} := fun a b ha hb =>
    KLRWRescaling.algHom_mem_span_violatedIdem hρ (KLRWAlg.baseChange_mem_span_violatedIdem f
      (d_val_mem_span_violatedIdem_of_checkDegreeZero hdz hcert a b ha hb))
  have hid : (((𝕋).map (KLRWCat.baseChange f θ)).map (KLRWCat.rescale hρ)).idem ⟨0, hpos⟩ =
      𝟙 _ :=
    (congrArg (fun g => (KLRWCat.rescale hρ).map ((KLRWCat.baseChange f θ).map g))
      (idem_zero_of_checkDegreeZero hdz hcert)).trans
      ((congrArg (KLRWCat.rescale hρ).map ((KLRWCat.baseChange f θ).map_id _)).trans
        ((KLRWCat.rescale hρ).map_id _))
  exact ⟨(leftProjectiveResolutionOfViolated hd (fun Z hZ => ((hex Z).map_rescale hρ hinv).2 hZ)
    (fun n Y => ((hex Y).map_rescale hρ hinv).1 n)
    (fun a => hdeg_eq_zero_iff_of_checkDegreeZero hdz a) hid).ofIso
      (eqToIso (by rw [show ((((𝕋).map (KLRWCat.baseChange f θ)).map
        (KLRWCat.rescale hρ)).obj ⟨0, hpos⟩).toKLRWObject = X
        from cert.toKLRWObject_obj_zero_eq hcert hdz hX])), rfl⟩

/-- **The complex of a certificate is a projective resolution for all unit parameters.** Let `Γ`
be acyclic (for example a Dynkin diagram of finite type), and let a certificate pass
`RawCertificate.check` and `checkDegreeZero` over `S` with all parameters `1`, with the
complexes of morphisms from all objects into its base change along `f : S →+* T` exact. Let
`θ'` be parameters over `T` whose values are units. Then there is a rescaling `ρ`, with
inverse scalars `ρ'`, from the parameters `(KLRWParams.one S Γ).map f` to `θ'`, so that
`KLRWCat.rescale hρ` is an equivalence of KLRW categories, the identity on objects
(`KLRWCat.rescaleEquiv`), and the image of the complex of the certificate under base change and
rescaling is a complex of
projective left modules over the KLRW algebra `A` over `T` with the parameters `θ'`, and the
complex of a projective resolution of the left ideal generated by `e_X` in the quotient of `A`
by the two-sided ideal of the violated idempotent, for an object `X` with the state of the
first summand. -/
theorem RawCertificate.exists_projectiveResolution_of_isUnit (hΓ : Γ.IsAcyclic)
    {cert : RawCertificate S V numRed} (hcert : cert.check (KLRWParams.one S Γ) P = true)
    {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero (KLRWParams.one S Γ) P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt ((cert.toIdempotentSumComplexOfCheck _ P hcert).map
      (KLRWCat.baseChange f (KLRWParams.one S Γ))) Y)
    {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state)
    {θ' : KLRWParams T Γ} (hr : ∀ i, IsUnit (θ'.r i)) (ht : ∀ d, IsUnit (θ'.t d))
    (hu : ∀ i, IsUnit (θ'.u i)) :
    ∃ (ρ ρ' : KLRWRescaling T Γ) (hρ : ρ.IsCompatible ((KLRWParams.one S Γ).map f) θ'),
      ρ.IsInverse ρ' ∧
      ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P)
          (Submodule.span (KLRWAlg θ' P)
            {(Submodule.Quotient.mk (idemMorph θ' X) : KLRWAlg θ' P ⧸
              (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
        R.complex = leftChainComplex
          (((cert.toIdempotentSumComplexOfCheck _ P hcert).map
            (KLRWCat.baseChange f (KLRWParams.one S Γ))).map (KLRWCat.rescale hρ)) := by
  obtain ⟨ρ, ρ', hρ, hinv⟩ := KLRWRescaling.exists_isCompatible_one hΓ hr ht hu
  have hρ' : ρ'.IsCompatible ((KLRWParams.one S Γ).map f) θ' :=
    KLRWParams.one_map f ▸ hρ.symm hinv
  exact ⟨ρ', ρ, hρ', hinv.symm,
    RawCertificate.exists_projectiveResolution_rescale f hcert hdz hex hX hρ' hinv.symm⟩

end Certificate

end KLRW
