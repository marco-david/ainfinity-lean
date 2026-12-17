/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.StateReduction

/-! # The projective resolution of a certificate over other coefficient rings

A certificate is checked over one ring `S` of coefficients, such as `ℤ`, where equality is
decidable. This file shows that its complex is a projective resolution over every commutative
ring `T` with a homomorphism `f : S →+* T`, for the KLRW algebra with the parameters `θ.map f`:
no check is evaluated again.

Exactness alone does not survive a change of the coefficients, but its witnesses do. The
morphisms of the KLRW category have a basis that does not depend on the coefficients
(`KLRW.conormalBasis`), and base change carries the basis over `S` to the basis over `T`
(`homMap_baseChange_homBasis`). So a contracting homotopy, or a comparison with a Koszul
complex, of a complex of morphisms over `S` gives one over `T`
(`KLRW/Exactness/BaseChange.lean`, `KLRW/Exactness/KoszulComparison.lean`). The reductions of
the other states are factorizations of identities in the KLRW algebra, which base change
preserves (`KLRW/Certificate/StateReduction.lean`).

## Main statements

* `KLRW.Certificate.homMap_baseChange_homBasis`: base change carries the basis of the families
  of morphisms to the basis.
* `KLRW.Certificate.hasContractingHomotopy_map_baseChange`,
  `KLRW.Certificate.hasKoszulComparison_map_baseChange`: base change of the witnesses of
  exactness, for any complex of formal direct summands of the KLRW category.
* `KLRW.Certificate.RawCertificate.isExactAt_map_of_checkStateReductions`: exactness at every
  object, over `T`.
* `KLRW.Certificate.RawCertificate.exists_projectiveResolution_baseChange`: the complex of
  projective left modules over the KLRW algebra over `T` of a certificate that passes the checks
  over `S` is the complex of a projective resolution of `A e_X / A f A e_X`.

The checks are Boolean functions. This file does not evaluate them; a file that evaluates them
with `native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {S T V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S] [CommRing T] (f : S →+* T) {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ numRed}

/-- Base change maps the violated idempotent to the violated idempotent. -/
@[simp]
lemma KLRWAlg.baseChange_violatedIdem :
    KLRWAlg.baseChange f θ (violatedIdem θ P) = violatedIdem (θ.map f) P := by
  simp only [violatedIdem, map_sum, KLRWAlg.baseChange_idemMorph]

/-- Base change maps the two-sided ideal of the violated idempotent into the two-sided ideal of
the violated idempotent. -/
lemma KLRWAlg.baseChange_mem_span_violatedIdem {x : KLRWAlg θ P}
    (hx : x ∈ TwoSidedIdeal.span {violatedIdem θ P}) :
    KLRWAlg.baseChange f θ x ∈ TwoSidedIdeal.span {violatedIdem (θ.map f) P} := by
  have h : TwoSidedIdeal.span {violatedIdem θ P} ≤
      TwoSidedIdeal.comap (KLRWAlg.baseChange f θ)
        (TwoSidedIdeal.span {violatedIdem (θ.map f) P}) :=
    TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_comap _).2 (by
      rw [KLRWAlg.baseChange_violatedIdem]
      exact TwoSidedIdeal.subset_span rfl)))
  exact (TwoSidedIdeal.mem_comap _).1 (h hx)

/-- Base change carries the reflected basis over `S` to the reflected basis over `T`. -/
lemma baseChange_conormalBasis {X Y : KLRWObject P} (i : normalIndexSet X Y) :
    KLRWAlg.baseChange f θ (conormalBasis θ Y X i : KLRWAlg θ P) =
      (conormalBasis (θ.map f) Y X i : KLRWAlg (θ.map f) P) := by
  have hL := count_flatMap_finRange_replicate i.1.1
  rw [coe_conormalBasis i hL, coe_conormalBasis i hL, conormalMorph, conormalMorph,
    KLRWAlg.baseChange_wordMorph]

end KLRW

namespace KLRW.Certificate

open CategoryTheory CategoryTheory.IdempotentSumComplex KLRW.Straightening

variable {S T V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S] [CommRing T] (f : S →+* T) {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ numRed}

/-! ## Witnesses of exactness, for any complex -/

section Witness

variable (𝕋 : IdempotentSumComplex (KLRWCat θ P)) (Y : KLRWObject P)

/-- Base change carries the basis of the families of morphisms from `Y` into the summands of a
complex to the basis of the families of morphisms into the summands of its base change. -/
lemma homMap_baseChange_homBasis (β : Σ a : 𝕋.ι, normalIndexSet (𝕋.obj a).toKLRWObject Y) :
    homMap f (KLRWCat.baseChange f θ) (KLRWCat.baseChange_map_smul f θ) 𝕋 (KLRWCat.of θ Y)
      (homBasis Y 𝕋 β) = homBasis Y (𝕋.map (KLRWCat.baseChange f θ)) β := by
  classical
  funext a
  refine Eq.trans ?_ (congrFun (homBasis_apply Y (𝕋.map (KLRWCat.baseChange f θ)) β) a).symm
  rw [homMap_apply, homBasis_apply]
  by_cases h : a = β.1
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact KLRWCat.hom_ext (baseChange_conormalBasis f β.2)
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Functor.map_zero]
    rfl

/-- **Base change of a contracting homotopy.** A contracting homotopy of the complex of
morphisms from `Y` into a complex of formal direct summands of the KLRW category gives one
over every ring of coefficients. -/
theorem hasContractingHomotopy_map_baseChange
    (h : 𝕋.HasContractingHomotopy S (KLRWCat.of θ Y)) :
    (𝕋.map (KLRWCat.baseChange f θ)).HasContractingHomotopy T (KLRWCat.of (θ.map f) Y) :=
  h.map (homBasis Y 𝕋) (homBasis Y (𝕋.map (KLRWCat.baseChange f θ)))
    (homMap_baseChange_homBasis f 𝕋 Y)

/-- **Base change of a comparison with a Koszul complex.** A comparison of the complex of
morphisms from `Y` into a complex of formal direct summands of the KLRW category with a Koszul
complex gives one over every ring of coefficients. -/
theorem hasKoszulComparison_map_baseChange {σ : Type*} [LinearOrder σ] [Fintype σ]
    (h : 𝕋.HasKoszulComparison S (KLRWCat.of θ Y) σ) :
    (𝕋.map (KLRWCat.baseChange f θ)).HasKoszulComparison T (KLRWCat.of (θ.map f) Y) σ :=
  h.map (homBasis Y 𝕋) (homBasis Y (𝕋.map (KLRWCat.baseChange f θ)))
    (homMap_baseChange_homBasis f 𝕋 Y)

end Witness

/-! ## The complex of a certificate -/

variable [DecidableRel Γ.Adj] [DecidableEq S] {fuel : ℕ} {cert : RawCertificate S V numRed}
variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

variable {hcert} in
/-- After base change, the complexes of morphisms are exact at the states of the first list of
`RawCertificate.IsExactAtStates`. -/
lemma RawCertificate.IsExactAtStates.isExactAt_map
    {states acyclic : List (List (StrandData V numRed))}
    (h : cert.IsExactAtStates hcert states acyclic) (Y : KLRWObject P)
    (hY : Y.toList ∈ states) : IsExactAt ((𝕋).map (KLRWCat.baseChange f θ)) Y :=
  (h.hasWitness Y hY).elim
    (fun hh => .of_hasContractingHomotopy (hasContractingHomotopy_map_baseChange f _ Y hh))
    fun hc => .of_hasKoszulComparison hc.1 (hasKoszulComparison_map_baseChange f _ Y hc.2)

variable {hcert} in
/-- **Exactness at every object, over another ring of coefficients.** Under the hypotheses of
`RawCertificate.isExactAt_of_checkStateReductions`, which are checked over `S`, the complexes of
morphisms from all objects into the base change of the complex of the certificate are exact. -/
theorem RawCertificate.isExactAt_map_of_checkStateReductions [Hashable V]
    {base acyclic : List (List (StrandData V numRed))}
    (hbase : cert.IsExactAtStates hcert base acyclic)
    {reds : List (RawStateReduction S V numRed)}
    (hreds : checkStateReductionChain θ P fuel (Std.HashSet.ofList acyclic)
      (Std.HashSet.ofList base) reds = true)
    {st : List (StrandData V numRed)} (hst : RawState.isValid P st = true)
    (hcover : coversAllStates P st (base ++ reds.map (·.state)) = true)
    (Y : KLRWObject P) : IsExactAt ((𝕋).map (KLRWCat.baseChange f θ)) Y :=
  isExactAt_of_coversAllStates (f := f) rfl _ (hbase.isExactAt_map f)
    (fun Z hZ => (hasContractingHomotopy_map_baseChange f _ Z
      (hbase.hasContractingHomotopy Z hZ)).isExactInDegree) hreds hst hcover Y

/-- **The complex of a certificate is a projective resolution over every ring of
coefficients.** Let a certificate pass `RawCertificate.check` and `checkDegreeZero` over `S`, and
let the complexes of morphisms from all objects into the base change of its complex along
`f : S →+* T` be exact (`KLRW.IsExactAt`; see
`RawCertificate.isExactAt_map_of_checkStateReductions`). Then the complex of projective left
modules over the KLRW algebra `A` over `T`, with the parameters `θ.map f`, is the complex of a
projective resolution of the left ideal generated by `e_X` in `A / A f A`, for an object `X`
with the state of the first summand and the violated idempotent `f`. -/
theorem RawCertificate.exists_projectiveResolution_baseChange {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt ((𝕋).map (KLRWCat.baseChange f θ)) Y)
    {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg (θ.map f) P)
        (Submodule.span (KLRWAlg (θ.map f) P)
          {(Submodule.Quotient.mk (idemMorph (θ.map f) X) : KLRWAlg (θ.map f) P ⧸
            (TwoSidedIdeal.span {violatedIdem (θ.map f) P}).asIdeal)})),
      R.complex = leftChainComplex ((𝕋).map (KLRWCat.baseChange f θ)) := by
  have hpos := length_pos_of_checkDegreeZero hdz
  have hd : ∀ a b, ((𝕋).map (KLRWCat.baseChange f θ)).deg a = 1 →
      ((𝕋).map (KLRWCat.baseChange f θ)).deg b = 0 →
      (((𝕋).map (KLRWCat.baseChange f θ)).d a b).val ∈
        TwoSidedIdeal.span {violatedIdem (θ.map f) P} := fun a b ha hb =>
    KLRWAlg.baseChange_mem_span_violatedIdem f
      (d_val_mem_span_violatedIdem_of_checkDegreeZero hdz hcert a b ha hb)
  have hid : ((𝕋).map (KLRWCat.baseChange f θ)).idem ⟨0, hpos⟩ = 𝟙 _ :=
    (congrArg (KLRWCat.baseChange f θ).map (idem_zero_of_checkDegreeZero hdz hcert)).trans
      ((KLRWCat.baseChange f θ).map_id _)
  exact ⟨(leftProjectiveResolutionOfViolated hd (fun Z hZ => (hex Z).2 hZ)
    (fun n Y => (hex Y).1 n) (fun a => hdeg_eq_zero_iff_of_checkDegreeZero hdz a) hid).ofIso
      (eqToIso (by rw [show (((𝕋).map (KLRWCat.baseChange f θ)).obj ⟨0, hpos⟩).toKLRWObject = X
        from cert.toKLRWObject_obj_zero_eq hcert hdz hX])), rfl⟩

end KLRW.Certificate
