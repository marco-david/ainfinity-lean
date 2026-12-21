/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.HomotopyModDotsSoundness
public import KLRW.Certificate.HomotopySoundness
public import KLRW.Certificate.KoszulSoundness
public import KLRW.Certificate.Violated
public import KLRW.Exactness.DegreeZero
public import KLRW.Exactness.QuotientSpan

/-! # Certificates of projective resolutions

A raw certificate that passes `RawCertificate.check` is a complex `T` of formal direct summands
of objects of the KLRW category, with a complex `P_•` of projective left modules over the KLRW
algebra `A` (`KLRW/Exactness/LeftModule.lean`). This file collects the finite checks which show
that `P_•` is a projective resolution of `A e_X / A f A e_X`, for the object `X` of the summand of
degree `0` and the violated idempotent `f`.

## Main definitions

* `KLRW.Certificate.checkDegreeZero`: the first summand is the only one of degree `0` and has
  the identity as idempotent, and the components of the differential from degree `1` to
  degree `0` are in `A f A` (`KLRW/Certificate/Violated.lean`).
* `KLRW.Certificate.RawStateWitness`, `KLRW.Certificate.checkStateWitness`: a witness of
  exactness at a state, either a contracting homotopy (`KLRW/Certificate/Homotopy.lean`), a
  contracting homotopy modulo the dots (`KLRW/Certificate/HomotopyModDots.lean`) or a
  comparison with the Koszul complex of the dots (`KLRW/Certificate/Koszul.lean`), and its check.
* `KLRW.Certificate.RawCertificate.projectiveResolution`: the projective resolution of
  `A e_X / A f A e_X` of a certificate that passes the checks.

## Main statements

* `KLRW.Certificate.hasContractingHomotopy_of_checkStateWitness`,
  `KLRW.Certificate.hasContractingHomotopy_of_checkStateWitness_homotopyModDots`,
  `KLRW.Certificate.hasKoszulComparison_of_checkStateWitness`: soundness of the check of a
  witness. A checked witness gives a contracting homotopy (also from a homotopy modulo the
  dots), or a comparison with a Koszul complex, of the complex of morphisms from its state into
  `T`; so this complex is exact
  (`KLRW.IsExactAt`: in positive degrees, and in degree `0` if the state is violated).
* `KLRW.Certificate.RawCertificate.exists_projectiveResolution`: the complex of projective left
  modules of a certificate that passes the checks is the complex of a projective resolution of
  `A e_X / A f A e_X`.
* `KLRW.Certificate.RawCertificate.nonempty_homotopyEquiv_leftChainComplex`: the complexes of
  two certificates that pass the checks, with the same object `X`, are homotopy equivalent.

Exactness at every object, from checked witnesses at some of the states, is in
`KLRW/Certificate/StateReduction.lean`.

The checks are Boolean functions. This file does not evaluate them; a file that evaluates them
with `native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory CategoryTheory.IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S] [DecidableRel Γ.Adj] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## The summands of degree `0` and `1` -/

section DegreeZero

variable (θ P) in
/-- The check on the summands of degree `0` and `1` of a certificate: the first summand has
degree `0` and the identity as idempotent, no other summand has degree `0`, and the entries of
the differential from the summands of degree `1` to the first summand pass `isViolatedElt`,
with the raw elements `facs` as witnesses. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkDegreeZero (cert : RawCertificate S V numRed) (facs : List (RawElt S V numRed)) :
    Bool :=
  (cert.summands.head?.any fun s => decide (s.hdeg = 0) &&
      (normalize θ P (s.idem.sub [(1, ⟨s.state, []⟩)])).isZero) &&
    (cert.summands.tail.all fun t => decide (t.hdeg ≠ 0)) &&
    (List.range cert.summands.length).all fun a =>
      (cert.summands[a]?.all fun t => decide (t.hdeg ≠ 1)) ||
        isViolatedElt θ P facs (cert.dElt a 0)

variable {facs : List (RawElt S V numRed)}

omit [Fintype V] in
lemma checkDegreeZero_eq_true_iff : checkDegreeZero θ P cert facs = true ↔
    (∃ s, cert.summands.head? = some s ∧ s.hdeg = 0 ∧
      (normalize θ P (s.idem.sub [(1, ⟨s.state, []⟩)])).isZero = true) ∧
    (∀ t ∈ cert.summands.tail, t.hdeg ≠ 0) ∧
    ∀ a < cert.summands.length, (∀ t, cert.summands[a]? = some t → t.hdeg ≠ 1) ∨
      isViolatedElt θ P facs (cert.dElt a 0) = true := by
  simp only [checkDegreeZero, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, and_assoc, List.mem_range, Option.all_eq_true]

variable (hdz : checkDegreeZero θ P cert facs = true)

include hdz in
omit [Fintype V] in
/-- A certificate that passes `checkDegreeZero` has a summand. -/
lemma length_pos_of_checkDegreeZero : 0 < cert.summands.length := by
  obtain ⟨⟨s, hs, -⟩, -⟩ := checkDegreeZero_eq_true_iff.1 hdz
  exact List.length_pos_of_ne_nil fun h => by simp [h] at hs

include hdz in
omit [Fintype V] in
/-- In a certificate that passes `checkDegreeZero`, the first summand has degree `0`. -/
lemma hdeg_zero_of_checkDegreeZero :
    (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).hdeg = 0 := by
  obtain ⟨⟨s, hs, h0, -⟩, -⟩ := checkDegreeZero_eq_true_iff.1 hdz
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (length_pos_of_checkDegreeZero hdz),
    Option.some_inj] at hs
  rw [hs, h0]

include hdz in
omit [Fintype V] in
/-- In a certificate that passes `checkDegreeZero`, the summands after the first one do not
have degree `0`. -/
lemma hdeg_succ_ne_zero_of_checkDegreeZero {k : ℕ} (hk : k + 1 < cert.summands.length) :
    cert.summands[k + 1].hdeg ≠ 0 := by
  obtain ⟨-, htail, -⟩ := checkDegreeZero_eq_true_iff.1 hdz
  have hlt : k < cert.summands.tail.length := by rw [List.length_tail]; omega
  have hmem := List.getElem_mem hlt
  rw [List.getElem_tail] at hmem
  exact htail _ hmem

include hdz in
omit [Fintype V] in
/-- In a certificate that passes `checkDegreeZero`, the first summand is the only one of degree
`0`. -/
lemma hdeg_eq_zero_iff_of_checkDegreeZero (a : Fin cert.summands.length) :
    cert.summands[a.1].hdeg = 0 ↔ a = ⟨0, length_pos_of_checkDegreeZero hdz⟩ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨_ | k, ha⟩ := a
    · rfl
    · exact absurd h (hdeg_succ_ne_zero_of_checkDegreeZero hdz ha)
  · rintro rfl
    exact hdeg_zero_of_checkDegreeZero hdz

variable (hcert : cert.check θ P = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The raw element of the empty word at the state of `M`, with coefficient `1`, is the
idempotent `e_M`. -/
lemma _root_.KLRW.Straightening.RawElt.interp_one_nil (M : KLRWObject P) :
    RawElt.interp θ P [(1, ⟨M.toList, []⟩)] = idemMorph θ M := by
  rw [RawElt.interp_singleton, one_smul, RawWord.interp_of_src_eq θ rfl,
    interpGens_of_toOps?_eq_some θ toOps?_nil, wordMorph_nil]

include hdz in
/-- In a certificate that passes `checkDegreeZero`, the idempotent of the first summand is the
identity. -/
lemma idem_zero_of_checkDegreeZero :
    (𝕋).idem ⟨0, length_pos_of_checkDegreeZero hdz⟩ =
      𝟙 ((𝕋).obj ⟨0, length_pos_of_checkDegreeZero hdz⟩) := by
  obtain ⟨⟨s, hs, -, hid⟩, -⟩ := checkDegreeZero_eq_true_iff.1 hdz
  have hpos := length_pos_of_checkDegreeZero hdz
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some_inj] at hs
  subst hs
  refine KLRWCat.hom_ext ?_
  have h := interp_eq_zero_of_isZero_normalize θ hid
  rwa [RawElt.interp_sub, sub_eq_zero,
    ← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert ⟨0, hpos⟩,
    RawElt.interp_one_nil] at h

include hdz in
/-- In a certificate that passes `checkDegreeZero`, the components of the differential from
degree `1` to degree `0` lie in the two-sided ideal `A f A` of the violated idempotent. -/
lemma d_val_mem_span_violatedIdem_of_checkDegreeZero (a b : (𝕋).ι) (ha : (𝕋).deg a = 1)
    (hb : (𝕋).deg b = 0) : ((𝕋).d a b).val ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  obtain ⟨-, -, hv⟩ := checkDegreeZero_eq_true_iff.1 hdz
  obtain rfl := (hdeg_eq_zero_iff_of_checkDegreeZero hdz b).1 hb
  refine interp_mem_span_violatedIdem_of_isViolatedElt (facs := facs)
    ((hv a.1 a.2).resolve_left fun h => h _ (List.getElem?_eq_getElem a.2) ha)

end DegreeZero

/-! ## Exactness at every object -/

section Exactness

variable (S V numRed) in
/-- A witness of exactness of the complex of morphisms from a state into the complex of a
certificate: a contracting homotopy, a contracting homotopy modulo the dots, or a comparison
with the Koszul complex of the dots. -/
inductive RawStateWitness where
  /-- A contracting homotopy: the complex of morphisms from the state is exact. -/
  | homotopy (hom : RawStateHomotopy S V numRed)
  /-- A contracting homotopy modulo the dots (`checkStateHomotopyModDots`): it lifts to a
  contracting homotopy, so the complex of morphisms from the state is exact. If
  `computeBoundaries`, its boundaries are not read but computed by the check
  (`checkStateHomotopyModDotsAuto`). -/
  | homotopyModDots (hom : RawStateHomotopy S V numRed) (computeBoundaries : Bool)
  /-- A comparison with the Koszul complex: the complex is exact in positive degrees. -/
  | comparison (c : RawKoszulComparison S V numRed)

/-- The state of a witness. -/
def RawStateWitness.state : RawStateWitness S V numRed → List (StrandData V numRed)
  | .homotopy hom => hom.state
  | .homotopyModDots hom _ => hom.state
  | .comparison c => c.hom.state

variable (θ P) in
/-- The check of a witness of exactness at a state. A contracting homotopy has no defects and
passes `checkStateHomotopy`. A contracting homotopy modulo the dots passes
`checkStateHomotopyModDots`, or `checkStateHomotopyModDotsAuto` if its boundaries are to be
computed. A comparison with the Koszul complex passes
`checkKoszulComparison`, and is accepted only at a state that is not violated. -/
def checkStateWitness (cert : RawCertificate S V numRed) : RawStateWitness S V numRed → Bool
  | .homotopy hom =>
    (hom.entries.all fun e => e.defect.isEmpty) && checkStateHomotopy θ P cert hom
  | .homotopyModDots hom computeBoundaries =>
    if computeBoundaries then checkStateHomotopyModDotsAuto θ P cert hom
    else checkStateHomotopyModDots θ P cert hom
  | .comparison c => !isViolatedRaw c.hom.state && checkKoszulComparison θ P cert c

variable (hcert : cert.check θ P = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- **Soundness of the check of a contracting homotopy.** A contracting homotopy at the state
of `Y` that passes `checkStateWitness` is a contracting homotopy of the complex of morphisms
from `Y` into the complex of the certificate. -/
theorem hasContractingHomotopy_of_checkStateWitness {hom : RawStateHomotopy S V numRed}
    {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hw : checkStateWitness θ P cert (.homotopy hom) = true) :
    (𝕋).HasContractingHomotopy S (KLRWCat.of θ Y) := by
  rw [checkStateWitness, Bool.and_eq_true, List.all_eq_true] at hw
  exact hasContractingHomotopy_of_checkStateHomotopy hcert hY hw.2
    fun e he => List.isEmpty_iff.1 (hw.1 e he)

/-- **Soundness of the check of a contracting homotopy modulo the dots.** A contracting homotopy
modulo the dots at the state of `Y` that passes `checkStateWitness` lifts to a contracting
homotopy of the complex of morphisms from `Y` into the complex of the certificate. -/
theorem hasContractingHomotopy_of_checkStateWitness_homotopyModDots
    {hom : RawStateHomotopy S V numRed} {b : Bool} {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hw : checkStateWitness θ P cert (.homotopyModDots hom b) = true) :
    (𝕋).HasContractingHomotopy S (KLRWCat.of θ Y) := by
  cases b
  · exact hasContractingHomotopy_of_checkStateHomotopyModDots hcert hY hw
  · exact hasContractingHomotopy_of_checkStateHomotopyModDotsAuto hcert hY hw

/-- **Soundness of the check of a comparison.** A comparison at the state of `Y` that passes
`checkStateWitness` is a comparison of the complex of morphisms from `Y` into the complex of the
certificate with the Koszul complex of the black dots of `Y`, and `Y` is not violated. -/
theorem hasKoszulComparison_of_checkStateWitness {c : RawKoszulComparison S V numRed}
    {Y : KLRWObject P} (hY : Y.toList = c.hom.state)
    (hw : checkStateWitness θ P cert (.comparison c) = true) :
    ¬IsViolated Y ∧ (𝕋).HasKoszulComparison S (KLRWCat.of θ Y)
      {p : Fin P.numStrands // (Y.strandSeq p).color = .black} := by
  rw [checkStateWitness, Bool.and_eq_true, Bool.not_eq_true'] at hw
  refine ⟨fun hv => ?_, hasKoszulComparison_of_checkKoszulComparison hcert hY hw.2⟩
  rw [← isViolatedRaw_toList, hY, hw.1] at hv
  exact absurd hv Bool.false_ne_true

/-- **Soundness of the check of a witness.** A witness at the state of `Y` that passes
`checkStateWitness` is a witness of exactness at `Y` for the complex of the certificate
(`KLRW.HasExactnessWitness`): a contracting homotopy of the complex of morphisms from `Y` (from a
contracting homotopy or from one modulo the dots), or a comparison with the Koszul complex of the
black dots of `Y`, which is then not violated. -/
theorem hasExactnessWitness_of_checkStateWitness {w : RawStateWitness S V numRed}
    {Y : KLRWObject P} (hY : Y.toList = w.state)
    (hw : checkStateWitness θ P cert w = true) : HasExactnessWitness (𝕋) Y := by
  cases w with
  | homotopy hom => exact .inl (hasContractingHomotopy_of_checkStateWitness hcert hY hw)
  | homotopyModDots hom b =>
    exact .inl (hasContractingHomotopy_of_checkStateWitness_homotopyModDots hcert hY hw)
  | comparison c => exact .inr (hasKoszulComparison_of_checkStateWitness hcert hY hw)

/-- **The projective resolution of a certificate.** Let a certificate pass
`RawCertificate.check` and `checkDegreeZero`, with first summand at the object `X`, and let the
complexes of morphisms from all objects into its complex be exact. Then its complex of
projective left modules over the KLRW algebra `A` is a projective resolution of the left ideal
generated by `e_X` in `A / A f A`, that is of the module `A e_X / A f A e_X`, where `f` is the
violated idempotent. -/
noncomputable def RawCertificate.projectiveResolution
    {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt (𝕋) Y) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk
          (idemMorph θ ((𝕋).obj ⟨0, length_pos_of_checkDegreeZero hdz⟩).toKLRWObject) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  leftProjectiveResolutionOfViolated (d_val_mem_span_violatedIdem_of_checkDegreeZero hdz hcert)
    (fun Z hZ => (hex Z).2 hZ) (fun n Y => (hex Y).1 n)
    (fun a => hdeg_eq_zero_iff_of_checkDegreeZero hdz a) (idem_zero_of_checkDegreeZero hdz hcert)

/-- The complex of the projective resolution of a certificate is its complex of projective left
modules. -/
lemma RawCertificate.projectiveResolution_complex {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt (𝕋) Y) :
    (cert.projectiveResolution hcert hdz hex).complex = leftChainComplex (𝕋) :=
  rfl

/-- The object of the first summand of a checked certificate is the object `X` with its state. -/
lemma RawCertificate.toKLRWObject_obj_zero_eq {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P cert facs = true) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ((𝕋).obj ⟨0, length_pos_of_checkDegreeZero hdz⟩).toKLRWObject = X :=
  KLRWObject.toList_injective
    ((cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert _).trans hX.symm)

/-- **The projective resolution of a certificate, at a given object.** The resolution
`RawCertificate.projectiveResolution`, for an object `X` with the state of the first summand:
a projective resolution of the left ideal generated by `e_X` in `A / A f A`. -/
noncomputable def RawCertificate.projectiveResolutionAt {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt (𝕋) Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  (cert.projectiveResolution hcert hdz hex).ofIso
    (eqToIso (by rw [cert.toKLRWObject_obj_zero_eq hcert hdz hX]))

/-- The complex of `RawCertificate.projectiveResolutionAt` is the complex of projective left
modules of the certificate. -/
lemma RawCertificate.projectiveResolutionAt_complex {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt (𝕋) Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    (cert.projectiveResolutionAt hcert hdz hex hX).complex = leftChainComplex (𝕋) :=
  rfl

/-- **The complex of a certificate is a projective resolution.** Let a certificate pass
`RawCertificate.check` and `checkDegreeZero`, and let the complexes of morphisms from all
objects into its complex be exact (`KLRW.IsExactAt`). Then the complex of projective
left modules of the certificate is the complex of a projective resolution of the left ideal
generated by `e_X` in `A / A f A`, for an object `X` with the state of the first summand and
the violated idempotent `f`. (The type `ProjectiveResolution M` alone would say little: every
module has a projective resolution.) -/
theorem RawCertificate.exists_projectiveResolution {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt (𝕋) Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})),
      R.complex = leftChainComplex (𝕋) :=
  ⟨_, cert.projectiveResolutionAt_complex hcert hdz hex hX⟩

/-- **The same, for the module as a left ideal of the quotient ring.** The module of
`RawCertificate.exists_projectiveResolution` is the left ideal generated by the class of `e_X`
in the ring `A / A f A`, as an `A`-module by restriction of scalars along `A → A / A f A`
(`Ideal.Quotient.spanRestrictScalarsIso`). This is the form in which the cup module is defined
on the branch `L_lambda` (`KLRW.cupModuleCat`). -/
theorem RawCertificate.exists_projectiveResolution_restrictScalars
    {facs : List (RawElt S V numRed)} (hdz : checkDegreeZero θ P cert facs = true)
    (hex : ∀ Y : KLRWObject P, IsExactAt (𝕋) Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ∃ R : ProjectiveResolution ((ModuleCat.restrictScalars
        (Ideal.Quotient.mk (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)).obj
          (ModuleCat.of _ (Submodule.span
            (KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)
            {Ideal.Quotient.mk (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal
              (idemMorph θ X)}))),
      R.complex = leftChainComplex (𝕋) :=
  (ProjectiveResolution.exists_complex_eq_iff_of_iso
    (Ideal.Quotient.spanRestrictScalarsIso _ _) _).1
    (cert.exists_projectiveResolution hcert hdz hex hX)

end Exactness

/-! ## Uniqueness up to homotopy equivalence -/

/-- **Two certified complexes of the same module are homotopy equivalent.** Let two
certificates pass `RawCertificate.check` and `checkDegreeZero`, with exact complexes of
morphisms from all objects (`KLRW.IsExactAt`) and with first summands at the same object `X`.
Their complexes of projective left modules both resolve `A e_X / A f A e_X`, so they are
homotopy equivalent (`CategoryTheory.ProjectiveResolution.homotopyEquiv`), whatever the
summands and the differentials of the two certificates are. In particular the result of an
untrusted computation of the resolution is determined up to homotopy equivalence, once it
passes the checks. -/
theorem RawCertificate.nonempty_homotopyEquiv_leftChainComplex
    {cert₁ cert₂ : RawCertificate S V numRed} (h₁ : cert₁.check θ P = true)
    (h₂ : cert₂.check θ P = true) {facs₁ facs₂ : List (RawElt S V numRed)}
    (hdz₁ : checkDegreeZero θ P cert₁ facs₁ = true)
    (hdz₂ : checkDegreeZero θ P cert₂ facs₂ = true)
    (hex₁ : ∀ Y : KLRWObject P, IsExactAt (cert₁.toIdempotentSumComplexOfCheck θ P h₁) Y)
    (hex₂ : ∀ Y : KLRWObject P, IsExactAt (cert₂.toIdempotentSumComplexOfCheck θ P h₂) Y)
    {X : KLRWObject P}
    (hX₁ : X.toList = (cert₁.summands[0]'(length_pos_of_checkDegreeZero hdz₁)).state)
    (hX₂ : X.toList = (cert₂.summands[0]'(length_pos_of_checkDegreeZero hdz₂)).state) :
    Nonempty (HomotopyEquiv (leftChainComplex (cert₁.toIdempotentSumComplexOfCheck θ P h₁))
      (leftChainComplex (cert₂.toIdempotentSumComplexOfCheck θ P h₂))) :=
  ⟨(cert₁.projectiveResolutionAt h₁ hdz₁ hex₁ hX₁).homotopyEquiv
    (cert₂.projectiveResolutionAt h₂ hdz₂ hex₂ hX₂)⟩

end KLRW.Certificate
