/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.HomotopySoundness
public import KLRW.Certificate.KoszulSoundness
public import KLRW.Certificate.Violated
public import KLRW.Exactness.DegreeZero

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
  exactness at a state, either a contracting homotopy (`KLRW/Certificate/Homotopy.lean`) or a
  comparison with the Koszul complex of the dots (`KLRW/Certificate/Koszul.lean`), and its check.
* `KLRW.Certificate.RawCertificate.IsExactAt`: the complex of morphisms from an object into `T`
  is exact in positive degrees, and in degree `0` if the object is violated.
* `KLRW.Certificate.RawCertificate.projectiveResolution`: the projective resolution of
  `A e_X / A f A e_X` of a certificate that passes the checks.

## Main statements

* `KLRW.Certificate.exists_homD_eq_of_checkStateHomotopy`: at a state with a checked contracting
  homotopy, the complex of morphisms into `T` is exact in every degree.
* `KLRW.Certificate.isExactAt_of_checkStateWitness`: soundness of the check of a witness.
* `KLRW.Certificate.RawCertificate.exists_projectiveResolution`: the complex of projective left
  modules of a certificate that passes the checks is the complex of a projective resolution of
  `A e_X / A f A e_X`.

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
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {fuel : ℕ}
variable {cert : RawCertificate S V numRed}

/-! ## Exactness at a state with a contracting homotopy -/

section Homotopy

variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- **Exactness at a contractible state.** At a state `Y` with a checked contracting homotopy,
every cycle of degree `n` in the image of the idempotent, in the complex of morphisms from `Y`
into the complex of the certificate, is the boundary of an element of degree `n + 1`. -/
theorem exists_homD_eq_of_checkStateHomotopy {hom : RawStateHomotopy S V numRed}
    {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P fuel cert hom = true)
    (hdef : ∀ e ∈ hom.entries, e.defect = []) {n : ℕ} {z : (𝕋).HomFrom (KLRWCat.of θ Y)}
    (hn : ∀ a, (𝕋).deg a ≠ n → z a = 0) (hz : (𝕋).homIdem S _ z = z)
    (hD : (𝕋).homD S _ z = 0) :
    ∃ w : (𝕋).HomFrom (KLRWCat.of θ Y), (∀ a, (𝕋).deg a ≠ n + 1 → w a = 0) ∧
      (𝕋).homIdem S _ w = w ∧ (𝕋).homD S _ w = z := by
  obtain ⟨h, hh⟩ := exists_homotopy_of_checkStateHomotopy hcert hY hhom hdef
  exact exists_homD_eq_of_degree h (fun z _ => hh z) hn hz hD

end Homotopy

/-! ## The summands of degree `0` and `1` -/

section DegreeZero

variable (θ P fuel) in
/-- The check on the summands of degree `0` and `1` of a certificate: the first summand has
degree `0` and the identity as idempotent, no other summand has degree `0`, and the entries of
the differential from the summands of degree `1` to the first summand pass `isViolatedElt`,
with the raw elements `facs` as witnesses. -/
def checkDegreeZero (cert : RawCertificate S V numRed) (facs : List (RawElt S V numRed)) :
    Bool :=
  (cert.summands.head?.any fun s => decide (s.hdeg = 0) &&
      (normalize θ P fuel (s.idem.sub [(1, ⟨s.state, []⟩)])).isZero) &&
    (cert.summands.tail.all fun t => decide (t.hdeg ≠ 0)) &&
    (List.range cert.summands.length).all fun a =>
      (cert.summands[a]?.all fun t => decide (t.hdeg ≠ 1)) ||
        isViolatedElt θ P fuel facs (cert.dElt a 0)

variable {facs : List (RawElt S V numRed)}

omit [Fintype V] in
lemma checkDegreeZero_eq_true_iff : checkDegreeZero θ P fuel cert facs = true ↔
    (∃ s, cert.summands.head? = some s ∧ s.hdeg = 0 ∧
      (normalize θ P fuel (s.idem.sub [(1, ⟨s.state, []⟩)])).isZero = true) ∧
    (∀ t ∈ cert.summands.tail, t.hdeg ≠ 0) ∧
    ∀ a < cert.summands.length, (∀ t, cert.summands[a]? = some t → t.hdeg ≠ 1) ∨
      isViolatedElt θ P fuel facs (cert.dElt a 0) = true := by
  simp only [checkDegreeZero, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, and_assoc, List.mem_range, Option.all_eq_true]

variable (hdz : checkDegreeZero θ P fuel cert facs = true)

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

variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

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
    ← cert.toIdempotentSumComplexOfCheck_obj_toList θ P fuel hcert ⟨0, hpos⟩,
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
certificate: a contracting homotopy, or a comparison with the Koszul complex of the dots. -/
inductive RawStateWitness where
  /-- A contracting homotopy: the complex of morphisms from the state is exact. -/
  | homotopy (hom : RawStateHomotopy S V numRed)
  /-- A comparison with the Koszul complex: the complex is exact in positive degrees. -/
  | comparison (c : RawKoszulComparison S V numRed)

/-- The state of a witness. -/
def RawStateWitness.state : RawStateWitness S V numRed → List (StrandData V numRed)
  | .homotopy hom => hom.state
  | .comparison c => c.hom.state

variable (θ P fuel) in
/-- The check of a witness of exactness at a state. A contracting homotopy has no defects and
passes `checkStateHomotopy`. A comparison with the Koszul complex passes
`checkKoszulComparison`, and is accepted only at a state that is not violated. -/
def checkStateWitness (cert : RawCertificate S V numRed) : RawStateWitness S V numRed → Bool
  | .homotopy hom =>
    (hom.entries.all fun e => e.defect.isEmpty) && checkStateHomotopy θ P fuel cert hom
  | .comparison c => !isViolatedRaw c.hom.state && checkKoszulComparison θ P fuel cert c

variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- The complex of the morphisms from the object `Y` into the complex of the certificate is
exact in positive degrees, and also in degree `0` if `Y` is violated. Exactness is stated for
the families in the image of the idempotent (`IdempotentSumComplex.IsExactInDegree`). -/
def RawCertificate.IsExactAt (Y : KLRWObject P) : Prop :=
  (∀ n : ℕ, (𝕋).IsExactInDegree S (KLRWCat.of θ Y) (n + 1)) ∧
    (IsViolated Y → (𝕋).IsExactInDegree S (KLRWCat.of θ Y) 0)

/-- A contracting homotopy at the state of `Y` that passes `checkStateWitness` shows that the
complex of morphisms from `Y` is exact in every degree. -/
theorem isExactInDegree_of_checkStateWitness_homotopy {hom : RawStateHomotopy S V numRed}
    {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hw : checkStateWitness θ P fuel cert (.homotopy hom) = true) (n : ℕ) :
    (𝕋).IsExactInDegree S (KLRWCat.of θ Y) n := by
  rw [checkStateWitness, Bool.and_eq_true, List.all_eq_true] at hw
  exact fun z hn hz hD => exists_homD_eq_of_checkStateHomotopy hcert hY hw.2
    (fun e he => List.isEmpty_iff.1 (hw.1 e he)) hn hz hD

/-- **Soundness of the check of a witness.** A witness at the state of `Y` that passes
`checkStateWitness` shows that the complex of morphisms from `Y` is exact. -/
theorem isExactAt_of_checkStateWitness {w : RawStateWitness S V numRed} {Y : KLRWObject P}
    (hY : Y.toList = w.state) (hw : checkStateWitness θ P fuel cert w = true) :
    cert.IsExactAt hcert Y := by
  cases w with
  | homotopy hom =>
    exact ⟨fun n => isExactInDegree_of_checkStateWitness_homotopy hcert hY hw (n + 1),
      fun _ => isExactInDegree_of_checkStateWitness_homotopy hcert hY hw 0⟩
  | comparison c =>
    rw [checkStateWitness, Bool.and_eq_true, Bool.not_eq_true'] at hw
    change Y.toList = c.hom.state at hY
    refine ⟨fun n z hn hz hD => exists_homD_eq_of_checkKoszulComparison hcert hY hw.2 hn hz hD,
      fun hv => ?_⟩
    rw [← isViolatedRaw_toList, hY, hw.1] at hv
    exact absurd hv Bool.false_ne_true

/-- **The projective resolution of a certificate.** Let a certificate pass
`RawCertificate.check` and `checkDegreeZero`, with first summand at the object `X`, and let the
complexes of morphisms from all objects into its complex be exact. Then its complex of
projective left modules over the KLRW algebra `A` is a projective resolution of the left ideal
generated by `e_X` in `A / A f A`, that is of the module `A e_X / A f A e_X`, where `f` is the
violated idempotent. -/
noncomputable def RawCertificate.projectiveResolution
    {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, cert.IsExactAt hcert Y) :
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
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, cert.IsExactAt hcert Y) :
    (cert.projectiveResolution hcert hdz hex).complex = leftChainComplex (𝕋) :=
  rfl

/-- The object of the first summand of a checked certificate is the object `X` with its state. -/
lemma RawCertificate.toKLRWObject_obj_zero_eq {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ((𝕋).obj ⟨0, length_pos_of_checkDegreeZero hdz⟩).toKLRWObject = X :=
  KLRWObject.toList_injective
    ((cert.toIdempotentSumComplexOfCheck_obj_toList θ P fuel hcert _).trans hX.symm)

/-- **The projective resolution of a certificate, at a given object.** The resolution
`RawCertificate.projectiveResolution`, for an object `X` with the state of the first summand:
a projective resolution of the left ideal generated by `e_X` in `A / A f A`. -/
noncomputable def RawCertificate.projectiveResolutionAt {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, cert.IsExactAt hcert Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  (cert.projectiveResolution hcert hdz hex).ofIso
    (eqToIso (by rw [cert.toKLRWObject_obj_zero_eq hcert hdz hX]))

/-- The complex of `RawCertificate.projectiveResolutionAt` is the complex of projective left
modules of the certificate. -/
lemma RawCertificate.projectiveResolutionAt_complex {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, cert.IsExactAt hcert Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    (cert.projectiveResolutionAt hcert hdz hex hX).complex = leftChainComplex (𝕋) :=
  rfl

/-- **The complex of a certificate is a projective resolution.** Let a certificate pass
`RawCertificate.check` and `checkDegreeZero`, and let the complexes of morphisms from all
objects into its complex be exact (`RawCertificate.IsExactAt`). Then the complex of projective
left modules of the certificate is the complex of a projective resolution of the left ideal
generated by `e_X` in `A / A f A`, for an object `X` with the state of the first summand and
the violated idempotent `f`. (The type `ProjectiveResolution M` alone would say little: every
module has a projective resolution.) -/
theorem RawCertificate.exists_projectiveResolution {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, cert.IsExactAt hcert Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})),
      R.complex = leftChainComplex (𝕋) :=
  ⟨_, cert.projectiveResolutionAt_complex hcert hdz hex hX⟩

end Exactness

end KLRW.Certificate
