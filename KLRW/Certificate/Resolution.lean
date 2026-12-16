/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.HomotopySoundness
public import KLRW.Certificate.KoszulSoundness
public import KLRW.Exactness.DegreeZero
public import KLRW.Straightening.AllStates

/-! # Certificates of projective resolutions

A raw certificate that passes `RawCertificate.check` is a complex `T` of formal direct summands
of objects of the KLRW category, with a complex `P_•` of projective left modules over the KLRW
algebra `A` (`KLRW/Exactness/LeftModule.lean`). This file collects the finite checks which show
that `P_•` is a projective resolution of `A e_X / A f A e_X`, for the object `X` of the summand of
degree `0` and the violated idempotent `f`.

## Main definitions

* `KLRW.Certificate.isViolatedRaw`: the test whether a raw state is violated.
* `KLRW.Certificate.passesViolated`, `KLRW.Certificate.isViolatedElt`: tests that a raw word,
  or a raw element, is in the two-sided ideal `A f A`.
* `KLRW.Certificate.checkDegreeZero`: the first summand is the only one of degree `0` and has
  the identity as idempotent, and the components of the differential from degree `1` to
  degree `0` are in `A f A`.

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
* `KLRW.Certificate.isExactAt_of_forall_checkStateWitnesses`: exactness at every object, from
  checked witnesses at all states (`KLRW.Straightening.allStates`).

The checks are Boolean functions. This file does not evaluate them; a file that evaluates them
with `native_decide` must say so (see `AGENTS.md`).
-/

@[expose] public section

namespace CategoryTheory.IdempotentSumComplex

variable {C : Type*} [Category C] [Preadditive C] {R : Type*} [Semiring R] [Linear R C]
variable {T : IdempotentSumComplex C} {Y : C}

/-- A family of morphisms into the summands of degree `0` is a cycle. -/
lemma homD_eq_zero_of_degree_zero {z : T.HomFrom Y} (hn : ∀ a, T.deg a ≠ 0 → z a = 0) :
    T.homD R Y z = 0 := by
  ext b
  rw [homD_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : T.deg a = 0
  · rw [T.d_eq_zero a b (by omega), Limits.comp_zero]
  · rw [hn a ha, Limits.zero_comp]

end CategoryTheory.IdempotentSumComplex

namespace KLRW.Certificate

open CategoryTheory CategoryTheory.IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-- Whether the raw state is violated: its leftmost or its rightmost strand is black. -/
def isViolatedRaw (st : List (StrandData V numRed)) : Bool :=
  decide (0 < st.length) && (!isRedAt st 0 || !isRedAt st (st.length - 1))

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

lemma strandColor_ne_red_iff (c : StrandColor) : ¬ c = .red ↔ c = .black := by
  cases c <;> simp

/-- The raw test `isViolatedRaw` decides whether an object is violated. -/
theorem isViolatedRaw_toList {P : KLRWStructure Γ numRed} (Y : KLRWObject P) :
    isViolatedRaw Y.toList = true ↔ IsViolated Y := by
  by_cases h : 0 < P.numStrands
  · have hl : IsLeftViolated Y ↔ (Y.strandSeq ⟨0, h⟩).color = .black := exists_prop_of_true h
    have hr : IsRightViolated Y ↔
        (Y.strandSeq ⟨P.numStrands - 1, by omega⟩).color = .black := exists_prop_of_true h
    rw [IsViolated, hl, hr, or_comm]
    simp [isViolatedRaw, h, isRedAt_toList Y 0 h,
      isRedAt_toList Y (P.numStrands - 1) (by omega), strandColor_ne_red_iff]
  · simp [isViolatedRaw, IsViolated, IsLeftViolated, IsRightViolated, h]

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
  have hr : dotsExtension hcert Y hom.defect = 0 := (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => by
    rw [dotsExtension_homBasis _ a i (count_flatMap_finRange_replicate i.1.1),
      RawStateHomotopy.defect_eq_nil hdef, RawVec.toHomFrom_nil, map_zero,
      LinearMap.zero_apply]
  refine exists_homD_eq_of_degree (dotsExtension hcert Y hom.image) (fun z _ => ?_) hn hz hD
  simpa [hr] using homotopy_dotsExtension hY hhom z

end Homotopy

/-! ## Elements of the two-sided ideal of the violated idempotent -/

section ViolatedIdeal

/-- Whether a raw word passes through a violated state: the state reached after some of its
first generators (none, or all of them, included) is violated. -/
def passesViolated (w : RawWord V numRed) : Bool :=
  w.gens.tails.any fun g => isViolatedRaw (endState w.src g)

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A raw word that passes through a violated state is in the two-sided ideal `A f A` of the
violated idempotent. -/
theorem interp_mem_span_violatedIdem_of_passesViolated {w : RawWord V numRed}
    (h : passesViolated w = true) :
    w.interp θ P ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  by_cases hex : ∃ M : KLRWObject P, M.toList = w.src
  · obtain ⟨M, hM⟩ := hex
    obtain ⟨g, hg, hv⟩ := List.any_eq_true.1 h
    obtain ⟨g', hg'⟩ := (List.mem_tails _ _).1 hg
    rw [RawWord.interp_of_src_eq θ hM.symm, ← hg']
    cases hops : toOps? P g with
    | none =>
      rw [interpGens_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inr hops))]
      exact zero_mem _
    | some ops =>
      rw [← hM, endState_toList M hops, isViolatedRaw_toList] at hv
      rw [interpGens_append θ hops, ← (violatedIdem_mul_of_mem
        (interpGens_mem_klrwHom θ hops)).trans (ite_eq_left hv), ← mul_assoc]
      exact TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  · rw [RawWord.interp_of_forall_ne θ fun M hM => hex ⟨M, hM⟩]
    exact zero_mem _

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A raw element all of whose words pass through a violated state is in the two-sided ideal
`A f A` of the violated idempotent. -/
theorem interp_mem_span_violatedIdem_of_all_passesViolated {x : RawElt S V numRed}
    (h : (x.all fun t => passesViolated t.2) = true) :
    RawElt.interp θ P x ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  induction x with
  | nil => exact zero_mem _
  | cons t x ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [RawElt.interp_cons, Algebra.smul_def]
    exact add_mem (TwoSidedIdeal.mul_mem_left _ _ _
      (interp_mem_span_violatedIdem_of_passesViolated h.1)) (ih h.2)

variable (θ P fuel) in
/-- A test that a raw element is in the two-sided ideal `A f A` of the violated idempotent: all
its words pass through a violated state, or it straightens to the same element as one of the
given raw elements `facs`, all of whose words pass through a violated state. -/
def isViolatedElt (facs : List (RawElt S V numRed)) (x : RawElt S V numRed) : Bool :=
  (x.all fun t => passesViolated t.2) || facs.any fun y =>
    (y.all fun t => passesViolated t.2) && (normalize θ P fuel (x.sub y)).IsZero

/-- A raw element that passes `isViolatedElt` is in the two-sided ideal `A f A` of the violated
idempotent. -/
theorem interp_mem_span_violatedIdem_of_isViolatedElt {facs : List (RawElt S V numRed)}
    {x : RawElt S V numRed} (h : isViolatedElt θ P fuel facs x = true) :
    RawElt.interp θ P x ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  rw [isViolatedElt, Bool.or_eq_true, List.any_eq_true] at h
  obtain h | ⟨y, -, hy⟩ := h
  · exact interp_mem_span_violatedIdem_of_all_passesViolated h
  · rw [Bool.and_eq_true] at hy
    have hxy := interp_eq_zero_of_isZero_normalize θ hy.2
    rw [RawElt.interp_sub, sub_eq_zero] at hxy
    exact hxy ▸ interp_mem_span_violatedIdem_of_all_passesViolated hy.1

end ViolatedIdeal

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
      (normalize θ P fuel (s.idem.sub [(1, ⟨s.state, []⟩)])).IsZero) &&
    (cert.summands.tail.all fun t => decide (t.hdeg ≠ 0)) &&
    (List.range cert.summands.length).all fun a =>
      (cert.summands[a]?.all fun t => decide (t.hdeg ≠ 1)) ||
        isViolatedElt θ P fuel facs (cert.dElt a 0)

variable {facs : List (RawElt S V numRed)}

omit [Fintype V] in
lemma checkDegreeZero_eq_true_iff : checkDegreeZero θ P fuel cert facs = true ↔
    (∃ s, cert.summands.head? = some s ∧ s.hdeg = 0 ∧
      (normalize θ P fuel (s.idem.sub [(1, ⟨s.state, []⟩)])).IsZero = true) ∧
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
/-- In a certificate that passes `checkDegreeZero`, the first summand is the only one of degree
`0`. -/
lemma hdeg_eq_zero_iff_of_checkDegreeZero (a : Fin cert.summands.length) :
    cert.summands[a.1].hdeg = 0 ↔ a = ⟨0, length_pos_of_checkDegreeZero hdz⟩ := by
  obtain ⟨⟨s, hs, h0, -⟩, htail, -⟩ := checkDegreeZero_eq_true_iff.1 hdz
  have hpos := length_pos_of_checkDegreeZero hdz
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := a
    cases a with
    | zero => rfl
    | succ k =>
      have hlt : k < cert.summands.tail.length := by rw [List.length_tail]; omega
      have hmem := List.getElem_mem hlt
      rw [List.getElem_tail] at hmem
      exact absurd h (htail _ hmem)
  · rintro rfl
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, Option.some_inj] at hs
    rw [hs, h0]

variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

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
  rw [RawElt.interp_sub, sub_eq_zero, RawElt.interp_singleton, one_smul,
    RawWord.interp_of_src_eq θ (M := ((𝕋).obj ⟨0, hpos⟩).toKLRWObject)
      (obj_toList_of_check (hcert := hcert) ⟨0, hpos⟩).symm,
    interpGens_of_toOps?_eq_some θ toOps?_nil, wordMorph_nil] at h
  exact h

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

variable (θ P fuel) in
/-- Whether every state of the list `states` has a witness in the list `ws` that passes
`checkStateWitness`. -/
def checkStateWitnesses (cert : RawCertificate S V numRed)
    (ws : List (RawStateWitness S V numRed)) (states : List (List (StrandData V numRed))) :
    Bool :=
  states.all fun st => ws.any fun w => decide (w.state = st) && checkStateWitness θ P fuel cert w

variable (hcert : cert.check θ P fuel = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- The complex of the morphisms from the object `Y` into the complex of the certificate is
exact in positive degrees, and also in degree `0` if `Y` is violated. Exactness is stated for
the families in the image of the idempotent. -/
def RawCertificate.IsExactAt (Y : KLRWObject P) : Prop :=
  (∀ (n : ℕ) (z : (𝕋).HomFrom (KLRWCat.of θ Y)), (∀ a, (𝕋).deg a ≠ n + 1 → z a = 0) →
    (𝕋).homIdem S _ z = z → (𝕋).homD S _ z = 0 →
    ∃ w : (𝕋).HomFrom (KLRWCat.of θ Y), (∀ a, (𝕋).deg a ≠ n + 1 + 1 → w a = 0) ∧
      (𝕋).homIdem S _ w = w ∧ (𝕋).homD S _ w = z) ∧
  (IsViolated Y → ∀ z : (𝕋).HomFrom (KLRWCat.of θ Y), (∀ a, (𝕋).deg a ≠ 0 → z a = 0) →
    (𝕋).homIdem S _ z = z →
    ∃ w : (𝕋).HomFrom (KLRWCat.of θ Y), (∀ a, (𝕋).deg a ≠ 1 → w a = 0) ∧
      (𝕋).homIdem S _ w = w ∧ (𝕋).homD S _ w = z)

/-- **Soundness of the check of a witness.** A witness at the state of `Y` that passes
`checkStateWitness` shows that the complex of morphisms from `Y` is exact. -/
theorem isExactAt_of_checkStateWitness {w : RawStateWitness S V numRed} {Y : KLRWObject P}
    (hY : Y.toList = w.state) (hw : checkStateWitness θ P fuel cert w = true) :
    cert.IsExactAt hcert Y := by
  cases w with
  | homotopy hom =>
    rw [checkStateWitness, Bool.and_eq_true, List.all_eq_true] at hw
    have hdef : ∀ e ∈ hom.entries, e.defect = [] := fun e he => List.isEmpty_iff.1 (hw.1 e he)
    exact ⟨fun n z hn hz hD => exists_homD_eq_of_checkStateHomotopy hcert hY hw.2 hdef hn hz hD,
      fun _ z hn hz => exists_homD_eq_of_checkStateHomotopy hcert hY hw.2 hdef hn hz
        (homD_eq_zero_of_degree_zero hn)⟩
  | comparison c =>
    rw [checkStateWitness, Bool.and_eq_true, Bool.not_eq_true'] at hw
    change Y.toList = c.hom.state at hY
    refine ⟨fun n z hn hz hD => exists_homD_eq_of_checkKoszulComparison hcert hY hw.2 hn hz hD,
      fun hv => ?_⟩
    rw [← isViolatedRaw_toList, hY, hw.1] at hv
    exact absurd hv Bool.false_ne_true

/-- **Soundness of the check of a list of witnesses.** -/
theorem isExactAt_of_checkStateWitnesses {ws : List (RawStateWitness S V numRed)}
    {states : List (List (StrandData V numRed))}
    (h : checkStateWitnesses θ P fuel cert ws states = true) {Y : KLRWObject P}
    (hY : Y.toList ∈ states) : cert.IsExactAt hcert Y := by
  obtain ⟨w, -, hw⟩ := List.any_eq_true.1 (List.all_eq_true.1 h _ hY)
  rw [Bool.and_eq_true, decide_eq_true_eq] at hw
  exact isExactAt_of_checkStateWitness hcert hw.1.symm hw.2

/-- **Exactness at every object.** Let the witnesses come in several lists, each of which
passes `checkStateWitnesses` at its own states. If these states cover the list `allStates` of
all states with the strands of a valid state `st`, then the complexes of morphisms from all
objects into the complex of the certificate are exact. -/
theorem isExactAt_of_forall_checkStateWitnesses
    {chunks : List (List (RawStateWitness S V numRed))}
    (h : ∀ ws ∈ chunks, checkStateWitnesses θ P fuel cert ws (ws.map (·.state)) = true)
    {st : List (StrandData V numRed)} (hst : RawState.IsValid P st = true)
    (hcover : ((allStates P st).all fun s =>
      chunks.any fun ws => (ws.map (·.state)).contains s) = true)
    (Y : KLRWObject P) : cert.IsExactAt hcert Y := by
  obtain ⟨ws, hws, hmem⟩ :=
    List.any_eq_true.1 (List.all_eq_true.1 hcover _ (Y.toList_mem_allStates hst))
  exact isExactAt_of_checkStateWitnesses hcert (h ws hws) (List.contains_iff_mem.1 hmem)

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
  leftProjectiveResolutionOfViolated (fun n Y => (hex Y).1 n)
    (d_val_mem_span_violatedIdem_of_checkDegreeZero hdz hcert) (fun Z hZ => (hex Z).2 hZ)
    (fun a => hdeg_eq_zero_iff_of_checkDegreeZero hdz a) (idem_zero_of_checkDegreeZero hdz hcert)

/-- The complex of the projective resolution of a certificate is its complex of projective left
modules. -/
lemma RawCertificate.projectiveResolution_complex {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, cert.IsExactAt hcert Y) :
    (cert.projectiveResolution hcert hdz hex).complex = leftChainComplex (𝕋) :=
  rfl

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
  (KLRWObject.toList_injective ((obj_toList_of_check (hcert := hcert)
      ⟨0, length_pos_of_checkDegreeZero hdz⟩).trans hX.symm) :
    ((𝕋).obj ⟨0, length_pos_of_checkDegreeZero hdz⟩).toKLRWObject = X) ▸
      cert.projectiveResolution hcert hdz hex

/-- The complex of `RawCertificate.projectiveResolutionAt` is the complex of projective left
modules of the certificate. -/
lemma RawCertificate.projectiveResolutionAt_complex {facs : List (RawElt S V numRed)}
    (hdz : checkDegreeZero θ P fuel cert facs = true)
    (hex : ∀ Y : KLRWObject P, cert.IsExactAt hcert Y) {X : KLRWObject P}
    (hX : X.toList = (cert.summands[0]'(length_pos_of_checkDegreeZero hdz)).state) :
    (cert.projectiveResolutionAt hcert hdz hex hX).complex = leftChainComplex (𝕋) := by
  obtain rfl : ((𝕋).obj ⟨0, length_pos_of_checkDegreeZero hdz⟩).toKLRWObject = X :=
    KLRWObject.toList_injective ((obj_toList_of_check (hcert := hcert) _).trans hX.symm)
  rfl

end Exactness

end KLRW.Certificate
