/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.HomotopySoundness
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
* `KLRW.Certificate.checkDegreeZero`: the first summand is the only one of degree `0` and has
  the identity as idempotent, and the summands of degree `1` sit at violated states.

## Main statements

* `KLRW.Certificate.exists_homD_eq_of_checkStateHomotopy`: at a state with a checked contracting
  homotopy, the complex of morphisms into `T` is exact in every degree.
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

/-! ## The summands of degree `0` and `1` -/

section DegreeZero

variable (θ P fuel) in
/-- The check on the summands of degree `0` and `1` of a certificate: the first summand has
degree `0` and the identity as idempotent, no other summand has degree `0`, and the summands of
degree `1` sit at violated states. -/
def checkDegreeZero (cert : RawCertificate S V numRed) : Bool :=
  (cert.summands.head?.any fun s => decide (s.hdeg = 0) &&
      (normalize θ P fuel (s.idem.sub [(1, ⟨s.state, []⟩)])).IsZero) &&
    (cert.summands.tail.all fun t => decide (t.hdeg ≠ 0)) &&
    cert.summands.all fun t => decide (t.hdeg ≠ 1) || isViolatedRaw t.state

omit [Fintype V] in
lemma checkDegreeZero_eq_true_iff : checkDegreeZero θ P fuel cert = true ↔
    (∃ s, cert.summands.head? = some s ∧ s.hdeg = 0 ∧
      (normalize θ P fuel (s.idem.sub [(1, ⟨s.state, []⟩)])).IsZero = true) ∧
    (∀ t ∈ cert.summands.tail, t.hdeg ≠ 0) ∧
    ∀ t ∈ cert.summands, t.hdeg ≠ 1 ∨ isViolatedRaw t.state = true := by
  simp only [checkDegreeZero, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, and_assoc]

variable (hdz : checkDegreeZero θ P fuel cert = true)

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
/-- In a certificate that passes `checkDegreeZero`, the summands of degree `1` sit at violated
objects. -/
lemma isViolated_of_checkDegreeZero (a : (𝕋).ι) (ha : (𝕋).deg a = 1) :
    IsViolated ((𝕋).obj a).toKLRWObject := by
  obtain ⟨-, -, hv⟩ := checkDegreeZero_eq_true_iff.1 hdz
  rw [← isViolatedRaw_toList, obj_toList_of_check]
  exact (hv _ (List.getElem_mem a.2)).resolve_left fun h => h ha

end DegreeZero

end KLRW.Certificate
