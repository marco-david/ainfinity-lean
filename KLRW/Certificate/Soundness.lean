/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Basic
public import KLRW.Certificate.RawMatrixEntries
public import KLRW.Exactness.IdempotentSumComplex
public import KLRW.Straightening.Soundness

/-! # Soundness of the certificate check

A raw certificate (`KLRW.Certificate.RawCertificate`) that passes `RawCertificate.check`
describes a chain complex of formal direct summands of objects of the KLRW category. This file
proves it, by turning a successful check into an `IdempotentSumComplex (KLRWCat θ P)`.

Write `e_a` for the interpretation of the idempotent of the summand `a`.

## Main statements

* `interp_idem_mem_klrwHom`, `interp_idem_mul_self`: a checked summand gives an idempotent
  endomorphism of the object of its state.
* `interp_elt_mem_klrwHom`, `idem_mul_interp_elt_mul_idem`: a checked component `x : a → b` is a
  morphism, and `e_b * x * e_a = x`.
* `interp_twoStep_eq_zero`: a checked row `a` gives `d ≫ d = 0` from `a` to every `c`.
* `RawCertificate.dElt_eq_entry`, `RawCertificate.twoStep_eq_entry_mul`: the entries of the
  differential `d` and of `d ≫ d` as entries of raw matrices (`KLRW/Certificate/RawMatrix.lean`).
* `isHomogeneous_of_checkSummand`, `isHomogeneous_of_checkComponent`, `isHomogeneous_dElt`: the
  raw homogeneity tests passed by checked idempotents, components and entries of the
  differential. `KLRW/Certificate/Grading.lean` turns them into statements about the grading.

## Main definitions

* `RawCertificate.dElt cert a b`: the raw element of the entry of the differential from the
  summand `a` to the summand `b`, the concatenation of all components from `a` to `b`.
* `RawCertificate.toIdempotentSumComplex`: the `IdempotentSumComplex (KLRWCat θ P)` of a checked
  certificate, and `RawCertificate.toChainComplex` its chain complex in
  `Karoubi (Mat_ (KLRWCat θ P))`. The variants `RawCertificate.toIdempotentSumComplexOfCheck` and
  `RawCertificate.toChainComplexOfCheck` take the single hypothesis `cert.check θ P = true`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-! ## List bookkeeping -/

section Lists

/-- If `f * g a * e = g a` for every element `a` of a list, the same holds for the sum of the
`g a`. -/
lemma mul_sum_map_mul_eq {α R : Type*} [NonUnitalSemiring R] {e f : R} (g : α → R) {l : List α}
    (h : ∀ a ∈ l, f * g a * e = g a) : f * (l.map g).sum * e = (l.map g).sum := by
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left h)

lemma mul_idem_eq_of_mul_mul_eq {R : Type*} [Semigroup R] {e f x : R} (he : e * e = e)
    (h : f * x * e = x) : x * e = x := by
  rw [← h, mul_assoc, he]

lemma idem_mul_eq_of_mul_mul_eq {R : Type*} [Semigroup R] {e f x : R} (hf : f * f = f)
    (h : f * x * e = x) : f * x = x := by
  rw [← h, ← mul_assoc, ← mul_assoc, hf]

end Lists

/-! ## The entries of the differential -/

section Entries

/-- The raw element of the entry from the summand `a` to the summand `b` of the differential of
a certificate: the concatenation of the raw elements of all components with source `a` and
target `b`. Its interpretation is the sum of the interpretations of these components. -/
def RawCertificate.dElt (cert : RawCertificate S V numRed) (a b : ℕ) : RawElt S V numRed :=
  ((cert.outgoing a).filter fun x => x.tgt = b).flatMap (·.elt)

/-- The entry of the differential from the summand `a` to the summand `b`, read from a table of the
components by their source. With the table `cert.outgoingTable` it is `cert.dElt a b`
(`RawCertificate.dEltFrom_outgoingTable`). -/
def RawCertificate.dEltFrom (cert : RawCertificate S V numRed)
    (table : Array (List (RawComponent S V numRed))) (a b : ℕ) : RawElt S V numRed :=
  ((cert.outgoingFrom table a).filter fun x => x.tgt = b).flatMap (·.elt)

/-- The entries read from the table `cert.outgoingTable` are those of the differential. -/
@[simp] lemma RawCertificate.dEltFrom_outgoingTable (cert : RawCertificate S V numRed) :
    cert.dEltFrom cert.outgoingTable = cert.dElt := by
  funext a b
  rw [dEltFrom, outgoingFrom_outgoingTable, dElt]

lemma RawCertificate.mem_filter_outgoing {cert : RawCertificate S V numRed} {a b : ℕ}
    {x : RawComponent S V numRed} :
    x ∈ (cert.outgoing a).filter (fun y => y.tgt = b) ↔
      x ∈ cert.components ∧ x.src = a ∧ x.tgt = b := by
  simp only [RawCertificate.outgoing, List.mem_filter, decide_eq_true_eq]
  tauto

/-- An entry of the differential of a certificate is an entry of the list of its components. -/
lemma RawCertificate.dElt_eq_entry (cert : RawCertificate S V numRed) (a b : ℕ) :
    cert.dElt a b = RawMatrix.entry cert.components a b := by
  simp only [dElt, outgoing, List.filter_filter, RawMatrix.entry, Bool.and_comm, Bool.decide_and]

/-- An entry of the differential of a certificate is an entry of the list of the components that
leave its source. -/
lemma RawCertificate.entry_outgoing (cert : RawCertificate S V numRed) (a b : ℕ) :
    RawMatrix.entry (cert.outgoing a) a b = cert.dElt a b := by
  simp only [dElt_eq_entry, RawMatrix.entry, outgoing, List.filter_filter]
  refine congrArg (List.flatMap _) (List.filter_congr fun x _ => ?_)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

variable [DecidableEq V] [CommRing S]

/-- The composite `d ≫ d` from `a` to `c` is the empty sum unless `c` is reachable from `a` in
two steps. -/
lemma RawCertificate.twoStep_eq_nil {cert : RawCertificate S V numRed} {a c : ℕ}
    (hc : c ∉ cert.twoStepTargets a) : cert.twoStep a c = [] := by
  simp only [RawCertificate.twoStepTargets, List.mem_dedup, List.mem_map, not_exists,
    not_and] at hc
  simp only [RawCertificate.twoStep, List.flatMap_eq_nil_iff, List.mem_filter,
    decide_eq_true_eq, and_imp]
  intro p hp hpc
  exact absurd hpc (hc p hp)

/-- The composite `d ≫ d` from `a` to `c` as a sum over the components `x` leaving `a` and the
components `y` from the target of `x` to `c`. -/
lemma RawCertificate.twoStep_eq_flatMap (cert : RawCertificate S V numRed) (a c : ℕ) :
    cert.twoStep a c = (cert.outgoing a).flatMap fun x =>
      ((cert.outgoing x.tgt).filter fun y => y.tgt = c).flatMap fun y => x.elt.comp y.elt := by
  simp [RawCertificate.twoStep, RawCertificate.twoStepPaths, List.filter_flatMap,
    List.filter_map, List.flatMap_assoc, List.flatMap_map, Function.comp_def]

/-- The composite `d ≫ d` from `a` to `c` is an entry of the product of the raw matrix of all
components with that of the components leaving `a`. -/
lemma RawCertificate.twoStep_eq_entry_mul (cert : RawCertificate S V numRed) (a c : ℕ) :
    cert.twoStep a c = (RawMatrix.mul cert.components (cert.outgoing a)).entry a c := by
  rw [twoStep_eq_flatMap]
  simp only [RawMatrix.mul, RawMatrix.entry, List.filter_flatMap, List.flatMap_assoc,
    List.filter_map, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  simp [outgoing, of_decide_eq_true (List.mem_filter.1 hx).2, Function.comp_def]

end Entries

/-! ## Interpretation of sums of raw elements -/

section Interp

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [CommRing S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The entry of the differential from `a` to `b` is the sum of the components from `a` to
`b`. -/
lemma RawCertificate.interp_dElt (cert : RawCertificate S V numRed) (a b : ℕ) :
    RawElt.interp θ P (cert.dElt a b) =
      (((cert.outgoing a).filter fun x => x.tgt = b).map fun x => RawElt.interp θ P x.elt).sum :=
  RawElt.interp_flatMap θ _ _

/-- The composite `d ≫ d` from `a` to `c` as a sum over the components `x` leaving `a` of the
entry of the differential from the target of `x` to `c`, after `x`. -/
lemma RawCertificate.interp_twoStep (cert : RawCertificate S V numRed) (a c : ℕ) :
    RawElt.interp θ P (cert.twoStep a c) = ((cert.outgoing a).map fun x =>
      RawElt.interp θ P (cert.dElt x.tgt c) * RawElt.interp θ P x.elt).sum := by
  rw [cert.twoStep_eq_entry_mul, RawMatrix.interp_entry_mul θ P _ (x := cert.outgoing a)
    fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2]
  simp only [RawCertificate.dElt_eq_entry]

/-- The sum over `b < n` of the products of the entries from `a` to `b` and from `b` to `c` is
the composite `cert.twoStep a c`, if every component leaving `a` has its target below `n`. -/
lemma RawCertificate.sum_interp_dElt_mul_interp_dElt (cert : RawCertificate S V numRed)
    {n a : ℕ} (c : ℕ) (ht : ∀ x ∈ cert.outgoing a, x.tgt < n) :
    ∑ b : Fin n, RawElt.interp θ P (cert.dElt b c) * RawElt.interp θ P (cert.dElt a b) =
      RawElt.interp θ P (cert.twoStep a c) := by
  simp only [cert.twoStep_eq_entry_mul, RawMatrix.interp_entry_mul_eq_sum θ P ht,
    RawCertificate.entry_outgoing, RawCertificate.dElt_eq_entry]

end Interp

/-! ## Soundness of the individual checks -/

section Check

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

section Summand

variable {s : RawSummand S V numRed} (h : checkSummand θ P s = true)
include h

/-- The state of a checked summand is valid, i.e. the strands of an object. -/
lemma isValid_of_checkSummand : RawState.isValid P s.state = true := by
  simp only [checkSummand, Bool.and_eq_true] at h
  exact h.1.1.1

lemma isFromTo_of_checkSummand : RawElt.isFromTo s.state s.state s.idem = true := by
  simp only [checkSummand, Bool.and_eq_true] at h
  exact h.1.1.2

/-- The idempotent of a checked summand passes the raw test of homogeneity of degree `0`. -/
lemma isHomogeneous_of_checkSummand : RawElt.isHomogeneous P 0 s.idem = true := by
  simp only [checkSummand, Bool.and_eq_true] at h
  exact h.1.2

/-- The idempotent of a checked summand is an endomorphism of the object of its state. -/
theorem interp_idem_mem_klrwHom {M : KLRWObject P} (hM : M.toList = s.state) :
    RawElt.interp θ P s.idem ∈ klrwHom θ M M :=
  RawElt.interp_mem_klrwHom θ (by rw [hM]; exact isFromTo_of_checkSummand h)

/-- The idempotent of a checked summand is idempotent in the KLRW algebra. -/
theorem interp_idem_mul_self :
    RawElt.interp θ P s.idem * RawElt.interp θ P s.idem = RawElt.interp θ P s.idem := by
  simp only [checkSummand, Bool.and_eq_true] at h
  have h0 := interp_eq_zero_of_isZero_normalize θ h.2
  rwa [RawElt.interp_sub, RawElt.interp_comp, sub_eq_zero] at h0

end Summand

section Component

variable {cert : RawCertificate S V numRed} {x : RawComponent S V numRed}
  (h : checkComponent θ P cert x = true)
include h

omit [Fintype V] in
lemma checkComponent_spec {a b : RawSummand S V numRed} (ha : cert.summands[x.src]? = some a)
    (hb : cert.summands[x.tgt]? = some b) :
    a.hdeg = b.hdeg + 1 ∧ RawElt.isFromTo a.state b.state x.elt = true ∧
      RawElt.isZero (normalize θ P
        (RawElt.sub (RawElt.comp (RawElt.comp a.idem x.elt) b.idem) x.elt)) = true := by
  simp only [checkComponent, checkComponentBetween, ha, hb, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2⟩

omit [Fintype V] in
/-- The source of a checked component is a summand. -/
theorem src_lt_of_checkComponent : x.src < cert.summands.length := by
  by_contra hlt
  rw [checkComponent, List.getElem?_eq_none (by omega)] at h
  simp [checkComponentBetween] at h

omit [Fintype V] in
/-- The target of a checked component is a summand. -/
theorem tgt_lt_of_checkComponent : x.tgt < cert.summands.length := by
  by_contra hlt
  rw [checkComponent, List.getElem?_eq_none (l := cert.summands) (i := x.tgt) (by omega)] at h
  cases cert.summands[x.src]? <;> simp [checkComponentBetween] at h

omit [Fintype V] in
/-- A checked component lowers the homological degree by one. -/
theorem hdeg_eq_of_checkComponent {a b : RawSummand S V numRed}
    (ha : cert.summands[x.src]? = some a) (hb : cert.summands[x.tgt]? = some b) :
    a.hdeg = b.hdeg + 1 :=
  (checkComponent_spec h ha hb).1

omit [Fintype V] in
/-- A checked component `x : a → b` passes the raw test of homogeneity of degree
`1 + offset_a - offset_b`. -/
lemma isHomogeneous_of_checkComponent {a b : RawSummand S V numRed}
    (ha : cert.summands[x.src]? = some a) (hb : cert.summands[x.tgt]? = some b) :
    RawElt.isHomogeneous P (1 + a.offset - b.offset) x.elt = true := by
  simp only [checkComponent, checkComponentBetween, ha, hb, Bool.and_eq_true] at h
  exact h.1.2

/-- A checked component is a morphism from the object of its source to the object of its
target. -/
theorem interp_elt_mem_klrwHom {a b : RawSummand S V numRed}
    (ha : cert.summands[x.src]? = some a) (hb : cert.summands[x.tgt]? = some b)
    {M N : KLRWObject P} (hM : M.toList = a.state) (hN : N.toList = b.state) :
    RawElt.interp θ P x.elt ∈ klrwHom θ M N :=
  RawElt.interp_mem_klrwHom θ (by rw [hM, hN]; exact (checkComponent_spec h ha hb).2.1)

/-- A checked component `x : a → b` satisfies `e_b * x * e_a = x`, where `e_a`, `e_b` are the
idempotents of its source and target. -/
theorem idem_mul_interp_elt_mul_idem {a b : RawSummand S V numRed}
    (ha : cert.summands[x.src]? = some a) (hb : cert.summands[x.tgt]? = some b) :
    RawElt.interp θ P b.idem * RawElt.interp θ P x.elt * RawElt.interp θ P a.idem =
      RawElt.interp θ P x.elt := by
  have h0 := interp_eq_zero_of_isZero_normalize θ (checkComponent_spec h ha hb).2.2
  rwa [RawElt.interp_sub, RawElt.interp_comp, RawElt.interp_comp, sub_eq_zero,
    ← mul_assoc] at h0

end Component

section Row

variable {cert : RawCertificate S V numRed}

/-- A checked row `a` gives `d ≫ d = 0` from `a` to every `c`. -/
theorem interp_twoStep_eq_zero {a : ℕ} (h : checkRow θ P cert a = true) (c : ℕ) :
    RawElt.interp θ P (cert.twoStep a c) = 0 := by
  rw [checkRow_eq] at h
  by_cases hc : c ∈ cert.twoStepTargets a
  · exact interp_eq_zero_of_isZero_normalizeStepwise θ (List.all_eq_true.1 h c hc)
  · rw [RawCertificate.twoStep_eq_nil hc, RawElt.interp_nil]

omit [Fintype V] in
lemma checkRow_of_checkRows {lo n a : ℕ} (h : checkRows θ P cert lo n = true)
    (ha₁ : lo ≤ a) (ha₂ : a < lo + n) : checkRow θ P cert a = true :=
  List.all_eq_true.1 h a (List.mem_range'_1.2 ⟨ha₁, ha₂⟩)

end Row

section EntryChecks

variable {cert : RawCertificate S V numRed}

omit [Fintype V] in
lemma checkComponent_of_mem (hc : checkComponents θ P cert = true)
    {x : RawComponent S V numRed} (hx : x ∈ cert.components) :
    checkComponent θ P cert x = true :=
  List.all_eq_true.1 hc x hx

omit [Fintype V] in
lemma tgt_lt_of_mem_outgoing (hc : checkComponents θ P cert = true) {a : ℕ}
    {x : RawComponent S V numRed} (hx : x ∈ cert.outgoing a) : x.tgt < cert.summands.length :=
  tgt_lt_of_checkComponent (checkComponent_of_mem hc (List.mem_filter.1 hx).1)

omit [Fintype V] in
/-- If the summands `a` and `b` are not in consecutive degrees, there is no component from `a`
to `b`. -/
lemma dElt_eq_nil (hc : checkComponents θ P cert = true) {a b : ℕ}
    {sa sb : RawSummand S V numRed} (ha : cert.summands[a]? = some sa)
    (hb : cert.summands[b]? = some sb) (hdeg : sa.hdeg ≠ sb.hdeg + 1) : cert.dElt a b = [] := by
  rw [RawCertificate.dElt, List.filter_eq_nil_iff.2 fun x hx hxb => hdeg ?_, List.flatMap_nil]
  obtain ⟨hmem, rfl, rfl⟩ :=
    RawCertificate.mem_filter_outgoing.1 (List.mem_filter.2 ⟨hx, hxb⟩)
  exact hdeg_eq_of_checkComponent (checkComponent_of_mem hc hmem) ha hb

omit [Fintype V] in
lemma isFromTo_dElt (hc : checkComponents θ P cert = true) {a b : ℕ}
    {sa sb : RawSummand S V numRed} (ha : cert.summands[a]? = some sa)
    (hb : cert.summands[b]? = some sb) :
    RawElt.isFromTo sa.state sb.state (cert.dElt a b) = true := by
  simp only [RawCertificate.dElt, RawElt.isFromTo, List.all_flatMap, List.all_eq_true]
  intro x hx
  obtain ⟨hmem, rfl, rfl⟩ := RawCertificate.mem_filter_outgoing.1 hx
  exact List.all_eq_true.1 (checkComponent_spec (checkComponent_of_mem hc hmem) ha hb).2.1

omit [Fintype V] in
/-- The entry of the differential from `a` to `b` passes the raw test of homogeneity of degree
`1 + offset_a - offset_b` (trivially if there is no component from `a` to `b`). -/
lemma isHomogeneous_dElt (hc : checkComponents θ P cert = true) {a b : ℕ}
    {sa sb : RawSummand S V numRed} (ha : cert.summands[a]? = some sa)
    (hb : cert.summands[b]? = some sb) :
    RawElt.isHomogeneous P (1 + sa.offset - sb.offset) (cert.dElt a b) = true := by
  simp only [RawCertificate.dElt, RawElt.isHomogeneous, List.all_flatMap, List.all_eq_true]
  intro x hx
  obtain ⟨hmem, rfl, rfl⟩ := RawCertificate.mem_filter_outgoing.1 hx
  exact List.all_eq_true.1 (isHomogeneous_of_checkComponent (checkComponent_of_mem hc hmem) ha hb)

/-- The entry of the differential from `a` to `b` satisfies `e_b * d * e_a = d`. -/
lemma idem_mul_interp_dElt_mul_idem (hc : checkComponents θ P cert = true) {a b : ℕ}
    {sa sb : RawSummand S V numRed} (ha : cert.summands[a]? = some sa)
    (hb : cert.summands[b]? = some sb) :
    RawElt.interp θ P sb.idem * RawElt.interp θ P (cert.dElt a b) * RawElt.interp θ P sa.idem =
      RawElt.interp θ P (cert.dElt a b) := by
  rw [cert.interp_dElt]
  refine mul_sum_map_mul_eq _ fun x hx => ?_
  obtain ⟨hmem, rfl, rfl⟩ := RawCertificate.mem_filter_outgoing.1 hx
  exact idem_mul_interp_elt_mul_idem (checkComponent_of_mem hc hmem) ha hb

end EntryChecks

/-! ## The complex of a checked certificate -/

section Complex

variable {cert : RawCertificate S V numRed}

/-- The full check consists of the checks of the summands, the components and the rows. -/
lemma RawCertificate.check_eq_true_iff : cert.check θ P = true ↔
    checkSummands θ P cert = true ∧ checkComponents θ P cert = true ∧
      checkRows θ P cert 0 cert.summands.length = true := by
  simp only [RawCertificate.check, Bool.and_eq_true, and_assoc]

/-- A checked certificate has no components with source `c` out of range. -/
lemma outgoing_eq_nil_of_check (hcert : cert.check θ P = true) {c : ℕ}
    (hc : cert.summands.length ≤ c) : cert.outgoing c = [] :=
  List.filter_eq_nil_iff.2 fun x hx hxc => by
    have := src_lt_of_checkComponent
      (checkComponent_of_mem (RawCertificate.check_eq_true_iff.1 hcert).2.1 hx)
    simp only [decide_eq_true_eq] at hxc
    omega

lemma checkSummand_getElem (hs : checkSummands θ P cert = true)
    (a : Fin cert.summands.length) : checkSummand θ P cert.summands[a.1] = true :=
  List.all_eq_true.1 hs _ (List.getElem_mem _)

lemma isValid_getElem (hs : checkSummands θ P cert = true) (a : Fin cert.summands.length) :
    RawState.isValid P cert.summands[a.1].state = true :=
  isValid_of_checkSummand (checkSummand_getElem hs a)

variable (θ P cert)

/-- The `IdempotentSumComplex` of a checked certificate: its summands are the indices
`a < cert.summands.length`, the summand `a` is the object of its state in the KLRW category with
the idempotent `e_a`, in homological degree `hdeg`, and the entry of the differential from `a`
to `b` is the sum of the components from `a` to `b`. -/
noncomputable def RawCertificate.toIdempotentSumComplex (hs : checkSummands θ P cert = true)
    (hc : checkComponents θ P cert = true)
    (hr : checkRows θ P cert 0 cert.summands.length = true) :
    IdempotentSumComplex (KLRWCat θ P) where
  ι := Fin cert.summands.length
  deg a := cert.summands[a.1].hdeg
  obj a := KLRWCat.of θ (KLRWObject.ofList cert.summands[a.1].state (isValid_getElem hs a))
  idem a := ⟨RawElt.interp θ P cert.summands[a.1].idem, interp_idem_mem_klrwHom
    (checkSummand_getElem hs a) (KLRWObject.toList_ofList _ (isValid_getElem hs a))⟩
  idem_idem a := KLRWCat.hom_ext (interp_idem_mul_self (checkSummand_getElem hs a))
  d a b := ⟨RawElt.interp θ P (cert.dElt a b), RawElt.interp_mem_klrwHom θ (by
    rw [KLRWObject.toList_ofList, KLRWObject.toList_ofList]
    exact isFromTo_dElt hc (List.getElem?_eq_getElem a.2) (List.getElem?_eq_getElem b.2))⟩
  d_eq_zero a b h := KLRWCat.hom_ext (by
    change RawElt.interp θ P (cert.dElt a b) = 0
    rw [dElt_eq_nil hc (List.getElem?_eq_getElem a.2) (List.getElem?_eq_getElem b.2) h,
      RawElt.interp_nil])
  idem_comp_d a b := KLRWCat.hom_ext (mul_idem_eq_of_mul_mul_eq
    (interp_idem_mul_self (checkSummand_getElem hs a))
    (idem_mul_interp_dElt_mul_idem hc (List.getElem?_eq_getElem a.2)
      (List.getElem?_eq_getElem b.2)))
  d_comp_idem a b := KLRWCat.hom_ext (idem_mul_eq_of_mul_mul_eq
    (interp_idem_mul_self (checkSummand_getElem hs b))
    (idem_mul_interp_dElt_mul_idem hc (List.getElem?_eq_getElem a.2)
      (List.getElem?_eq_getElem b.2)))
  sum_d_comp_d a c := KLRWCat.hom_ext ((Submodule.coe_sum _ _ _).trans
    ((cert.sum_interp_dElt_mul_interp_dElt θ P c fun _ hx => tgt_lt_of_mem_outgoing hc hx).trans
      (interp_twoStep_eq_zero (checkRow_of_checkRows hr (Nat.zero_le _) (by simp)) c)))

/-- The chain complex in `Karoubi (Mat_ (KLRWCat θ P))` of a checked certificate. -/
noncomputable abbrev RawCertificate.toChainComplex (hs : checkSummands θ P cert = true)
    (hc : checkComponents θ P cert = true)
    (hr : checkRows θ P cert 0 cert.summands.length = true) :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat θ P))) ℕ :=
  (cert.toIdempotentSumComplex θ P hs hc hr).toChainComplex

/-- The `IdempotentSumComplex` of a certificate that passes the full check
`RawCertificate.check`. -/
noncomputable abbrev RawCertificate.toIdempotentSumComplexOfCheck
    (h : cert.check θ P = true) : IdempotentSumComplex (KLRWCat θ P) :=
  cert.toIdempotentSumComplex θ P (RawCertificate.check_eq_true_iff.1 h).1
    (RawCertificate.check_eq_true_iff.1 h).2.1 (RawCertificate.check_eq_true_iff.1 h).2.2

/-- The chain complex in `Karoubi (Mat_ (KLRWCat θ P))` of a certificate that passes the full
check `RawCertificate.check`. -/
noncomputable abbrev RawCertificate.toChainComplexOfCheck (h : cert.check θ P = true) :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat θ P))) ℕ :=
  (cert.toIdempotentSumComplexOfCheck θ P h).toChainComplex

variable (hs : checkSummands θ P cert = true) (hc : checkComponents θ P cert = true)
  (hr : checkRows θ P cert 0 cert.summands.length = true)

/-! ### The data of the complex of a checked certificate -/

lemma RawCertificate.toIdempotentSumComplex_ι :
    (cert.toIdempotentSumComplex θ P hs hc hr).ι = Fin cert.summands.length :=
  rfl

@[simp]
lemma RawCertificate.toIdempotentSumComplex_deg (a : Fin cert.summands.length) :
    (cert.toIdempotentSumComplex θ P hs hc hr).deg a = cert.summands[a.1].hdeg :=
  rfl

@[simp]
lemma RawCertificate.toIdempotentSumComplex_obj_toList (a : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplex θ P hs hc hr).obj a).toKLRWObject.toList =
      cert.summands[a.1].state :=
  KLRWObject.toList_ofList _ (isValid_getElem hs a)

lemma RawCertificate.toIdempotentSumComplexOfCheck_obj_toList (h : cert.check θ P = true)
    (a : (cert.toIdempotentSumComplexOfCheck θ P h).ι) :
    ((cert.toIdempotentSumComplexOfCheck θ P h).obj a).toKLRWObject.toList =
      cert.summands[Fin.val (n := cert.summands.length) a].state :=
  cert.toIdempotentSumComplex_obj_toList θ P _ _ _ a

@[simp]
lemma RawCertificate.toIdempotentSumComplex_idem_val (a : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplex θ P hs hc hr).idem a).val =
      RawElt.interp θ P cert.summands[a.1].idem :=
  rfl

lemma RawCertificate.toIdempotentSumComplex_d_val_eq_interp_dElt
    (a b : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplex θ P hs hc hr).d a b).val =
      RawElt.interp θ P (cert.dElt a b) :=
  rfl

/-- The entry of the differential of the complex of a checked certificate from `a` to `b` is
the sum of the components from `a` to `b`. -/
@[simp]
lemma RawCertificate.toIdempotentSumComplex_d_val (a b : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplex θ P hs hc hr).d a b).val =
      ((cert.components.filter fun x => x.src = a.1 ∧ x.tgt = b.1).map fun x =>
        RawElt.interp θ P x.elt).sum := by
  rw [toIdempotentSumComplex_d_val_eq_interp_dElt, interp_dElt, RawCertificate.outgoing,
    List.filter_filter]
  simp only [Bool.and_comm, Bool.decide_and]

end Complex

end Check

/-! ## The states of the summands and the composites of two components -/

section TwoStep

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable [DecidableEq S] {cert : RawCertificate S V numRed}

omit [Fintype V] in
/-- The composites of two components go from the state of `a` to the state of `c`. -/
lemma isFromTo_twoStep (hc : checkComponents θ P cert = true) {a c : ℕ}
    {sa sc : RawSummand S V numRed} (ha : cert.summands[a]? = some sa)
    (hsc : cert.summands[c]? = some sc) :
    RawElt.isFromTo sa.state sc.state (cert.twoStep a c) = true := by
  rw [RawCertificate.twoStep_eq_flatMap]
  simp only [RawElt.isFromTo, List.all_flatMap, List.all_eq_true]
  intro x hx y hy
  obtain ⟨hxc, hxa⟩ := List.mem_filter.1 hx
  obtain ⟨hyc, hyx, rfl⟩ := RawCertificate.mem_filter_outgoing.1 hy
  obtain rfl := of_decide_eq_true hxa
  have cx := checkComponent_of_mem hc hxc
  have hb := List.getElem?_eq_getElem (tgt_lt_of_checkComponent cx)
  have cy := checkComponent_spec (checkComponent_of_mem hc hyc) (by rw [hyx]; exact hb) hsc
  exact List.all_eq_true.1 (RawElt.isFromTo_comp (checkComponent_spec cx ha hb).2.1 cy.2.1)

omit [Fintype V] in
/-- A target that is reached in two steps from `a` is a summand, and so is `a`. -/
lemma exists_getElem?_of_mem_twoStepTargets (hc : checkComponents θ P cert = true) {a c : ℕ}
    (h : c ∈ cert.twoStepTargets a) :
    ∃ sa sc, cert.summands[a]? = some sa ∧ cert.summands[c]? = some sc := by
  simp only [RawCertificate.twoStepTargets, List.mem_dedup, List.mem_map,
    RawCertificate.twoStepPaths, List.mem_flatMap] at h
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩ := h
  obtain ⟨hxc, hxa⟩ := List.mem_filter.1 hx
  obtain rfl := of_decide_eq_true hxa
  exact ⟨_, _, List.getElem?_eq_getElem (src_lt_of_checkComponent (checkComponent_of_mem hc hxc)),
    List.getElem?_eq_getElem (tgt_lt_of_mem_outgoing hc hy)⟩

/-- The state of a checked summand is an object. -/
lemma exists_toList_eq_of_checkSummands (hs : checkSummands θ P cert = true) {a : ℕ}
    {sa : RawSummand S V numRed} (ha : cert.summands[a]? = some sa) :
    ∃ X : KLRWObject P, X.toList = sa.state := by
  have h := List.all_eq_true.1 hs sa (List.mem_of_getElem? ha)
  exact (KLRWObject.isValid_iff_exists_toList_eq _).1 (isValid_of_checkSummand h)

end TwoStep

end KLRW.Certificate
