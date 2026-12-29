/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RawMatrixSoundness
public import KLRW.Certificate.Retract
public import KLRW.Exactness.LeftChainMap

/-! # A certificate that is a retract of a resolution is a projective resolution

Let `certM` and `certT` be raw certificates that pass `RawCertificate.check`, with the complexes `M`
and `T`, and let `f` and `g` be raw matrices between their summands. This file proves that the tests
of `KLRW/Certificate/Retract.lean` are sound: a raw matrix that passes `checkChainMap` gives a chain
map of the complexes of projective left modules (`KLRW.IsLeftChainMap`), and the tests of the
composites give the equations of a retract. So if the complex of `certT` is a projective resolution
of a module and `checkRetraction` succeeds, the complex of `certM` is a projective resolution of the
same module (`KLRW.leftRetractResolution`). Exactness needs no computation.

The map of left modules of a raw entry is the right multiplication by its reflection, as for the
components of the differential (`leftComponent_eq_leftInterp`).

## Main definitions

* `retractCertificateResolution`: the projective resolution that a certificate describes, if its
  complex is a retract of a projective resolution.

## Main statements

* `isLeftChainMap_of_checkChainMapRows`: the soundness of `checkMapEntries` and `checkChainMapRows`,
  and `isLeftChainMap_of_checkChainMap` that of `checkChainMap`.
* `sum_leftInterp_mul_leftInterp_of_checkCompEqIdemRows`: the soundness of `checkCompEqIdemRows`.
* `sum_leftInterp_mul_leftInterp_of_checkCompEqIdemDegreeZero`: the soundness of
  `checkCompEqIdemDegreeZero`.

Each of them uses only the tests that it names, so the tests of a large case can be evaluated
separately.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S]

/-! ## The comparison of rows -/

section Entries

variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} [DecidableRel Γ.Adj] [DecidableEq S]

/-- **Soundness of the comparison of two rows.** -/
lemma interp_entry_eq_of_checkRowEq {st : List (StrandData V numRed)} {a : ℕ}
    {x y : RawMatrix S V numRed} (h : checkRowEq θ P st a x y = true) (c : ℕ) :
    RawElt.interp θ P (x.entry a c) = RawElt.interp θ P (y.entry a c) := by
  rw [checkRowEq, allZeroStepwise_eq_all, List.all_map, List.all_eq_true] at h
  by_cases hc : c ∈ ((x ++ y).map (·.tgt)).dedup
  · rw [← sub_eq_zero, ← RawElt.interp_sub]
    exact interp_eq_zero_of_isZero_normalizeStepwise θ (h c hc)
  · have hz : (x ++ y).filter (fun u => u.src = a ∧ u.tgt = c) = [] :=
      List.filter_eq_nil_iff.2 fun u hu h =>
        hc (List.mem_dedup.2 (List.mem_map.2 ⟨u, hu, (of_decide_eq_true h).2⟩))
    rw [List.filter_append, List.append_eq_nil_iff] at hz
    rw [RawMatrix.entry, RawMatrix.entry, hz.1, hz.2]

/-- **Two composites with the same row.** If the row `a` of "first `x`, then `y`" passes the
comparison with that of "first `z`, then `w`", the products of the matrices have the same row. -/
lemma RawMatrix.sum_leftInterp_eq_of_checkRowEq {st : List (StrandData V numRed)}
    {x y z w : RawMatrix S V numRed} {l m m' n : ℕ} (hx : ∀ u ∈ x, u.tgt < m)
    (hz : ∀ u ∈ z, u.tgt < m') {a : Fin l}
    (h : checkRowEq θ P st a (x.rowComp y a) (z.rowComp w a) = true) (c : Fin n) :
    ∑ b, x.leftInterp θ P l m a b * y.leftInterp θ P m n b c =
      ∑ b, z.leftInterp θ P l m' a b * w.leftInterp θ P m' n b c := by
  rw [sum_leftInterp_mul_leftInterp θ P hx, sum_leftInterp_mul_leftInterp θ P hz,
    interp_entry_eq_of_checkRowEq h]

end Entries

/-! ## Chain maps -/

variable [DecidableRel Γ.Adj] [DecidableEq S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

section ChainMap

variable {certS certT : RawCertificate S V numRed} {f : RawMatrix S V numRed}

omit [Fintype V] in
/-- What soundness uses of `checkMapEntry`: the summands exist, they have the same degree, and the
entry absorbs the idempotent of its target. -/
lemma checkMapEntry_spec {x : RawComponent S V numRed}
    (h : checkMapEntry θ P certS certT x = true) :
    ∃ (a : Fin certS.summands.length) (b : Fin certT.summands.length), x.src = a ∧ x.tgt = b ∧
      certS.summands[a.1].hdeg = certT.summands[b.1].hdeg ∧
      (normalize θ P ((x.elt.comp certT.summands[b.1].idem).sub x.elt)).isZero = true := by
  unfold checkMapEntry at h
  split at h
  · rename_i s t hs ht
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, rfl, h.1.1, h.2⟩
  · simp at h

variable (hf : checkMapEntries θ P certS certT f = true)
include hf

omit [Fintype V] in
/-- The targets of the components of a checked map are summands. -/
lemma tgt_lt_of_checkMapEntries {u : RawComponent S V numRed} (hu : u ∈ f) :
    u.tgt < certT.summands.length := by
  obtain ⟨-, b, -, hb, -⟩ := checkMapEntry_spec (List.all_eq_true.1 hf u hu)
  exact hb ▸ b.isLt

/-- The entries of a checked map absorb the idempotents of their targets. -/
lemma interp_idem_mul_interp_entry (a : ℕ) (b : Fin certT.summands.length) :
    RawElt.interp θ P certT.summands[b.1].idem * RawElt.interp θ P (f.entry a b) =
      RawElt.interp θ P (f.entry a b) := by
  rw [RawMatrix.entry, RawElt.interp_flatMap, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  obtain ⟨hu, h⟩ := List.mem_filter.1 hu
  obtain ⟨-, b', -, hb, -, h0⟩ := checkMapEntry_spec (List.all_eq_true.1 hf u hu)
  obtain rfl := Fin.ext (hb.symm.trans (of_decide_eq_true h).2)
  simpa [RawElt.interp_comp, sub_eq_zero] using interp_eq_zero_of_isZero_normalize θ h0

omit [Fintype V] in
/-- A checked map has no components between summands of different degrees. -/
lemma entry_eq_nil_of_checkMapEntries {a : Fin certS.summands.length}
    {b : Fin certT.summands.length}
    (hab : certS.summands[a.1].hdeg ≠ certT.summands[b.1].hdeg) : f.entry a b = [] := by
  rw [RawMatrix.entry, List.filter_eq_nil_iff.2 fun u hu h => hab ?_, List.flatMap_nil]
  obtain ⟨a', b', ha, hb, hdeg, -⟩ := checkMapEntry_spec (List.all_eq_true.1 hf u hu)
  obtain rfl := Fin.ext (ha.symm.trans (of_decide_eq_true h).1)
  obtain rfl := Fin.ext (hb.symm.trans (of_decide_eq_true h).2)
  exact hdeg

/-- **Soundness of the tests of a chain map.** If the components of the raw matrix `f` pass
`checkMapEntries` and all rows pass `checkChainMapRows`, the matrix of `f` defines a chain map of
the complexes of projective left modules. -/
theorem isLeftChainMap_of_checkChainMapRows (hS : certS.check θ P = true)
    (hT : certT.check θ P = true)
    (h : checkChainMapRows θ P certS certT f 0 certS.summands.length = true) :
    IsLeftChainMap (certS.toIdempotentSumComplexOfCheck θ P hS)
      (certT.toIdempotentSumComplexOfCheck θ P hT) (f.leftInterp θ P _ _) where
  mul_leftIdem a b := (unop_flip_mul _ _).symm.trans
    (congrArg (fun z => (KLRWAlg.flip θ z).unop) (interp_idem_mul_interp_entry hf _ b))
  eq_zero a b hab := by
    change (KLRWAlg.flip θ (RawElt.interp θ P (f.entry _ _))).unop = 0
    rw [entry_eq_nil_of_checkMapEntries hf hab, RawElt.interp_nil, map_zero, MulOpposite.unop_zero]
  comm (a : Fin certS.summands.length) (c : Fin certT.summands.length) := by
    have hr := List.all_eq_true.1 h a (List.mem_range'_1.2 ⟨Nat.zero_le _, by simp⟩)
    rw [checkChainMapRow, List.getElem?_eq_getElem a.2, Option.any_some] at hr
    have h₁ := RawMatrix.sum_leftInterp_eq_of_checkRowEq
      (fun _ hu => tgt_lt_of_checkMapEntries hf hu)
      (fun _ hu => tgt_lt_of_mem_components hS hu) hr c
    refine (Finset.sum_congr rfl fun b _ => ?_).trans
      (h₁.trans (Finset.sum_congr rfl fun b _ => ?_))
    · exact congrArg (_ * ·) (leftComponent_eq_leftInterp hT b c)
    · exact congrArg (· * _) (leftComponent_eq_leftInterp hS a b).symm

omit hf in
/-- **Soundness of `checkChainMap`.** -/
theorem isLeftChainMap_of_checkChainMap (hS : certS.check θ P = true)
    (hT : certT.check θ P = true) (h : checkChainMap θ P certS certT f = true) :
    IsLeftChainMap (certS.toIdempotentSumComplexOfCheck θ P hS)
      (certT.toIdempotentSumComplexOfCheck θ P hT) (f.leftInterp θ P _ _) :=
  isLeftChainMap_of_checkChainMapRows (checkChainMap_iff.1 h).1 hS hT (checkChainMap_iff.1 h).2

end ChainMap

/-! ## The composites -/

section Composite

variable {cert : RawCertificate S V numRed} (hcert : cert.check θ P = true)
variable {x y : RawMatrix S V numRed} {m : ℕ} (hx : ∀ u ∈ x, u.tgt < m)
include hx

/-- **Soundness of `checkCompEqIdemRow`.** If the row `a` of the composite "first `x`, then `y`"
passes the test, it is the row of the matrix of idempotents. -/
lemma sum_leftInterp_mul_leftInterp_of_checkCompEqIdemRow (a c : Fin cert.summands.length)
    (h : checkCompEqIdemRow θ P cert x y a = true) :
    ∑ b, x.leftInterp θ P _ m a b * y.leftInterp θ P m _ b c =
      if a = c then leftIdem (cert.toIdempotentSumComplexOfCheck θ P hcert) a else 0 := by
  rw [checkCompEqIdemRow, List.getElem?_eq_getElem a.2, Option.any_some] at h
  rw [RawMatrix.sum_leftInterp_mul_leftInterp θ P hx, interp_entry_eq_of_checkRowEq h]
  split_ifs with hac
  · subst hac
    simp [RawMatrix.entry, leftIdem]
  · simp [RawMatrix.entry, Fin.val_inj, hac]

/-- **Soundness of `checkCompEqIdemRows`.** If all rows pass the test, the product of the matrices
of `x` and `y` is the matrix of idempotents of the complex of the certificate. -/
theorem sum_leftInterp_mul_leftInterp_of_checkCompEqIdemRows
    (h : checkCompEqIdemRows θ P cert x y 0 cert.summands.length = true)
    (a c : Fin cert.summands.length) :
    ∑ b, x.leftInterp θ P _ m a b * y.leftInterp θ P m _ b c =
      if a = c then leftIdem (cert.toIdempotentSumComplexOfCheck θ P hcert) a else 0 :=
  sum_leftInterp_mul_leftInterp_of_checkCompEqIdemRow hcert hx a c
    (List.all_eq_true.1 h a (List.mem_range'_1.2 ⟨Nat.zero_le _, by simp⟩))

/-- **Soundness of `checkCompEqIdemDegreeZero`.** If the test succeeds, the product of the matrices
of `x` and `y` is the matrix of idempotents in the rows of the summands of degree `0`. -/
theorem sum_leftInterp_mul_leftInterp_of_checkCompEqIdemDegreeZero
    (h : checkCompEqIdemDegreeZero θ P cert x y = true) (a c : Fin cert.summands.length)
    (ha : cert.summands[a.1].hdeg = 0) :
    ∑ b, x.leftInterp θ P _ m a b * y.leftInterp θ P m _ b c =
      if a = c then leftIdem (cert.toIdempotentSumComplexOfCheck θ P hcert) a else 0 := by
  have ha' := List.all_eq_true.1 h a (List.mem_range.2 a.2)
  refine sum_leftInterp_mul_leftInterp_of_checkCompEqIdemRow hcert hx a c ?_
  simpa [List.getElem?_eq_getElem a.2, ha] using ha'

end Composite

/-! ## The projective resolution -/

section Resolution

variable {certM certT : RawCertificate S V numRed} {f g : RawMatrix S V numRed}
variable {Z : ModuleCat (KLRWAlg θ P)} (R : ProjectiveResolution Z)
variable (hT : certT.check θ P = true)
  (hR : R.complex = leftChainComplex (certT.toIdempotentSumComplexOfCheck θ P hT))
  (hM : certM.check θ P = true)

/-- **The projective resolution of a retract, from a certificate.** Let `R` be a projective
resolution of `Z` whose complex is the complex of projective left modules of the certificate
`certT`. If a certificate `certM` passes `RawCertificate.check`, and passes `checkRetraction` with
raw matrices `f` and `g`, then its complex of projective left modules is a projective resolution of
`Z`. -/
noncomputable def retractCertificateResolution (h : checkRetraction θ P certM certT f g = true) :
    ProjectiveResolution Z :=
  have h' := checkRetraction_iff.1 h
  have hf := (checkChainMap_iff.1 h'.1).1
  have hg := (checkChainMap_iff.1 h'.2.1).1
  letI : DecidableEq (certM.toIdempotentSumComplexOfCheck θ P hM).ι :=
    inferInstanceAs (DecidableEq (Fin _))
  letI : DecidableEq (certT.toIdempotentSumComplexOfCheck θ P hT).ι :=
    inferInstanceAs (DecidableEq (Fin _))
  leftRetractResolution R hR (isLeftChainMap_of_checkChainMap hM hT h'.1)
    (isLeftChainMap_of_checkChainMap hT hM h'.2.1)
    (sum_leftInterp_mul_leftInterp_of_checkCompEqIdemRows hM
      (fun _ hu => tgt_lt_of_checkMapEntries hf hu) h'.2.2.1)
    (fun a c ha _ => sum_leftInterp_mul_leftInterp_of_checkCompEqIdemDegreeZero hT
      (fun _ hu => tgt_lt_of_checkMapEntries hg hu) h'.2.2.2 a c ha)

/-- The complex of `retractCertificateResolution` is the complex of projective left modules of the
certificate `certM`. -/
@[simp] lemma retractCertificateResolution_complex
    (h : checkRetraction θ P certM certT f g = true) :
    (retractCertificateResolution R hT hR hM h).complex =
      leftChainComplex (certM.toIdempotentSumComplexOfCheck θ P hM) := rfl

end Resolution

end KLRW.Certificate
