/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Soundness
public import KLRW.Straightening.Grading

/-! # The complex of a checked certificate is graded

The check of a raw certificate (`KLRW.Certificate.RawCertificate.check`) tests, on raw words,
that the idempotent of every summand has degree `0` and that every component of the differential
from the summand `a` to the summand `b` has degree `1 + offset_a - offset_b`. By
`KLRW.Straightening.RawElt.interp_mem_grading` these raw tests are sound: in the complex of a
checked certificate, the idempotents and the entries of the differential are homogeneous elements
of these degrees for the `q`-grading `KLRW.KLRWAlg.grading` of the KLRW algebra.

## Main statements

* `RawCertificate.toIdempotentSumComplex_idem_mem_grading`: the idempotents have degree `0`.
* `RawCertificate.toIdempotentSumComplex_d_mem_grading`: the entry of the differential from `a`
  to `b` has degree `1 + offset_a - offset_b` (it is `0` if there is no component from `a` to
  `b`).
* `RawCertificate.toIdempotentSumComplexOfCheck_idem_mem_grading`,
  `RawCertificate.toIdempotentSumComplexOfCheck_d_mem_grading`: the same for a certificate that
  passes the full check.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWAlg

variable {S V : Type*} {numRed : ℕ}
variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (fuel : ℕ)
  (cert : RawCertificate S V numRed)

section Checks

variable (hs : checkSummands θ P fuel cert = true) (hc : checkComponents θ P fuel cert = true)
  (hr : checkRows θ P fuel cert 0 cert.summands.length = true)

/-- In the complex of a checked certificate, the idempotent of every summand is homogeneous of
degree `0`. -/
theorem RawCertificate.toIdempotentSumComplex_idem_mem_grading (a : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplex θ P fuel hs hc hr).idem a).val ∈ grading θ P 0 :=
  RawElt.interp_mem_grading θ (isHomogeneous_of_checkSummand (checkSummand_getElem hs a))

/-- In the complex of a checked certificate, the entry of the differential from the summand `a`
to the summand `b` is homogeneous of degree `1 + offset_a - offset_b`. -/
theorem RawCertificate.toIdempotentSumComplex_d_mem_grading (a b : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplex θ P fuel hs hc hr).d a b).val ∈
      grading θ P (1 + cert.summands[a.1].offset - cert.summands[b.1].offset) := by
  rw [RawCertificate.toIdempotentSumComplex_d_val_eq_interp_dElt]
  exact RawElt.interp_mem_grading θ
    (isHomogeneous_dElt hc (List.getElem?_eq_getElem a.2) (List.getElem?_eq_getElem b.2))

end Checks

section FullCheck

variable (h : cert.check θ P fuel = true)

/-- In the complex of a certificate that passes the full check, the idempotent of every summand
is homogeneous of degree `0`. -/
theorem RawCertificate.toIdempotentSumComplexOfCheck_idem_mem_grading
    (a : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplexOfCheck θ P fuel h).idem a).val ∈ grading θ P 0 :=
  cert.toIdempotentSumComplex_idem_mem_grading θ P fuel _ _ _ a

/-- In the complex of a certificate that passes the full check, the entry of the differential
from the summand `a` to the summand `b` is homogeneous of degree `1 + offset_a - offset_b`. -/
theorem RawCertificate.toIdempotentSumComplexOfCheck_d_mem_grading
    (a b : Fin cert.summands.length) :
    ((cert.toIdempotentSumComplexOfCheck θ P fuel h).d a b).val ∈
      grading θ P (1 + cert.summands[a.1].offset - cert.summands[b.1].offset) :=
  cert.toIdempotentSumComplex_d_mem_grading θ P fuel _ _ _ a b

end FullCheck

end KLRW.Certificate
