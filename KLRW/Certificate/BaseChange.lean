/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RawMatrixSoundness
public import KLRW.Exactness.LeftModuleBaseChange
public import KLRW.Straightening.BaseChange

/-! # Base change of the complex of a checked certificate

A certificate is checked over one coefficient ring `S`, for instance `ℤ`, where the check
computes fastest. A ring homomorphism `f : S →+* T` then transports its complex to the KLRW
category over `T` with the parameters `θ.map f`:

`(cert.toIdempotentSumComplexOfCheck θ P h).map (KLRWCat.baseChange f θ)`.

This file identifies the result: it has the same summands, and its idempotents and the entries of
its differential are the interpretations over `T` of the raw elements of the certificate with
their coefficients mapped by `f`. So a check over `ℤ` yields the complex over every commutative
ring `T`, for the parameters that are the images in `T` of the integral ones.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening

variable {S T V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] [CommRing T]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
variable (cert : RawCertificate S V numRed) (f : S →+* T) (h : cert.check θ P = true)

/-- After base change, the summands of the complex of a checked certificate have the same
states. -/
lemma RawCertificate.map_baseChange_obj_toList (a : Fin cert.summands.length) :
    (((cert.toIdempotentSumComplexOfCheck θ P h).map (KLRWCat.baseChange f θ)).obj
      a).toKLRWObject.toList = cert.summands[a.1].state := by
  simp

/-- After base change along `f`, the idempotent of a summand is the interpretation of its raw
idempotent with coefficients mapped by `f`. -/
lemma RawCertificate.map_baseChange_idem_val (a : Fin cert.summands.length) :
    (((cert.toIdempotentSumComplexOfCheck θ P h).map (KLRWCat.baseChange f θ)).idem a).val =
      RawElt.interp (θ.map f) P (RawElt.mapCoeff f cert.summands[a.1].idem) :=
  (RawElt.interp_mapCoeff ..).symm

/-- After base change along `f`, the entry of the differential from `a` to `b` is the
interpretation of the raw entry `cert.dElt a b` with coefficients mapped by `f`. -/
lemma RawCertificate.map_baseChange_d_val (a b : Fin cert.summands.length) :
    (((cert.toIdempotentSumComplexOfCheck θ P h).map (KLRWCat.baseChange f θ)).d a b).val =
      RawElt.interp (θ.map f) P (RawElt.mapCoeff f (cert.dElt a b)) :=
  (RawElt.interp_mapCoeff ..).symm

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The matrix with mapped coefficients is the base change of the matrix. -/
lemma RawMatrix.leftInterp_mapCoeff (x : RawMatrix S V numRed) {m n : ℕ} (a : Fin m) (b : Fin n) :
    (x.mapCoeff f).leftInterp (θ.map f) P m n a b =
      KLRWAlg.baseChange f θ (x.leftInterp θ P m n a b) := by
  rw [leftInterp, entry_mapCoeff, RawElt.interp_mapCoeff, KLRWAlg.unop_flip_baseChange, leftInterp]

/-- The complex of a checked certificate over another coefficient ring: its base change along
`f`, a chain complex of formal direct summands of the KLRW category over `T` with the parameters
`θ.map f`. Its idempotents and its differential are described by
`RawCertificate.map_baseChange_idem_val` and `RawCertificate.map_baseChange_d_val`. -/
noncomputable def RawCertificate.toChainComplexOver :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat (θ.map f) P))) ℕ :=
  ((cert.toIdempotentSumComplexOfCheck θ P h).map (KLRWCat.baseChange f θ)).toChainComplex

end KLRW.Certificate
