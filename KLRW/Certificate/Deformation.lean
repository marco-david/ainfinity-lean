/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RigiditySoundness
public import KLRW.Deformation.Polynomial

/-! # Uniqueness of the corrected differential of a certificate complex

A raw certificate with trivial idempotents, checked at parameters `θ₀` in a ring `k`, is a
complex `(⊕ₐ e_{X_a} A₀, D₀)` of right modules over the KLRW algebra `A₀` with these parameters:
the entry of the matrix `D₀` from `a` to `b` lies in `e_{X_b} A₀ e_{X_a}`, and the product of
matrices is the composition (`KLRW/Deformation/GradedEnd.lean`; the reflection `KLRWAlg.flip`
turns it into the complex of left modules `⊕ₐ A₀ e_{X_a}`). Let `θ` be
parameters in a polynomial ring `k[x_i]` that specialize to `θ₀` at the origin `x = 0`, and let
`A` be the KLRW algebra with the parameters `θ`; the variables have degree `0`. The differential
`D₀` need not lift to a differential on `⊕ₐ e_{X_a} A`: its square over `A` may have terms of
positive order in the variables, which have to be corrected order by order. This is how the
reference implementation `klrw_project` builds the stable envelopes of a cup state, with
`θ₀ = 0`.

A *deformation* of the differential of the certificate (`RawCertificate.IsDeformation`) is a
graded differential `D` on `⊕ₐ e_{X_a} A` that specializes to `D₀` at the origin. This file
shows that it is unique up to gauge equivalence, to every order in the variables, if the
certificate has a witness of rigidity that passes `checkRigidity`: for two deformations `D`,
`D'` and every `N` there is a graded endomorphism `H` of homological degree `0`, zero at the
origin, with `D' * (1 + H) ≡ (1 + H) * D` modulo the `N`-th power of the ideal of the variables
(`RawCertificate.exists_gauge_of_checkRigidity`).

The statement is about uniqueness only. It does not say that a deformation exists, and for
each `N` it gives an `H` that depends on `N`.

## Main definitions

* `RawCertificate.stateIdem cert θ P a`: the idempotent `e_{X_a}` of the state of the summand
  `a`, over any parameters.
* `RawCertificate.IsDeformation cert θ P D`: `D` is a graded differential over the parameters
  `θ` in a polynomial ring that specializes to the differential of the certificate.

## Main statements

* `RawCertificate.exists_gauge_of_checkRigidity`: two deformations are gauge equivalent to
  every order.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWAlg MvPolynomial

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed} {k : Type*} [CommRing k] {cert : RawCertificate k V numRed}

/-! ## The idempotents of the states -/

section StateIdem

variable {R : Type*} [CommRing R] (θ : KLRWParams R Γ)

/-- The idempotent of the state of the summand `a` of a raw certificate, in the KLRW algebra
with any parameters: the identity of the object `X_a`, the idempotent of the summand `a` if the
certificate has trivial idempotents. It is zero if the state is not an object. -/
noncomputable def RawCertificate.stateIdem (cert : RawCertificate k V numRed)
    (θ : KLRWParams R Γ) (P : KLRWStructure Γ numRed) (a : Fin cert.summands.length) :
    KLRWAlg θ P :=
  RawElt.interp θ P [(1, ⟨cert.summands[a.1].state, []⟩)]

omit [CommRing k] in
lemma RawCertificate.stateIdem_eq_idemMorph {a : Fin cert.summands.length} {X : KLRWObject P}
    (h : X.toList = cert.summands[a.1].state) : cert.stateIdem θ P a = idemMorph θ X := by
  rw [stateIdem, ← h, RawElt.interp_one_nil]

end StateIdem

/-! ## Deformations -/

variable {σ : Type*} [DecidableRel Γ.Adj]

/-- A deformation of the differential of a raw certificate with trivial idempotents, for
parameters `θ` in a polynomial ring over `k` whose variables have degree `0`: a graded
endomorphism `D` of the right module `⊕ₐ e_{X_a} A` (`RawCertificate.stateIdem`) of homological
degree `-1` that squares to zero and specializes at the origin to the differential of the
certificate. -/
structure RawCertificate.IsDeformation (cert : RawCertificate k V numRed)
    (θ : KLRWParams (MvPolynomial σ k) Γ) (P : KLRWStructure Γ numRed)
    (D : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P)) :
    Prop where
  /-- `D` is a graded endomorphism of homological degree `-1` of the summands. -/
  mem_gradedEnd : D ∈ gradedEnd (grading θ P) (cert.stateIdem θ P)
    (fun a => cert.summands[a.1].hdeg) cert.shift 1
  /-- `D` is a differential. -/
  mul_self : D * D = 0
  /-- At the origin, the component of `D` from `a` to `b` is that of the certificate. -/
  baseChange_apply (b a : Fin cert.summands.length) :
    KLRWAlg.baseChange constantCoeff θ (D b a) =
      RawElt.interp (θ.map constantCoeff) P (cert.dElt a b)

section Gauge

variable [DecidableEq k] {θ : KLRWParams (MvPolynomial σ k) Γ}
  (hc : cert.check (θ.map constantCoeff) P = true)

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq k] in
/-- A certificate that passes the check of rigidity has trivial idempotents. -/
lemma all_checkIdemEqOne_of_checkRigidity [DecidableRel Γ.Adj] [DecidableEq k]
    {θ₀ : KLRWParams k Γ} {w : RawRigidityWitness k V numRed}
    (hw : checkRigidity θ₀ P cert w = true) :
    cert.summands.all (checkIdemEqOne θ₀ P) = true := by
  simp only [checkRigidity, Bool.and_eq_true] at hw
  exact hw.1.1.2

include hc in
/-- At the origin, the idempotents of the states are the idempotents of the complex of a
certificate with trivial idempotents. -/
lemma RawCertificate.baseChange_stateIdem
    (hid : cert.summands.all (checkIdemEqOne (θ.map constantCoeff) P) = true)
    (a : Fin cert.summands.length) :
    KLRWAlg.baseChange constantCoeff θ (cert.stateIdem θ P a) =
      ((cert.toIdempotentSumComplexOfCheck (θ.map constantCoeff) P hc).idem a).val := by
  have hX := cert.toIdempotentSumComplexOfCheck_obj_toList (θ.map constantCoeff) P hc a
  rw [cert.stateIdem_eq_idemMorph θ hX, baseChange_idemMorph]
  exact (cert.idem_val_eq_idemMorph hc hid a).symm

include hc in
/-- At the origin, a deformation is the matrix of the differential of the certificate. -/
lemma RawCertificate.IsDeformation.map_baseChange
    {D : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P)}
    (hD : cert.IsDeformation θ P D) :
    D.map (KLRWAlg.baseChange constantCoeff θ) =
      dMatrix (cert.toIdempotentSumComplexOfCheck (θ.map constantCoeff) P hc) :=
  Matrix.ext fun b a => hD.baseChange_apply b a

/-- **Uniqueness of the corrected differential of a certificate complex, to every order.**
Let a raw certificate over a domain `k`, checked at the parameters `θ₀`, have a witness of
rigidity that passes `checkRigidity`, and let `θ` be parameters in a polynomial ring over `k`
that specialize to `θ₀` at the origin. Then two deformations `D`, `D'` of the differential of
the certificate over `θ` are gauge equivalent to every order: for every `N` there is a graded
endomorphism `H` of homological degree `0` of the summands that vanishes at the origin, such
that `D' * (1 + H) - (1 + H) * D` has all entries in `I ^ N • A`, where `I` is the ideal of the
variables and `A` the KLRW algebra with the parameters `θ`. -/
theorem RawCertificate.exists_gauge_of_checkRigidity [IsDomain k] {θ₀ : KLRWParams k Γ}
    (hθ : θ.map constantCoeff = θ₀) (hc : cert.check θ₀ P = true)
    (w : RawRigidityWitness k V numRed) (hw : checkRigidity θ₀ P cert w = true)
    {D D' : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P)}
    (hD : cert.IsDeformation θ P D) (hD' : cert.IsDeformation θ P D') (N : ℕ) :
    ∃ H ∈ gradedEnd (grading θ P) (cert.stateIdem θ P) (fun a => cert.summands[a.1].hdeg)
        cert.shift 0,
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧
      ∀ b a, (D' * (1 + H) - (1 + H) * D) b a ∈
        (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  subst hθ
  have hX := cert.toIdempotentSumComplexOfCheck_obj_toList (θ.map constantCoeff) P hc
  have hg (a) := cert.stateIdem_eq_idemMorph θ (hX a)
  refine exists_gauge_of_isRigid (fun a => hg a ▸ isIdempotentElem_idemMorph _)
    (fun a => hg a ▸ idemMorph_mem_grading θ _) hD.mem_gradedEnd hD'.mem_gradedEnd hD.mul_self
    hD'.mul_self ((hD'.map_baseChange hc).trans (hD.map_baseChange hc).symm) ?_ N
  rw [hD.map_baseChange hc,
    funext (cert.baseChange_stateIdem hc (all_checkIdemEqOne_of_checkRigidity hw))]
  exact cert.isRigid_of_checkRigidity hc w hw

end Gauge

end KLRW.Certificate
