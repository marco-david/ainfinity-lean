/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RawMatrixEntries
public import KLRW.Certificate.Soundness
public import KLRW.Exactness.LeftModule

/-! # The interpretation of raw matrices

This file interprets the raw matrices of `KLRW/Certificate/RawMatrix.lean` as matrices over the
KLRW algebra, and proves that the operations on raw matrices are those of matrices. It also proves
that the idempotents of a raw certificate that pass `checkIdemEqOne` are identities, and gives the
components (`KLRW.leftComponent`) of the complex of a certificate.

## Main definitions

* `RawMatrix.interp θ P n x`: the matrix over the KLRW algebra of a raw matrix `x`.
* `RawMatrix.leftInterp`: the matrix of the reflected entries of a raw matrix, which acts on left
  modules.

## Main statements

* `RawMatrix.interp_mul`: the product of raw matrices is the product of matrices. Its entrywise
  form is `RawMatrix.interp_entry_mul_eq_sum` (`KLRW/Certificate/RawMatrixEntries.lean`).
* `RawMatrix.interp_eq_zero_of_isZero`: the soundness of the zero test.
* `RawCertificate.idem_val_eq_idemMorph`: an idempotent that passes `checkIdemEqOne` is the
  identity. `idem_eq_of_all_checkIdemEqOne` states this as an equation of morphisms.
* `leftComponent_eq_unop_flip_interp_dElt`, `leftComponent_eq_leftInterp`: the left components of
  the complex of a certificate, from the entries of the differential and as the matrix
  `RawMatrix.leftInterp`.
* `leftComponent_eq_zero_of_forall_ne`: they are zero where the certificate has no component.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

/-! ## The matrix that acts on left modules -/

section LeftInterp

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- The matrix of a raw matrix that acts on the complexes of left modules, for `m` rows and `n`
columns: the entry from `a` to `b` is the reflection of the raw entry, as for the components of the
differential (`KLRW.leftComponent`). -/
noncomputable def RawMatrix.leftInterp (m n : ℕ) (x : RawMatrix S V numRed) (a : Fin m)
    (b : Fin n) : KLRWAlg θ P :=
  (KLRWAlg.flip θ (RawElt.interp θ P (x.entry a b))).unop

/-- The product of the matrices of `x` and `y` is given by the rows of the composite "first `x`,
then `y`". -/
lemma RawMatrix.sum_leftInterp_mul_leftInterp {x : RawMatrix S V numRed} {l m n : ℕ}
    (hx : ∀ u ∈ x, u.tgt < m) (y : RawMatrix S V numRed) (a : Fin l) (c : Fin n) :
    ∑ b, x.leftInterp θ P l m a b * y.leftInterp θ P m n b c =
      (KLRWAlg.flip θ (RawElt.interp θ P ((x.rowComp y a).entry a c))).unop := by
  simp only [interp_entry_rowComp θ P hx, map_sum, Finset.unop_sum, unop_flip_mul, leftInterp]

end LeftInterp

/-! ## Entries of raw matrices -/

section Entries

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {x : RawMatrix S V numRed} {m n : ℕ}

/-- An entry without components is zero. -/
lemma RawMatrix.leftInterp_eq_zero {a : Fin m} {b : Fin n}
    (h : ∀ u ∈ x, u.src = a → u.tgt ≠ b) : x.leftInterp θ P m n a b = 0 := by
  rw [leftInterp, entry, List.filter_eq_nil_iff.2 fun u hu hab => ?_, List.flatMap_nil,
    RawElt.interp_nil, map_zero, MulOpposite.unop_zero]
  exact h u hu (of_decide_eq_true hab).1 (of_decide_eq_true hab).2

/-- If all components with target `b` absorb the element `e`, so do the entries of the matrix. -/
lemma RawMatrix.leftInterp_mul_of_forall [DecidableRel Γ.Adj] [DecidableEq S] {a : Fin m}
    {b : Fin n} {e : RawElt S V numRed} (h : ∀ u ∈ x, u.tgt = b →
      (normalize θ P ((u.elt.comp e).sub u.elt)).isZero = true) :
    x.leftInterp θ P m n a b * (KLRWAlg.flip θ (RawElt.interp θ P e)).unop =
      x.leftInterp θ P m n a b := by
  rw [leftInterp, ← unop_flip_mul, entry, RawElt.interp_flatMap, ← List.sum_map_mul_left]
  refine congrArg (fun z => (KLRWAlg.flip θ (List.sum z)).unop) (List.map_congr_left fun u hu => ?_)
  obtain ⟨hu, hab⟩ := List.mem_filter.1 hu
  simpa [RawElt.interp_comp, sub_eq_zero] using
    interp_eq_zero_of_isZero_normalize θ (h u hu (of_decide_eq_true hab).2)

/-- The entries of a sum of two matrices. -/
lemma RawMatrix.interp_entry_append (x y : RawMatrix S V numRed) (a b : ℕ) :
    RawElt.interp θ P ((x ++ y).entry a b) =
      RawElt.interp θ P (x.entry a b) + RawElt.interp θ P (y.entry a b) := by
  rw [entry, List.filter_append, List.flatMap_append, RawElt.interp_append, entry, entry]

end Entries

/-! ## The components of a certificate -/

/-- If the certificate has no component from the summand `a` to the summand `b`, the entry of its
differential is the empty sum. -/
lemma RawCertificate.dElt_eq_nil {S V : Type*} {numRed : ℕ} {cert : RawCertificate S V numRed}
    {a b : ℕ} (h : ∀ x ∈ cert.components, x.src = a → x.tgt ≠ b) : cert.dElt a b = [] := by
  rw [RawCertificate.dElt, List.filter_eq_nil_iff.2 fun x hx hxb => ?_, List.flatMap_nil]
  obtain ⟨hmem, ha, hb⟩ := RawCertificate.mem_filter_outgoing.1 (List.mem_filter.2 ⟨hx, hxb⟩)
  exact h x hmem ha hb

section Components

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] [DecidableRel Γ.Adj] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {cert : RawCertificate S V numRed}

omit [Fintype V] in
/-- The targets of the components of a certificate that pass `checkComponents` are summands. -/
lemma tgt_lt_of_checkComponents (hc : checkComponents θ P cert = true)
    {x : RawComponent S V numRed} (hx : x ∈ cert.components) : x.tgt < cert.summands.length :=
  tgt_lt_of_checkComponent (checkComponent_of_mem hc hx)

/-- The targets of the components of a checked certificate are summands. -/
lemma tgt_lt_of_mem_components (hcert : cert.check θ P = true)
    {x : RawComponent S V numRed} (hx : x ∈ cert.components) : x.tgt < cert.summands.length :=
  tgt_lt_of_checkComponents (RawCertificate.check_eq_true_iff.1 hcert).2.1 hx

end Components

/-! ## The matrix of a raw matrix -/

section Interp

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (n : ℕ)

/-- The matrix over the KLRW algebra of a raw matrix, with indices below `n`. Components with
other indices are ignored. -/
noncomputable def RawMatrix.interp (x : RawMatrix S V numRed) :
    Matrix (Fin n) (Fin n) (KLRWAlg θ P) :=
  Matrix.of fun b a => RawElt.interp θ P (x.entry a b)

variable {n}

@[simp] lemma RawMatrix.interp_nil : RawMatrix.interp θ P n [] = 0 := rfl

lemma RawMatrix.interp_append (x y : RawMatrix S V numRed) :
    RawMatrix.interp θ P n (x ++ y) = RawMatrix.interp θ P n x + RawMatrix.interp θ P n y := by
  ext b a
  simp [RawMatrix.interp, RawMatrix.entry]

lemma RawMatrix.interp_cons (u : RawComponent S V numRed) (x : RawMatrix S V numRed) :
    RawMatrix.interp θ P n (u :: x) = RawMatrix.interp θ P n [u] + RawMatrix.interp θ P n x :=
  RawMatrix.interp_append θ P [u] x

lemma RawMatrix.interp_flatMap {α : Type*} (g : α → RawMatrix S V numRed) (l : List α) :
    RawMatrix.interp θ P n (l.flatMap g) = (l.map fun t => RawMatrix.interp θ P n (g t)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.flatMap_cons, interp_append, ih, List.map_cons, List.sum_cons]

lemma RawMatrix.interp_singleton_apply (u : RawComponent S V numRed) (b a : Fin n) :
    RawMatrix.interp θ P n [u] b a =
      if u.src = a ∧ u.tgt = b then RawElt.interp θ P u.elt else 0 := by
  by_cases h : u.src = a ∧ u.tgt = b <;> simp [RawMatrix.interp, RawMatrix.entry, h]

/-- The matrix of a single component. -/
lemma RawMatrix.interp_singleton (a b : Fin n) (y : RawElt S V numRed) :
    RawMatrix.interp θ P n [⟨a, b, y⟩] = Matrix.single b a (RawElt.interp θ P y) := by
  ext b' a'
  simp only [interp_singleton_apply, Matrix.single_apply, Fin.ext_iff, and_comm]

lemma RawMatrix.interp_smul (c : S) (x : RawMatrix S V numRed) :
    RawMatrix.interp θ P n (x.smul c) = c • RawMatrix.interp θ P n x := by
  induction x with
  | nil => simp [RawMatrix.smul]
  | cons u x ih =>
    rw [RawMatrix.interp_cons, smul_add, ← ih, RawMatrix.smul, List.map_cons, interp_cons]
    congr 1
    ext b a
    simp [interp_singleton_apply]

/-- The product of two components. -/
lemma RawMatrix.interp_singleton_mul_interp_singleton (v u : RawComponent S V numRed)
    (hu : u.tgt < n) :
    RawMatrix.interp θ P n [v] * RawMatrix.interp θ P n [u] =
      if v.src = u.tgt then RawMatrix.interp θ P n [⟨u.src, v.tgt, u.elt.comp v.elt⟩] else 0 := by
  ext c a
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨u.tgt, hu⟩ (fun b _ hb => ?_) (by simp)]
  · split_ifs with h <;> simp [interp_singleton_apply, h, RawElt.interp_comp, ite_and]
  · have : u.tgt ≠ b := fun h => hb (Fin.ext h.symm)
    simp [interp_singleton_apply, this]

/-- The product of raw matrices is the product of matrices. -/
theorem RawMatrix.interp_mul (x : RawMatrix S V numRed) {y : RawMatrix S V numRed}
    (hy : ∀ u ∈ y, u.tgt < n) :
    RawMatrix.interp θ P n (x.mul y) = RawMatrix.interp θ P n x * RawMatrix.interp θ P n y :=
  Matrix.ext fun c a => interp_entry_mul_eq_sum θ P hy x a c

/-- **Soundness of the zero test.** -/
lemma RawMatrix.interp_eq_zero_of_isZero [DecidableEq S] [DecidableRel Γ.Adj]
    {x : RawMatrix S V numRed} (h : x.isZero θ P = true) : RawMatrix.interp θ P n x = 0 := by
  ext b a
  change RawElt.interp θ P (x.entry a b) = 0
  by_cases hab : (a.1, b.1) ∈ (x.map fun u => (u.src, u.tgt)).dedup
  · exact interp_eq_zero_of_isZero_normalize θ (List.all_eq_true.1 h _ hab)
  · have hn : x.filter (fun u => u.src = a.1 ∧ u.tgt = b.1) = [] :=
      List.filter_eq_nil_iff.2 fun u hu => by simp_all
    rw [RawMatrix.entry, hn, List.flatMap_nil, RawElt.interp_nil]

end Interp

/-! ## Trivial idempotents -/

section Certificate

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S]
variable [DecidableRel Γ.Adj] {P : KLRWStructure Γ numRed} {cert : RawCertificate S V numRed}
variable [DecidableEq S] {θ : KLRWParams S Γ}

/-- **Trivial idempotents.** If the idempotents of a checked certificate pass `checkIdemEqOne`,
the idempotent of every summand of its complex is the identity of its object. -/
theorem RawCertificate.idem_val_eq_idemMorph (hc : cert.check θ P = true)
    (h : cert.summands.all (checkIdemEqOne θ P) = true)
    (a : (cert.toIdempotentSumComplexOfCheck θ P hc).ι) :
    ((cert.toIdempotentSumComplexOfCheck θ P hc).idem a).val =
      idemMorph θ ((cert.toIdempotentSumComplexOfCheck θ P hc).obj a).toKLRWObject := by
  have h0 := interp_eq_zero_of_isZero_normalize θ
    (List.all_eq_true.1 h _ (List.getElem_mem (Fin.isLt (n := cert.summands.length) a)))
  rwa [RawElt.interp_sub, sub_eq_zero,
    ← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hc a, RawElt.interp_one_nil] at h0

end Certificate

/-! ## The complex of a certificate -/

section Complex

open CategoryTheory

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable [DecidableRel Γ.Adj] [DecidableEq S] {cert : RawCertificate S V numRed}
variable (hcert : cert.check θ P = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- If all idempotents of the certificate pass `checkIdemEqOne`, they are identities. -/
lemma idem_eq_of_all_checkIdemEqOne (h : cert.summands.all (checkIdemEqOne θ P) = true)
    (a : (𝕋).ι) : (𝕋).idem a = 𝟙 _ :=
  KLRWCat.hom_ext ((cert.idem_val_eq_idemMorph hcert h a).trans (KLRWCat.id_val _).symm)

/-- The left components of the complex of a certificate are the reflections of the entries of its
differential. -/
lemma leftComponent_eq_unop_flip_interp_dElt (a b : (𝕋).ι) {i j : ℕ}
    (ha : Fin.val (n := cert.summands.length) a = i)
    (hb : Fin.val (n := cert.summands.length) b = j) :
    leftComponent (𝕋) a b = (KLRWAlg.flip θ (RawElt.interp θ P (cert.dElt i j))).unop := by
  subst ha hb
  rfl

/-- If there is no component from `a` to `b`, the left component is zero. -/
lemma leftComponent_eq_zero_of_forall_ne (a b : Fin cert.summands.length)
    (h : ∀ x ∈ cert.components, x.src = a → x.tgt ≠ b) : leftComponent (𝕋) a b = 0 := by
  rw [leftComponent_eq_unop_flip_interp_dElt hcert a b rfl rfl, RawCertificate.dElt_eq_nil h,
    RawElt.interp_nil, map_zero, MulOpposite.unop_zero]

end Complex

section LeftInterp

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] [DecidableRel Γ.Adj] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- The left components of the complex of a certificate are the entries of the matrix of its
components. -/
lemma leftComponent_eq_leftInterp {cert : RawCertificate S V numRed} (hcert : cert.check θ P = true)
    (a b : Fin cert.summands.length) :
    leftComponent (cert.toIdempotentSumComplexOfCheck θ P hcert) a b =
      RawMatrix.leftInterp θ P _ _ cert.components a b := by
  rw [leftComponent_eq_unop_flip_interp_dElt hcert a b rfl rfl, cert.dElt_eq_entry]
  rfl

end LeftInterp

end KLRW.Certificate
