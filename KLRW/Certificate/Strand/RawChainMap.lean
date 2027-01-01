/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RetractSoundness
public import KLRW.Certificate.Strand.GivenComplex

/-! # Complexes and chain maps from raw matrices that satisfy equations

A raw certificate whose matrices satisfy the equations of a complex gives a complex, and a raw
matrix that commutes with the differentials gives a chain map. In contrast to
`RawCertificate.toIdempotentSumComplex` and `RawMatrix.leftInterp`, the equations are hypotheses in
the KLRW algebra, and not tests. So they can also come from other equations: in the strand variant,
`d ≫ d = 0` follows from the equations of a retract.

The equations are written with matrices over the KLRW algebra (`RawMatrix.leftMatrix`). The
comparison of two lists of raw rows (`checkRowsEq`) gives them.

## Main definitions

* `RawMatrix.leftMatrix`: the matrix of the reflected entries of a raw matrix.
* `RawCertificate.toComplex`: the complex of a raw certificate that satisfies the equations.
* `RawMatrix.toChainMap`: the chain map of a raw matrix that satisfies the equations.
* `checkRowsEq`: the comparison of two families of raw rows.
* `checkIsChainMap`: the test of a chain map.

## Main statements

* `RawCertificate.isGivenBy_toComplex`: the complex is given by the certificate.
* `RawMatrix.leftApp_toChainMap`: the entries of the chain map.
* `leftEntry_eq_of_checkRowsEq`: soundness of the comparison.
* `RawMatrix.isChainMap_of_check`: soundness of the test of a chain map.
-/

@[expose] public section

namespace KLRW

open CategoryTheory KLRW.Straightening

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n : ℕ}
variable {P : KLRWStructure Γ n} [CommRing S] {θ : KLRWParams S Γ}

/-- Two morphisms are equal if their reflections are equal. -/
lemma KLRWCat.hom_ext_unop_flip {X Y : KLRWCat θ P} {f g : X ⟶ Y}
    (h : (KLRWAlg.flip θ f.val).unop = (KLRWAlg.flip θ g.val).unop) : f = g :=
  KLRWCat.hom_ext (by
    rw [← KLRWAlg.unop_flip_unop_flip θ f.val, h, KLRWAlg.unop_flip_unop_flip])

/-- A morphism is zero if its reflection is zero. -/
lemma KLRWCat.eq_zero_of_unop_flip {X Y : KLRWCat θ P} {f : X ⟶ Y}
    (h : (KLRWAlg.flip θ f.val).unop = 0) : f = 0 :=
  KLRWCat.hom_ext_unop_flip (by
    rw [h, KLRWCat.zero_val, map_zero, MulOpposite.unop_zero])

namespace Certificate

/-! ## The matrix of a raw matrix -/

/-- The matrix over the KLRW algebra of a raw matrix, for two numberings of the indices. -/
noncomputable def RawMatrix.leftMatrix (θ : KLRWParams S Γ) (P : KLRWStructure Γ n)
    {ι ι' : Type*} (e : ι → ℕ) (e' : ι' → ℕ) (x : RawMatrix S V n) : Matrix ι ι' (KLRWAlg θ P) :=
  .of fun a b => x.leftEntry θ P (e a) (e' b)

/-- An entry of a product of matrices is an entry of a raw row. -/
lemma RawMatrix.leftMatrix_mul_apply {ι ι' ι'' : Type*} [Fintype ι'] {e : ι → ℕ} {e' : ι' → ℕ}
    {e'' : ι'' → ℕ} {N : ℕ} (h : IsNumbering e' N) {x : RawMatrix S V n} (hx : ∀ u ∈ x, u.tgt < N)
    (y : RawMatrix S V n) (a : ι) (c : ι'') :
    (x.leftMatrix θ P e e' * y.leftMatrix θ P e' e'') a c =
      (x.rowComp y (e a)).leftEntry θ P (e a) (e'' c) :=
  h.sum_leftEntry_mul_leftEntry hx y (e a) (e'' c)

/-- The interpretation of an entry of a raw matrix is a morphism. -/
lemma RawMatrix.interp_entry_mem_klrwHom {x : RawMatrix S V n} {a b : ℕ} {X Y : KLRWObject P}
    (h : ∀ u ∈ x, u.src = a → u.tgt = b → u.elt.isFromTo X.toList Y.toList = true) :
    RawElt.interp θ P (x.entry a b) ∈ klrwHom θ X Y := by
  refine RawElt.interp_mem_klrwHom θ (List.all_eq_true.2 fun t ht => ?_)
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
  have hu' := of_decide_eq_true (List.mem_filter.1 hu).2
  exact List.all_eq_true.1 (h u (List.mem_filter.1 hu).1 hu'.1 hu'.2) t ht

/-- The entry between two summands of a matrix that passes `isMapEntry` is a morphism. -/
lemma RawMatrix.interp_entry_mem_klrwHom_of_isMapEntry {k : ℕ} {A B : List (RawSummand S V n)}
    {x : RawMatrix S V n} (hx : ∀ u ∈ x, isMapEntry k A B u = true) {a b : ℕ}
    {s t : RawSummand S V n} (hs : A[a]? = some s) (ht : B[b]? = some t) {X Y : KLRWObject P}
    (hX : X.toList = s.state) (hY : Y.toList = t.state) :
    RawElt.interp θ P (x.entry a b) ∈ klrwHom θ X Y :=
  interp_entry_mem_klrwHom fun u hu ha hb => by
    obtain ⟨s', t', hs', ht', -, h⟩ := isMapEntry_spec (hx u hu)
    rw [ha, hs] at hs'
    rw [hb, ht] at ht'
    cases hs'
    cases ht'
    rwa [hX, hY]

/-- An entry between two summands whose degrees do not fit is zero. -/
lemma RawMatrix.leftEntry_eq_zero_of_hdeg_ne {k : ℕ} {A B : List (RawSummand S V n)}
    {x : RawMatrix S V n} (hx : ∀ u ∈ x, isMapEntry k A B u = true) {a b : ℕ}
    {s t : RawSummand S V n} (hs : A[a]? = some s) (ht : B[b]? = some t)
    (h : s.hdeg ≠ t.hdeg + k) : x.leftEntry θ P a b = 0 :=
  leftEntry_eq_zero θ fun u hu ha hb => h <| by
    obtain ⟨s', t', hs', ht', hd, -⟩ := isMapEntry_spec (hx u hu)
    rw [ha, hs] at hs'
    rw [hb, ht] at ht'
    cases hs'
    cases ht'
    exact hd

/-! ## Complexes -/

namespace RawCertificate

/-- The matrix of the idempotents of a raw certificate. -/
noncomputable abbrev idemLeftMatrix (θ : KLRWParams S Γ) (P : KLRWStructure Γ n)
    (C : RawCertificate S V n) :
    Matrix (Fin C.summands.length) (Fin C.summands.length) (KLRWAlg θ P) :=
  RawMatrix.leftMatrix θ P Fin.val Fin.val (C.idemMatrix 1)

/-- The matrix of the differential of a raw certificate. -/
noncomputable abbrev dLeftMatrix (θ : KLRWParams S Γ) (P : KLRWStructure Γ n)
    (C : RawCertificate S V n) :
    Matrix (Fin C.summands.length) (Fin C.summands.length) (KLRWAlg θ P) :=
  RawMatrix.leftMatrix θ P Fin.val Fin.val C.components

omit [DecidableEq V] [Fintype V] in
/-- The numbers of the diagonal matrix of the idempotents are in range. -/
lemma tgt_lt_of_mem_idemMatrix {C : RawCertificate S V n} {c : ℕ → S}
    {u : RawComponent S V n} (hu : u ∈ C.idemMatrix c) : u.tgt < C.summands.length := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
  exact (List.mem_zipIdx' hs).1

/-- The matrix of the idempotents is diagonal. -/
lemma idemLeftMatrix_eq (C : RawCertificate S V n) :
    C.idemLeftMatrix θ P = .diagonal fun a => (C.summands[a].idem).leftInterp θ P := by
  ext a b
  rw [idemLeftMatrix, RawMatrix.leftMatrix, Matrix.of_apply,
    C.leftEntry_idemMatrix 1 (List.getElem?_eq_getElem a.2), Matrix.diagonal_apply, Pi.one_apply,
    one_smul]
  exact ite_cond_congr (propext Fin.val_inj)

/-- The equations of a complex for the matrices of a raw certificate. -/
structure IsComplex (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (C : RawCertificate S V n) :
    Prop where
  /-- The idempotents are idempotent. -/
  idem_mul_idem : C.idemLeftMatrix θ P * C.idemLeftMatrix θ P = C.idemLeftMatrix θ P
  /-- The idempotents of the sources are absorbed. -/
  idem_mul_d : C.idemLeftMatrix θ P * C.dLeftMatrix θ P = C.dLeftMatrix θ P
  /-- The idempotents of the targets are absorbed. -/
  d_mul_idem : C.dLeftMatrix θ P * C.idemLeftMatrix θ P = C.dLeftMatrix θ P
  /-- The differential squares to zero. -/
  d_mul_d : C.dLeftMatrix θ P * C.dLeftMatrix θ P = 0

/-- The test that the states of all summands are states of `P`. -/
def checkStates (P : KLRWStructure Γ n) (C : RawCertificate S V n) : Bool :=
  C.summands.all fun s => RawState.isValid P s.state

variable {C : RawCertificate S V n} (hv : C.checkStates P = true) (hC : C.checkShape = true)
variable (h : C.IsComplex θ P)

/-- The state of a summand. -/
def stateOfCheck (hv : C.checkStates P = true) (a : Fin C.summands.length) : KLRWObject P :=
  .ofList C.summands[a].state (List.all_eq_true.1 hv _ (List.getElem_mem a.2))

omit [CommRing S] in
lemma toList_stateOfCheck (a : Fin C.summands.length) :
    (C.stateOfCheck hv a).toList = C.summands[a].state := KLRWObject.toList_ofList _ _

/-- **The complex of a raw certificate** whose matrices satisfy the equations of a complex. -/
noncomputable def toComplex : IdempotentSumComplex (KLRWCat θ P) where
  ι := Fin C.summands.length
  deg a := C.summands[a].hdeg
  obj a := KLRWCat.of θ (C.stateOfCheck hv a)
  idem a := ⟨C.summands[a].idem.interp θ P, RawElt.interp_mem_klrwHom θ <| by
    rw [toList_stateOfCheck]
    exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 hC).1 _ (List.getElem_mem a.2)⟩
  idem_idem a := KLRWCat.hom_ext_unop_flip <| by
    have := congrFun₂ h.idem_mul_idem a a
    rw [idemLeftMatrix_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq] at this
    exact (unop_flip_comp _ _).trans this
  d a b := ⟨(RawMatrix.entry C.components a b).interp θ P,
    RawMatrix.interp_entry_mem_klrwHom_of_isMapEntry (fun _ => C.isMapEntry_of_checkShape hC)
      (List.getElem?_eq_getElem a.2) (List.getElem?_eq_getElem b.2) (toList_stateOfCheck hv a)
      (toList_stateOfCheck hv b)⟩
  d_eq_zero a b hab := KLRWCat.eq_zero_of_unop_flip <|
    RawMatrix.leftEntry_eq_zero_of_hdeg_ne (fun _ => C.isMapEntry_of_checkShape hC)
      (List.getElem?_eq_getElem a.2) (List.getElem?_eq_getElem b.2) hab
  idem_comp_d a b := KLRWCat.hom_ext_unop_flip <| by
    have := congrFun₂ h.idem_mul_d a b
    rw [idemLeftMatrix_eq, Matrix.diagonal_mul] at this
    exact (unop_flip_comp _ _).trans this
  d_comp_idem a b := KLRWCat.hom_ext_unop_flip <| by
    have := congrFun₂ h.d_mul_idem a b
    rw [idemLeftMatrix_eq, Matrix.mul_diagonal] at this
    exact (unop_flip_comp _ _).trans this
  sum_d_comp_d a c := KLRWCat.eq_zero_of_unop_flip <| by
    rw [KLRWCat.sum_val, map_sum, Finset.unop_sum]
    simp only [unop_flip_comp]
    exact congrFun₂ h.d_mul_d a c

/-- The complex of a raw certificate is given by the certificate. -/
theorem isGivenBy_toComplex :
    IsGivenBy (toComplex hv hC h) C (Fin.val (n := C.summands.length)) where
  numbering := .fin_val _
  exists_summand a := ⟨_, List.getElem?_eq_getElem a.2, rfl, toList_stateOfCheck hv a, rfl⟩
  leftComponent_eq _ _ := rfl

end RawCertificate

/-! ## Chain maps -/

section ChainMap

variable {L R : IdempotentSumComplex (KLRWCat θ P)} {CL CR : RawCertificate S V n}
variable {eL : L.ι → ℕ} {eR : R.ι → ℕ} {x : RawMatrix S V n}

/-- The equations of a chain map from `L` to `R` for the matrix of `x`. -/
structure RawMatrix.IsChainMap (x : RawMatrix S V n) (L R : IdempotentSumComplex (KLRWCat θ P))
    (eL : L.ι → ℕ) (eR : R.ι → ℕ) : Prop where
  /-- The idempotents of the sources are absorbed. -/
  idem_mul : ∀ a b, leftIdem L a * x.leftEntry θ P (eL a) (eR b) = x.leftEntry θ P (eL a) (eR b)
  /-- The idempotents of the targets are absorbed. -/
  mul_idem : ∀ a b, x.leftEntry θ P (eL a) (eR b) * leftIdem R b = x.leftEntry θ P (eL a) (eR b)
  /-- The matrix commutes with the differentials. -/
  sum_mul_d : ∀ a b, ∑ b', x.leftEntry θ P (eL a) (eR b') * leftComponent R b' b =
    ∑ a', leftComponent L a a' * x.leftEntry θ P (eL a') (eR b)

/-- **The chain map of a raw matrix** that satisfies the equations of a chain map. -/
noncomputable def RawMatrix.toChainMap (hL : IsGivenBy L CL eL) (hR : IsGivenBy R CR eR)
    (hx : ∀ u ∈ x, isMapEntry 0 CL.summands CR.summands u = true) (h : x.IsChainMap L R eL eR) :
    IdempotentSumComplex.ChainMap L R where
  app a b := ⟨(x.entry (eL a) (eR b)).interp θ P, by
    obtain ⟨s, hs, -, hX, -⟩ := hL.exists_summand a
    obtain ⟨t, ht, -, hY, -⟩ := hR.exists_summand b
    exact interp_entry_mem_klrwHom_of_isMapEntry hx hs ht hX hY⟩
  app_eq_zero a b hab := KLRWCat.eq_zero_of_unop_flip <| by
    obtain ⟨s, hs, hd, -⟩ := hL.exists_summand a
    obtain ⟨t, ht, hd', -⟩ := hR.exists_summand b
    exact leftEntry_eq_zero_of_hdeg_ne hx hs ht (by rwa [← hd, ← hd'])
  idem_comp_app a b := KLRWCat.hom_ext_unop_flip ((unop_flip_comp _ _).trans (h.idem_mul a b))
  app_comp_idem a b := KLRWCat.hom_ext_unop_flip ((unop_flip_comp _ _).trans (h.mul_idem a b))
  sum_app_comp_d a b := KLRWCat.hom_ext_unop_flip <| by
    simp only [KLRWCat.sum_val, map_sum, Finset.unop_sum, unop_flip_comp]
    exact h.sum_mul_d a b

/-- The entries of the chain map of a raw matrix. -/
@[simp] lemma RawMatrix.leftApp_toChainMap (hL : IsGivenBy L CL eL) (hR : IsGivenBy R CR eR)
    (hx : ∀ u ∈ x, isMapEntry 0 CL.summands CR.summands u = true) (h : x.IsChainMap L R eL eR)
    (a : L.ι) (b : R.ι) : leftApp (x.toChainMap hL hR hx h) a b = x.leftEntry θ P (eL a) (eR b) :=
  rfl

end ChainMap

/-! ## The comparison of rows -/

section Rows

variable [DecidableRel Γ.Adj] [DecidableEq S]

/-- The test that two families of raw rows, one for every summand of `A`, have the same entries. The
words of the row `a` start at the state of the summand `a`. -/
def checkRowsEq (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (A : List (RawSummand S V n))
    (x y : ℕ → RawMatrix S V n) : Bool :=
  A.zipIdx.all fun s => checkRowEq θ P s.1.state s.2 (x s.2) (y s.2)

/-- **Soundness of the comparison of rows.** -/
lemma leftEntry_eq_of_checkRowsEq {A : List (RawSummand S V n)} {x y : ℕ → RawMatrix S V n}
    (h : checkRowsEq θ P A x y = true) {a : ℕ} (ha : a < A.length) (c : ℕ) :
    (x a).leftEntry θ P a c = (y a).leftEntry θ P a c := by
  have := List.all_eq_true.1 h (A[a], a) (List.mk_mem_zipIdx_iff_getElem?.2
    (List.getElem?_eq_getElem ha))
  rw [RawMatrix.leftEntry, RawElt.leftInterp, interp_entry_eq_of_checkRowEq this]
  rfl

/-- The comparison of the rows whose summands have degree zero. -/
def checkZeroRowsEq (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (A : List (RawSummand S V n))
    (x y : ℕ → RawMatrix S V n) : Bool :=
  A.zipIdx.all fun s => decide (s.1.hdeg ≠ 0) ||
    checkRowEq θ P s.1.state s.2 (x s.2) (y s.2)

/-- **Soundness of the comparison of the rows of degree zero.** -/
lemma leftEntry_eq_of_checkZeroRowsEq {A : List (RawSummand S V n)} {x y : ℕ → RawMatrix S V n}
    (h : checkZeroRowsEq θ P A x y = true) {a : ℕ} {s : RawSummand S V n} (ha : A[a]? = some s)
    (hs : s.hdeg = 0) (c : ℕ) : (x a).leftEntry θ P a c = (y a).leftEntry θ P a c := by
  have := List.all_eq_true.1 h (s, a) (List.mk_mem_zipIdx_iff_getElem?.2 ha)
  rw [Bool.or_eq_true, decide_eq_true_eq] at this
  rw [RawMatrix.leftEntry, RawElt.leftInterp,
    interp_entry_eq_of_checkRowEq (this.resolve_left (not_not.2 hs))]
  rfl

variable {ι ι₁ ι₂ ι' : Type*} [Fintype ι₁] [Fintype ι₂] {e : ι → ℕ} {e₁ : ι₁ → ℕ} {e₂ : ι₂ → ℕ}
variable {e' : ι' → ℕ} {N₁ N₂ : ℕ} {A : List (RawSummand S V n)} (he : ∀ a, e a < A.length)
variable {x y x' y' z : RawMatrix S V n}

section Products

variable (h₁ : IsNumbering e₁ N₁) (h₂ : IsNumbering e₂ N₂)
variable (hx : ∀ u ∈ x, u.tgt < N₁) (hx' : ∀ u ∈ x', u.tgt < N₂)
include he h₁ hx

/-- What the comparison of the rows of a product and of a matrix gives. -/
lemma leftMatrix_mul_eq_of_checkRowsEq (h : checkRowsEq θ P A (x.rowComp y) (fun _ => z) = true) :
    x.leftMatrix θ P e e₁ * y.leftMatrix θ P e₁ e' = z.leftMatrix θ P e e' := by
  ext a c
  rw [RawMatrix.leftMatrix_mul_apply h₁ hx, leftEntry_eq_of_checkRowsEq h (he a)]
  rfl

include h₂ hx' in
/-- What the comparison of the rows of two products gives. -/
lemma leftMatrix_mul_eq_mul_of_checkRowsEq
    (h : checkRowsEq θ P A (x.rowComp y) (x'.rowComp y') = true) :
    x.leftMatrix θ P e e₁ * y.leftMatrix θ P e₁ e' =
      x'.leftMatrix θ P e e₂ * y'.leftMatrix θ P e₂ e' := by
  ext a c
  rw [RawMatrix.leftMatrix_mul_apply h₁ hx, RawMatrix.leftMatrix_mul_apply h₂ hx',
    leftEntry_eq_of_checkRowsEq h (he a)]

end Products

omit he [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The row of the product of a column, one element and a row, all with the single index `0`. -/
lemma leftEntry_rowComp_compElt (hx : ∀ u ∈ x, u.tgt < 1) (w : RawElt S V n) (a c : ℕ) :
    ((x.compElt w).rowComp y a).leftEntry θ P a c =
      x.leftEntry θ P a 0 * w.leftInterp θ P * y.leftEntry θ P 0 c := by
  have hw (u) (hu : u ∈ x.compElt w) : u.tgt < 1 := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact hx v hv
  rw [← RawMatrix.leftEntry_compElt, ← IsNumbering.unit.sum_leftEntry_mul_leftEntry hw y a c]
  exact Fintype.sum_unique _

namespace IsGivenBy

variable {T L R : IdempotentSumComplex (KLRWCat θ P)} {C CL CR : RawCertificate S V n}
variable {t : T.ι → ℕ} {eL : L.ι → ℕ} {eR : R.ι → ℕ}

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The diagonal matrix of the idempotents of a given complex. -/
lemma leftMatrix_idemMatrix [DecidableEq T.ι] (hT : IsGivenBy T C t) :
    (C.idemMatrix 1).leftMatrix θ P t t = .diagonal (leftIdem T) := by
  ext a b
  rw [Matrix.diagonal_apply]
  exact (hT.leftEntry_idemMatrix 1 a b).trans (by rw [Pi.one_apply, one_smul])

include he in
/-- A matrix to a given complex absorbs the idempotents, if the comparison of rows says so. -/
lemma leftEntry_mul_leftIdem_of_checkRowsEq (hT : IsGivenBy T C t)
    (hx : ∀ u ∈ x, u.tgt < C.summands.length)
    (h : checkRowsEq θ P A (x.rowComp (C.idemMatrix 1)) (fun _ => x) = true) (a : ι) (b : T.ι) :
    x.leftEntry θ P (e a) (t b) * leftIdem T b = x.leftEntry θ P (e a) (t b) := by
  classical
  have := congrFun₂ (leftMatrix_mul_eq_of_checkRowsEq (e' := t) he hT.numbering hx h) a b
  rwa [hT.leftMatrix_idemMatrix, Matrix.mul_diagonal] at this

/-- A matrix from a given complex absorbs the idempotents, if the comparison of rows says so. -/
lemma leftIdem_mul_leftEntry_of_checkRowsEq (hT : IsGivenBy T C t)
    (h : checkRowsEq θ P C.summands (RawMatrix.rowComp (C.idemMatrix 1) x) (fun _ => x) = true)
    (b : T.ι) (a : ι') :
    leftIdem T b * x.leftEntry θ P (t b) (e' a) = x.leftEntry θ P (t b) (e' a) := by
  classical
  have := congrFun₂ (leftMatrix_mul_eq_of_checkRowsEq (e := t) (e' := e') hT.numbering.lt
    hT.numbering (fun _ => RawCertificate.tgt_lt_of_mem_idemMatrix) h) b a
  rwa [hT.leftMatrix_idemMatrix, Matrix.diagonal_mul] at this

end IsGivenBy

/-- The test that a raw matrix is a chain map between the complexes of two raw certificates: the
sources, the targets and the degrees of the components, both idempotents, and the differentials. -/
def checkIsChainMap (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (CL CR : RawCertificate S V n)
    (x : RawMatrix S V n) : Bool :=
  x.all (isMapEntry 0 CL.summands CR.summands) &&
    (checkRowsEq θ P CL.summands (RawMatrix.rowComp (CL.idemMatrix 1) x) (fun _ => x) &&
    (checkRowsEq θ P CL.summands (x.rowComp (CR.idemMatrix 1)) (fun _ => x) &&
    checkRowsEq θ P CL.summands (x.rowComp CR.components) (RawMatrix.rowComp CL.components x)))

/-- **Soundness of the test of a chain map.** -/
theorem RawMatrix.isChainMap_of_check {L R : IdempotentSumComplex (KLRWCat θ P)}
    {CL CR : RawCertificate S V n} {eL : L.ι → ℕ} {eR : R.ι → ℕ} (hL : IsGivenBy L CL eL)
    (hR : IsGivenBy R CR eR) (hCL : CL.checkShape = true)
    (h : checkIsChainMap θ P CL CR x = true) : x.IsChainMap L R eL eR := by
  simp only [checkIsChainMap, Bool.and_eq_true, List.all_eq_true] at h
  have hx (u) (hu : u ∈ x) := (src_lt_and_tgt_lt_of_isMapEntry (h.1 u hu)).2
  refine ⟨hL.leftIdem_mul_leftEntry_of_checkRowsEq h.2.1,
    hR.leftEntry_mul_leftIdem_of_checkRowsEq hL.numbering.lt hx h.2.2.1, fun a b => ?_⟩
  simp only [hL.leftComponent_eq, hR.leftComponent_eq]
  exact congrFun₂ (leftMatrix_mul_eq_mul_of_checkRowsEq hL.numbering.lt hR.numbering hL.numbering
    hx (fun _ hu => (src_lt_and_tgt_lt_of_isMapEntry (CL.isMapEntry_of_checkShape hCL hu)).2)
    h.2.2.2) a b

end Rows

end Certificate

end KLRW
