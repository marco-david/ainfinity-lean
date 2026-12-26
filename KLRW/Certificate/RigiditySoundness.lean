/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Certificate.DegreeWordsCompleteness
public import KLRW.Certificate.GradedResolution
public import KLRW.Certificate.RawMatrixSoundness
public import KLRW.Certificate.Rigidity
public import KLRW.Deformation.GradedEnd
public import KLRW.Grading.Hom
public import KLRW.Straightening.Completeness

/-! # Soundness of the check of rigidity

A raw certificate with a witness that passes `KLRW.Certificate.checkRigidity` is rigid
(`KLRW.IsRigid`), over a domain: `RawCertificate.isRigid_of_checkRigidity`.

## Main definitions

* `tableMap θ X tbl`: the linear map of matrices with the table `tbl`, where `X` gives the objects
  of the summands.

## Main statements

* `interp_applyTable`: the raw computation `applyTable` is the linear map `tableMap`.
* `RawCertificate.isRigid_of_checkRigidity`: **soundness**.

## Proof

Let `c`, `σ` and `τ` be the scalar and the linear maps of the witness. The check says that
`c • x - c • (D * σ x - σ x * D) = τ (D * x + x * D)` for the matrices `x` with one non-zero entry
that is a word of `degreeWords`. Both sides are linear in `x`, and these matrices span the graded
endomorphisms of homological degree `-1`. If `D * x + x * D = 0`, then the multiple by `c` of
`x - (D * σ x - σ x * D)` is zero. The entries of this matrix are in the free modules `klrwHom`,
so it is zero, and `σ x` is a graded endomorphism of homological degree `0`.
-/

@[expose] public section

noncomputable section

namespace KLRW.Certificate

open KLRW.Straightening KLRWAlg

/-! ## Trivial idempotents -/

section Idem

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed} {k : Type*} [CommRing k] {cert : RawCertificate k V numRed}

/-- A certificate that passes the check of rigidity has trivial idempotents. -/
lemma all_checkIdemEqOne_of_checkRigidity [DecidableRel Γ.Adj] [DecidableEq k]
    {θ₀ : KLRWParams k Γ} {w : RawRigidityWitness k V numRed}
    (hw : checkRigidity θ₀ P cert w = true) :
    cert.summands.all (checkIdemEqOne θ₀ P) = true :=
  (checkRigidity_eq_true_iff.1 hw).2.1

end Idem

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S]

/-! ## The linear map of a table -/

section Table

variable (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed} {n : ℕ} (X : Fin n → KLRWObject P)

/-- The linear map of matrices over the KLRW algebra with the table `tbl`, for summands with the
objects `X a`. It sends the matrix with the only non-zero entry `normalFormBasis θ (X a) (X b) i`,
from `a` to `b`, to the value of the table on the word of `i`. -/
def tableMap (tbl : List (RawTableEntry S V numRed)) :
    Matrix (Fin n) (Fin n) (KLRWAlg θ P) →ₗ[S] Matrix (Fin n) (Fin n) (KLRWAlg θ P) :=
  ∑ a, ∑ b, (normalFormBasis θ (X a) (X b)).constr S
    (fun i => RawMatrix.interp θ P n (tableValue tbl a b (normalFormGens i.1))) ∘ₗ
      homProj θ (X a) (X b) ∘ₗ Matrix.entryLinearMap S (KLRWAlg θ P) b a

variable (tbl : List (RawTableEntry S V numRed))

/-- The value of `tableMap` on a basis element is the value of the table. -/
lemma tableMap_single (a b : Fin n) (i : normalIndexSet (X b) (X a)) :
    tableMap θ X tbl (Matrix.single b a (normalFormBasis θ (X a) (X b) i : KLRWAlg θ P)) =
      RawMatrix.interp θ P n (tableValue tbl a b (normalFormGens i.1)) := by
  simp only [tableMap, LinearMap.sum_apply, LinearMap.comp_apply, Matrix.entryLinearMap_apply]
  rw [Finset.sum_eq_single a (fun a' _ h => Finset.sum_eq_zero fun b' _ => ?_) (by simp),
    Finset.sum_eq_single b (fun b' _ h => ?_) (by simp), Matrix.single_apply_same,
    homProj_of_mem (normalFormBasis θ (X a) (X b) i).2, Module.Basis.constr_basis]
  · rw [Matrix.single_apply_of_row_ne h.symm, map_zero, map_zero]
  · rw [Matrix.single_apply_of_col_ne _ _ h.symm, map_zero, map_zero]

/-- The value of `tableMap` on a combination of words of the basis. -/
lemma tableMap_single_interp (a b : Fin n) {y : RawElt S V numRed}
    (hy : ∀ t ∈ y, t.2.src = (X a).toList ∧
      ∃ i ∈ normalIndexSet (X b) (X a), t.2.gens = normalFormGens i) :
    tableMap θ X tbl (Matrix.single b a (RawElt.interp θ P y)) =
      RawMatrix.interp θ P n
        (y.flatMap fun t => RawMatrix.smul t.1 (tableValue tbl a b t.2.gens)) := by
  induction y with
  | nil => simp
  | cons t y ih =>
    obtain ⟨hs, i, hi, hg⟩ := hy t List.mem_cons_self
    have ht : t.2.interp θ P = normalFormBasis θ (X a) (X b) ⟨i, hi⟩ := by
      rw [← interp_normalFormGens, ← hs, ← hg]
    rw [RawElt.interp_cons, Matrix.single_add, map_add, ih fun u hu => hy u (by simp [hu]),
      List.flatMap_cons, RawMatrix.interp_append, RawMatrix.interp_smul, ← Matrix.smul_single,
      map_smul, ht, tableMap_single, hg]

/-- **The raw computation of a table is its linear map.** -/
theorem interp_applyTable [DecidableEq S] [DecidableRel Γ.Adj] {x : RawMatrix S V numRed}
    (hx : ∀ u ∈ x, ∃ a b : Fin n, u.src = a ∧ u.tgt = b ∧
      RawElt.isFromTo (X a).toList (X b).toList u.elt = true) :
    RawMatrix.interp θ P n (applyTable θ P tbl x) =
      tableMap θ X tbl (RawMatrix.interp θ P n x) := by
  induction x with
  | nil => simp [applyTable]
  | cons u x ih =>
    obtain ⟨a, b, ha, hb, hu⟩ := hx u List.mem_cons_self
    obtain ⟨_, _, y⟩ := u
    dsimp only at ha hb hu
    subst ha hb
    rw [applyTable, List.flatMap_cons, RawMatrix.interp_append, RawMatrix.interp_cons, map_add,
      ← ih fun u hu => hx u (List.mem_cons_of_mem _ hu), RawMatrix.interp_singleton,
      ← interp_normalize θ y, tableMap_single_interp θ X tbl a b fun t ht =>
        exists_normalFormGens_eq_of_mem_normalize θ (X a) (X b) hu ht]
    rfl

/-- If the matrices of all values of a table are in an additive subgroup that is closed under
scalars, so are the values of its linear map. -/
lemma tableMap_mem {N : AddSubgroup (Matrix (Fin n) (Fin n) (KLRWAlg θ P))}
    (hN : ∀ (c : S), ∀ y ∈ N, c • y ∈ N) (h : ∀ e ∈ tbl, RawMatrix.interp θ P n e.value ∈ N)
    (x : Matrix (Fin n) (Fin n) (KLRWAlg θ P)) : tableMap θ X tbl x ∈ N := by
  simp only [tableMap, LinearMap.sum_apply, LinearMap.comp_apply, Module.Basis.constr_apply]
  refine sum_mem fun a _ => sum_mem fun b _ => AddSubmonoidClass.finsuppSum_mem _ _ _ fun i _ =>
    hN _ _ ?_
  rw [tableValue, RawMatrix.interp_flatMap]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  exact h e (List.mem_filter.1 he).1

end Table

/-! ## Soundness -/

section Defect

variable (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed} (w : RawRigidityWitness S V numRed)
variable {n : ℕ} (X : Fin n → KLRWObject P) (D : Matrix (Fin n) (Fin n) (KLRWAlg θ P))

/-- The difference of the two sides of the equation of a witness,
`c • (x - (D * σ x - σ x * D)) - τ (D * x + x * D)`, as a linear map in the matrix `x`. -/
def RawRigidityWitness.defectMap :
    Matrix (Fin n) (Fin n) (KLRWAlg θ P) →ₗ[S] Matrix (Fin n) (Fin n) (KLRWAlg θ P) :=
  w.scalar • (LinearMap.id - (LinearMap.mulLeft S D - LinearMap.mulRight S D) ∘ₗ
    tableMap θ X w.sigma) - tableMap θ X w.tau ∘ₗ (LinearMap.mulLeft S D + LinearMap.mulRight S D)

lemma RawRigidityWitness.defectMap_apply (x : Matrix (Fin n) (Fin n) (KLRWAlg θ P)) :
    w.defectMap θ X D x = w.scalar • (x - (D * tableMap θ X w.sigma x -
      tableMap θ X w.sigma x * D)) - tableMap θ X w.tau (D * x + x * D) :=
  rfl

end Defect

section Soundness

variable [DecidableRel Γ.Adj] {P : KLRWStructure Γ numRed} {cert : RawCertificate S V numRed}

omit [Fintype V] [CommRing S] in
/-- A component that passes `checkDegreeZeroComponent` is a component between summands of the same
homological degree, from state to state, and of the degree of a graded endomorphism. -/
lemma checkDegreeZeroComponent_spec {u : RawComponent S V numRed}
    (h : checkDegreeZeroComponent P cert u = true) :
    ∃ a b : Fin cert.summands.length, u.src = a ∧ u.tgt = b ∧
      cert.summands[a.1].hdeg = cert.summands[b.1].hdeg ∧
      RawElt.isFromTo cert.summands[a.1].state cert.summands[b.1].state u.elt = true ∧
      RawElt.isHomogeneous P (cert.summands[a.1].offset - cert.summands[b.1].offset) u.elt =
        true := by
  unfold checkDegreeZeroComponent at h
  split at h
  · rename_i s t hs ht
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, rfl, h.1.1, h.1.2, h.2⟩
  · simp at h

omit [Fintype V] [CommRing S] in
/-- The components of the values of a table whose values pass `checkDegreeZeroComponent` have
their targets among the summands. -/
lemma tgt_lt_of_mem_tableValue {tbl : List (RawTableEntry S V numRed)}
    (h : (tbl.all fun e => e.value.all (checkDegreeZeroComponent P cert)) = true) {a b : ℕ}
    {gens : List RawGen} {u : RawComponent S V numRed} (hu : u ∈ tableValue tbl a b gens) :
    u.tgt < cert.summands.length := by
  obtain ⟨e, he, hu⟩ := List.mem_flatMap.1 hu
  have h' := List.all_eq_true.1 h e (List.mem_filter.1 he).1
  obtain ⟨_, b', _, hb', _⟩ := checkDegreeZeroComponent_spec (List.all_eq_true.1 h' u hu)
  exact hb' ▸ b'.2

variable [DecidableEq S] {θ : KLRWParams S Γ}
variable {X : Fin cert.summands.length → KLRWObject P}
  (hX : ∀ a, (X a).toList = cert.summands[a.1].state)

/-- The graded endomorphisms of homological degree `-k` of the summands of the certificate, with
the identities of the objects `X a` as idempotents. -/
local notation "𝒞(" k ")" => gradedEnd (grading θ P) (fun a => idemMorph θ (X a))
  (fun a : Fin cert.summands.length => RawSummand.hdeg cert.summands[Fin.val a])
  (RawCertificate.shift cert) k

local notation "𝔻" => RawMatrix.interp θ P cert.summands.length cert.components

include hX

omit [DecidableEq S] in
/-- A raw matrix whose components pass `checkDegreeZeroComponent` is a graded endomorphism of
homological degree `0`. -/
lemma interp_mem_gradedEnd_zero {x : RawMatrix S V numRed}
    (hx : x.all (checkDegreeZeroComponent P cert) = true) :
    RawMatrix.interp θ P cert.summands.length x ∈ 𝒞(0) := by
  induction x with
  | nil => exact zero_mem _
  | cons u x ih =>
    rw [List.all_cons, Bool.and_eq_true] at hx
    rw [RawMatrix.interp_cons]
    refine add_mem ?_ (ih hx.2)
    obtain ⟨a, b, ha, hb, hdeg, hft, hhom⟩ := checkDegreeZeroComponent_spec hx.1
    obtain ⟨_, _, y⟩ := u
    dsimp only at ha hb hft hhom
    subst ha hb
    rw [← hX a, ← hX b] at hft
    have hy := RawElt.interp_mem_klrwHom θ hft
    rw [RawMatrix.interp_singleton]
    refine single_mem_gradedEnd hdeg (idemMorph_mul_of_mem _ hy) (mul_idemMorph_of_mem _ hy) ?_
    rw [RawCertificate.shift_apply, RawCertificate.shift_apply, hdeg, add_sub_add_left_eq_sub]
    exact RawElt.interp_mem_grading θ hhom

/-- The components of the differential go from state to state. -/
lemma exists_isFromTo_of_mem_components (hc : checkComponents θ P cert = true)
    {u : RawComponent S V numRed} (hu : u ∈ cert.components) :
    ∃ a b : Fin cert.summands.length, u.src = a ∧ u.tgt = b ∧
      RawElt.isFromTo (X a).toList (X b).toList u.elt = true := by
  have h := checkComponent_of_mem hc hu
  have ha := src_lt_of_checkComponent h
  have hb := tgt_lt_of_checkComponent h
  refine ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, rfl, ?_⟩
  rw [hX, hX]
  exact (checkComponent_spec h (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)).2.1

/-- The components of the products of the differential with a matrix with one entry from `a` to
`b` go from state to state. -/
lemma exists_isFromTo_of_mem_mul_append_mul (hc : checkComponents θ P cert = true)
    {a b : Fin cert.summands.length} {y : RawElt S V numRed}
    (hy : RawElt.isFromTo (X a).toList (X b).toList y = true) {u : RawComponent S V numRed}
    (hu : u ∈ RawMatrix.mul cert.components [⟨a, b, y⟩] ++
      RawMatrix.mul [⟨a, b, y⟩] cert.components) :
    ∃ a' b' : Fin cert.summands.length, u.src = a' ∧ u.tgt = b' ∧
      RawElt.isFromTo (X a').toList (X b').toList u.elt = true := by
  simp only [RawMatrix.mul, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_singleton, decide_eq_true_eq] at hu
  rcases hu with ⟨_, rfl, v, ⟨hv, he⟩, rfl⟩ | ⟨v, hv, _, ⟨rfl, he⟩, rfl⟩
  · obtain ⟨a', b', ha', hb', h⟩ := exists_isFromTo_of_mem_components hX hc hv
    obtain rfl := Fin.ext (ha'.symm.trans he)
    exact ⟨a, b', rfl, hb', RawElt.isFromTo_comp hy h⟩
  · obtain ⟨a', b', ha', hb', h⟩ := exists_isFromTo_of_mem_components hX hc hv
    obtain rfl := Fin.ext (he.trans hb')
    exact ⟨a', b, ha', rfl, RawElt.isFromTo_comp h hy⟩

omit hX [DecidableEq S] [DecidableRel Γ.Adj] in
/-- The raw matrix with one entry, a word of the basis, is the matrix with this element of the
basis as its only non-zero entry. -/
lemma interp_singleton_normalFormGens (a b : Fin cert.summands.length)
    (i : normalIndexSet (X b) (X a)) :
    RawMatrix.interp θ P cert.summands.length
        [⟨a, b, [(1, ⟨(X a).toList, normalFormGens i.1⟩)]⟩] =
      Matrix.single b a (normalFormBasis θ (X a) (X b) i : KLRWAlg θ P) := by
  rw [RawMatrix.interp_singleton, RawElt.interp_singleton, one_smul, interp_normalFormGens]

/-- The raw defect of a basis element is the value of the defect map. -/
lemma interp_defect (hc : checkComponents θ P cert = true) {w : RawRigidityWitness S V numRed}
    (hw : (w.sigma.all fun e => e.value.all (checkDegreeZeroComponent P cert)) = true)
    (a b : Fin cert.summands.length) (i : normalIndexSet (X b) (X a)) :
    RawMatrix.interp θ P cert.summands.length
        (w.defect θ P cert a b (X a).toList (normalFormGens i.1)) =
      w.defectMap θ X 𝔻 (Matrix.single b a (normalFormBasis θ (X a) (X b) i : KLRWAlg θ P)) := by
  have hE := interp_singleton_normalFormGens (θ := θ) (X := X) a b i
  have hD := fun u => tgt_lt_of_checkComponents hc (x := u)
  have hτ := interp_applyTable θ X w.tau fun u hu =>
    exists_isFromTo_of_mem_mul_append_mul hX hc (isFromTo_normalFormGens (S := S) (X a) (X b) i) hu
  rw [RawRigidityWitness.defect, RawMatrix.interp_append, RawMatrix.interp_append,
    RawMatrix.interp_append, RawMatrix.interp_smul, RawMatrix.interp_smul, RawMatrix.interp_smul,
    RawMatrix.interp_smul, hτ, RawMatrix.interp_append,
    RawMatrix.interp_mul _ _ _ fun _ => tgt_lt_of_mem_tableValue hw,
    RawMatrix.interp_mul _ _ _ hD, RawMatrix.interp_mul _ _ _ hD,
    RawMatrix.interp_mul _ _ _ (by simp), hE, w.defectMap_apply, tableMap_single]
  module

omit hX [DecidableEq S] in
/-- A linear map of matrices that vanishes on the matrices with one non-zero entry that is a word
of `degreeWords` vanishes on the graded endomorphisms of homological degree `-1`. -/
lemma map_eq_zero_of_mem_gradedEnd {M : Type*} [AddCommGroup M] [Module S M]
    {F : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P) →ₗ[S] M}
    (hF : ∀ a b : Fin cert.summands.length,
      cert.summands[a.1].hdeg = cert.summands[b.1].hdeg + 1 → ∀ i : normalIndexSet (X b) (X a),
        normalFormGens i.1 ∈
          degreeWords P (X a).toList (X b).toList (cert.shift a - cert.shift b) →
        F (Matrix.single b a (normalFormBasis θ (X a) (X b) i : KLRWAlg θ P)) = 0)
    {x : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P)}
    (hx : x ∈ 𝒞(1)) : F x = 0 := by
  rw [Matrix.matrix_eq_sum_single x, map_sum]
  refine Finset.sum_eq_zero fun b _ => (map_sum F _ _).trans (Finset.sum_eq_zero fun a _ => ?_)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hx b a
  by_cases h : cert.summands[a.1].hdeg = cert.summands[b.1].hdeg + 1
  · have hm : x b a ∈ klrwHom θ (X a) (X b) := (mem_klrwHom_iff _).2 (by rw [h₂, h₃])
    have hle := Submodule.span_le (p := (F ∘ₗ Matrix.singleLinearMap S b a).ker).2
      (Set.image_subset_iff.2 fun i hi => hF a b h i hi)
    exact hle (mem_span_degreeWords (X a) (X b) hm h₄)
  · rw [h₁ h, Matrix.single_zero, map_zero]

/-- **The equation of the witness holds on all graded endomorphisms of homological degree
`-1`.** -/
theorem defectMap_eq_zero_of_mem_gradedEnd (hc : checkComponents θ P cert = true)
    {w : RawRigidityWitness S V numRed} (hw : checkRigidity θ P cert w = true)
    {x : Matrix (Fin cert.summands.length) (Fin cert.summands.length) (KLRWAlg θ P)}
    (hx : x ∈ 𝒞(1)) : w.defectMap θ X 𝔻 x = 0 := by
  obtain ⟨-, -, hσ, hdef⟩ := checkRigidity_eq_true_iff.1 hw
  refine map_eq_zero_of_mem_gradedEnd (fun a b hab i hi => ?_) hx
  have h := hdef a a.2 b b.2
  simp only [checkDefects, List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem b.2, hab, ne_eq,
    not_true_eq_false, decide_false, Bool.false_or, List.all_eq_true] at h
  rw [← interp_defect hX hc hσ, hX]
  refine RawMatrix.interp_eq_zero_of_isZero θ P (h _ ?_)
  rwa [RawCertificate.shift_apply, RawCertificate.shift_apply, hX, hX, hab] at hi

/-- **Rigidity, for the matrices of a certificate.** If the witness passes the check, the
matrices with idempotents the identities of the objects of the summands are rigid. -/
theorem isRigid_interp_of_checkRigidity [IsDomain S] (hc : checkComponents θ P cert = true)
    {w : RawRigidityWitness S V numRed} (hw : checkRigidity θ P cert w = true) :
    IsRigid (grading θ P) (fun a => idemMorph θ (X a))
      (fun a : Fin cert.summands.length => cert.summands[a.1].hdeg) cert.shift 𝔻 := by
  intro x hx hd
  obtain ⟨hs, -, hw', -⟩ := checkRigidity_eq_true_iff.1 hw
  have h := defectMap_eq_zero_of_mem_gradedEnd hX hc hw hx
  rw [w.defectMap_apply, hd, map_zero, sub_zero] at h
  have hσ : tableMap θ X w.sigma x ∈ 𝒞(0) := tableMap_mem θ X w.sigma
    (fun c _ hy => smul_mem_gradedEnd c hy)
    (fun e he => interp_mem_gradedEnd_zero hX (List.all_eq_true.1 hw' e he)) x
  have := (algBasis θ (P := P)).isTorsionFree
  refine ⟨_, hσ, sub_eq_zero.1 (Matrix.ext fun b a => ?_)⟩
  exact (smul_eq_zero.1 (congrFun (congrFun h b) a)).resolve_left hs

omit hX in
/-- The matrix of the differential of the complex of a checked certificate is the matrix of the
list of its components. -/
lemma RawCertificate.dMatrix_eq_interp (hc : cert.check θ P = true) :
    dMatrix (cert.toIdempotentSumComplexOfCheck θ P hc) = 𝔻 :=
  Matrix.ext fun b a => congrArg (RawElt.interp θ P) (cert.dElt_eq_entry a.1 b.1)

omit hX in
/-- **Soundness of the check of rigidity.** Let `S` be a domain. If a checked certificate has a
witness that passes `checkRigidity`, its complex is rigid: every graded endomorphism of its
summands of homological degree `-1` that anticommutes with the differential `D` is of the form
`D * h - h * D` for a graded endomorphism `h` of homological degree `0`. -/
theorem RawCertificate.isRigid_of_checkRigidity [IsDomain S] (hc : cert.check θ P = true)
    (w : RawRigidityWitness S V numRed) (hw : checkRigidity θ P cert w = true) :
    IsRigid (grading θ P)
      (fun a => ((cert.toIdempotentSumComplexOfCheck θ P hc).idem a).val)
      (cert.toIdempotentSumComplexOfCheck θ P hc).deg cert.shift
      (dMatrix (cert.toIdempotentSumComplexOfCheck θ P hc)) := by
  rw [cert.dMatrix_eq_interp hc,
    funext (cert.idem_val_eq_idemMorph hc (all_checkIdemEqOne_of_checkRigidity hw))]
  exact isRigid_interp_of_checkRigidity
    (cert.toIdempotentSumComplexOfCheck_obj_toList θ P hc) (check_eq_true_iff.1 hc).2.1 hw

end Soundness

end KLRW.Certificate
