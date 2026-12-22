/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Certificate.GradedResolution
public import KLRW.Certificate.Rigidity
public import KLRW.Deformation.GradedEnd
public import KLRW.Grading.Hom
public import KLRW.Straightening.Completeness

/-! # Soundness of the check of rigidity

A raw certificate with a witness that passes `KLRW.Certificate.checkRigidity` is rigid
(`KLRW.IsRigid`), over a domain: `RawCertificate.isRigid_of_checkRigidity`.

## Main definitions

* `RawMatrix.interp θ P n x`: the matrix over the KLRW algebra of a raw matrix `x`.
* `tableMap θ X tbl`: the linear map of matrices with the table `tbl`, where `X` gives the objects
  of the summands.

## Main statements

* `mem_span_of_mem_graded`: an element of degree `d` of the span of homogeneous elements is in the
  span of those of degree `d`.
* `normalFormGens_mem_degreeWords`: **the enumeration is complete**. Every element of degree `d` of
  `KLRW.Straightening.normalFormBasis` is a word of `degreeWords`.
* `mem_span_degreeWords`: so the morphisms of degree `d` are spanned by the words of
  `degreeWords`.
* `interp_applyTable`: the raw computation `applyTable` is the linear map `tableMap`.
* `RawCertificate.idem_val_eq_idemMorph`: an idempotent that passes `checkIdemEqOne` is the
  identity.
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

/-! ## Homogeneous elements of a span -/

/-- An element of degree `d` that is a combination of homogeneous elements `v i` of degrees `e i`
is a combination of those of degree `d`. -/
theorem mem_span_of_mem_graded {ι κ R M : Type*} [DecidableEq ι] [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] {v : κ → M} {e : κ → ι}
    (hv : ∀ i, v i ∈ ℳ (e i)) {x : M} {d : ι} (hx : x ∈ ℳ d)
    (h : x ∈ Submodule.span R (Set.range v)) : x ∈ Submodule.span R (v '' {i | e i = d}) := by
  rw [← DirectSum.decompose_of_mem_same ℳ hx]
  clear hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    by_cases hi : e i = d
    · rw [DirectSum.decompose_of_mem_same ℳ (hi ▸ hv i)]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne ℳ (hv i) hi]
      exact zero_mem _
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul c y _ hy => simpa [DirectSum.decompose_smul, DirectSum.smul_apply] using
      Submodule.smul_mem _ c hy

/-- An element of a submodule is in the span of the elements of a basis of the submodule. -/
lemma _root_.Module.Basis.coe_mem_span_range {κ R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {N : Submodule R M} (b : Module.Basis κ R N) (x : N) :
    (x : M) ∈ Submodule.span R (Set.range fun i => (b i : M)) := by
  have h := Submodule.mem_map_of_mem (f := N.subtype) (b.mem_span x)
  rwa [Submodule.map_span, ← Set.range_comp] at h

/-! ## The enumeration of the words of a given degree -/

/-- The list that repeats each entry `p` of `ps` exactly `f p` times is one of the lists of
`dotLists`. -/
lemma flatMap_replicate_mem_dotLists (f : ℕ → ℕ) : ∀ ps : List ℕ,
    (ps.flatMap fun p => List.replicate (f p) p) ∈
      dotLists ps (ps.flatMap fun p => List.replicate (f p) p).length
  | [] => List.mem_singleton_self _
  | p :: ps => by
    simp only [dotLists, List.flatMap_cons, List.length_append, List.length_replicate,
      List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨f p, by omega, _, ?_, rfl⟩
    rw [Nat.add_sub_cancel_left]
    exact flatMap_replicate_mem_dotLists f ps

/-- Entries that are repeated `0` times can be left out. -/
lemma flatMap_replicate_filter {f : ℕ → ℕ} {q : ℕ → Bool} : ∀ {l : List ℕ},
    (∀ p ∈ l, q p = false → f p = 0) →
      ((l.filter q).flatMap fun p => List.replicate (f p) p) =
        l.flatMap fun p => List.replicate (f p) p
  | [], _ => rfl
  | p :: l, h => by
    have ih := flatMap_replicate_filter fun p' hp' => h p' (List.mem_cons_of_mem p hp')
    cases hq : q p
    · rw [List.filter_cons_of_neg (by simp [hq]), ih, List.flatMap_cons,
        h p List.mem_cons_self hq, List.replicate_zero, List.nil_append]
    · rw [List.filter_cons_of_pos hq, List.flatMap_cons, List.flatMap_cons, ih]

section Words

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

omit [Fintype V] in
/-- The degree of a word of crossings after dots. -/
lemma gensDegree_map_cross_append_map_dot [DecidableRel Γ.Adj] (st : List (StrandData V numRed))
    (u ds : List ℕ) : gensDegree P st (u.map .cross ++ ds.map .dot) =
      gensDegree P st (u.map .cross) + 2 * ds.length := by
  induction u with
  | nil =>
    induction ds with
    | nil => rfl
    | cons p ds ih =>
      simp only [List.map_nil, List.nil_append, gensDegree, List.map_cons, RawGen.degree,
        List.length_cons] at ih ⊢
      rw [ih]
      push_cast
      ring
  | cons k u ih =>
    simp only [List.map_cons, List.cons_append, gensDegree, ih, endState_append,
      endState_map_dot]
    ring

variable (X Y : KLRWObject P)

omit [Fintype V] in
/-- The composite of raw elements from `X` to `Y` and from `Y` to `Z` goes from `X` to `Z`. -/
lemma isFromTo_comp {S : Type*} [CommRing S] {X Y Z : List (StrandData V numRed)}
    {x y : RawElt S V numRed} (hx : RawElt.isFromTo X Y x = true)
    (hy : RawElt.isFromTo Y Z y = true) : RawElt.isFromTo X Z (x.comp y) = true := by
  simp only [RawElt.isFromTo, RawElt.comp, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_flatMap, List.mem_filterMap] at hx hy ⊢
  rintro _ ⟨t, ht, u, hu, h⟩
  split_ifs at h
  cases h
  refine ⟨(hx t ht).1, ?_⟩
  have h₁ : runGens t.2.src t.2.gens = some Y := (hx t ht).2
  have h₂ : runGens u.2.src u.2.gens = some Z := (hy u hu).2
  rw [RawWord.target?, runGens_append, h₁, Option.bind_some, ← (hy u hu).1, h₂]

/-- The word of an element of `normalFormBasis θ X Y` goes from `X` to `Y`. -/
lemma isFromTo_normalFormGens {S : Type*} [CommRing S] (X Y : KLRWObject P)
    (i : normalIndexSet Y X) : RawElt.isFromTo X.toList Y.toList
      [((1 : S), ⟨X.toList, normalFormGens i.1⟩)] = true := by
  have h := strandGenSeqEnd_normalWord_wordPerm_reverse Y X i.2.1 i.2.2.1 i.2.2.2.1
  rw [wordPerm_reverse] at h
  refine RawElt.isFromTo_singleton.2 ⟨rfl, (runGens_toList_eq_some_iff _ _ _).2 ⟨_,
    toOps?_append_of_eq (toOps?_map_cross _) (toOps?_map_dot _), ?_⟩⟩
  rw [strandGenSeqEnd_append, strandGenSeqEnd_map_dot, h.2]

/-- The crossings of an element of `normalFormBasis` are a word of `basisWords`. -/
lemma map_val_normalWord_inv_mem_basisWords
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet Y X) :
    (normalWord (wordPerm i.2)⁻¹).map (·.val) ∈ basisWords X.toList Y.toList := by
  have h := strandGenSeqEnd_normalWord_wordPerm_reverse Y X hi.1 hi.2.1 hi.2.2.1
  rw [wordPerm_reverse] at h
  exact (mem_basisWords_toList_iff X Y _).2 ⟨_, rfl, isNormalWord_normalWord _, h⟩

/-- An index of the basis has no dots at the red positions. -/
lemma dots_eq_zero_of_isRedAt {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hi : i ∈ normalIndexSet Y X) {p : ℕ} (hp : p ∈ (List.range P.numStrands).reverse)
    (hr : (!isRedAt X.toList p) = false) :
    (if h : p < P.numStrands then i.1 ⟨p, h⟩ else 0) = 0 := by
  have hlt : p < P.numStrands := by simpa using hp
  simp only [Bool.not_eq_false', isRedAt_toList _ _ hlt, decide_eq_true_eq] at hr
  simpa [hlt] using hi.2.2.2 ⟨p, hlt⟩ hr

/-- The dots of an element of `normalFormBasis` are one of the lists of `dotLists`. -/
lemma map_val_dots_mem_dotLists {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hi : i ∈ normalIndexSet Y X) {ds : List ℕ}
    (hds : ds = (((List.finRange P.numStrands).flatMap fun p =>
      List.replicate (i.1 p) p).reverse).map (·.val)) :
    ds ∈ dotLists (blackPositions X.toList).reverse ds.length := by
  let f : ℕ → ℕ := fun p => if h : p < P.numStrands then i.1 ⟨p, h⟩ else 0
  suffices he : ds = (blackPositions X.toList).reverse.flatMap fun p => List.replicate (f p) p by
    rw [he]
    exact flatMap_replicate_mem_dotLists f _
  rw [blackPositions, ← List.filter_reverse, KLRWObject.length_toList,
    flatMap_replicate_filter (f := f) fun p hp hr => dots_eq_zero_of_isRedAt X Y hi hp hr, hds,
    ← List.map_coe_finRange_eq_range, List.reverse_flatMap, List.map_flatMap,
    ← List.map_reverse, List.flatMap_map]
  simp [f]

/-- **The enumeration of the words of a given degree is complete.** Every element of
`normalFormBasis` is one of the words of its degree in `degreeWords`. -/
theorem normalFormGens_mem_degreeWords [DecidableRel Γ.Adj]
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet Y X) :
    normalFormGens i ∈
      degreeWords P X.toList Y.toList (gensDegree P X.toList (normalFormGens i)) := by
  refine List.mem_flatMap.2 ⟨_, map_val_normalWord_inv_mem_basisWords X Y hi, ?_⟩
  rw [normalFormGens, gensDegree_map_cross_append_map_dot, add_sub_cancel_left]
  dsimp only
  rw [ite_eq_left ⟨by positivity, by omega⟩, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.toNat_natCast]
  exact List.mem_map_of_mem (map_val_dots_mem_dotLists X Y hi rfl)

/-- An element of `normalFormBasis` is homogeneous, of the degree of its word. -/
lemma coe_normalFormBasis_mem_grading [DecidableRel Γ.Adj] {S : Type*} [CommRing S]
    (θ : KLRWParams S Γ) (i : normalIndexSet Y X) :
    (normalFormBasis θ X Y i : KLRWAlg θ P) ∈
      grading θ P (gensDegree P X.toList (normalFormGens i.1)) := by
  rw [← interp_normalFormGens]
  exact RawWord.interp_mem_grading θ ⟨X.toList, normalFormGens i.1⟩

/-- **The morphisms of degree `d` are spanned by the words of `degreeWords`.** -/
theorem mem_span_degreeWords [DecidableRel Γ.Adj] {S : Type*} [CommRing S] {θ : KLRWParams S Γ}
    {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ X Y) {d : ℤ} (hd : x ∈ grading θ P d) :
    x ∈ Submodule.span S ((fun i : normalIndexSet Y X => (normalFormBasis θ X Y i : KLRWAlg θ P)) ''
      {i | normalFormGens i.1 ∈ degreeWords P X.toList Y.toList d}) := by
  refine Submodule.span_mono (Set.image_mono fun i hi => ?_)
    (mem_span_of_mem_graded (grading θ P) (coe_normalFormBasis_mem_grading X Y θ) hd
      ((normalFormBasis θ X Y).coe_mem_span_range ⟨x, hx⟩))
  rw [Set.mem_ofPred_eq] at hi ⊢
  rw [← hi]
  exact normalFormGens_mem_degreeWords X Y i.2

end Words

/-! ## The matrix of a raw matrix -/

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing S]

section Interp

variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (n : ℕ)

/-- The matrix over the KLRW algebra of a raw matrix, with indices below `n`. Components with
other indices are ignored. -/
def RawMatrix.interp (x : RawMatrix S V numRed) : Matrix (Fin n) (Fin n) (KLRWAlg θ P) :=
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
    RawMatrix.interp θ P n (x.mul y) = RawMatrix.interp θ P n x * RawMatrix.interp θ P n y := by
  induction y with
  | nil => simp [RawMatrix.mul]
  | cons u y ih =>
    rw [interp_cons, mul_add, ← ih fun v hv => hy v (List.mem_cons_of_mem u hv), RawMatrix.mul,
      List.flatMap_cons, interp_append]
    congr 1
    clear ih
    induction x with
    | nil => simp
    | cons v x ih =>
      rw [interp_cons, add_mul, ← ih, interp_singleton_mul_interp_singleton θ P v u
        (hy u List.mem_cons_self), List.filter_cons]
      by_cases h : v.src = u.tgt
      · rw [ite_eq_left h, ite_eq_left (by simpa using h), List.map_cons, interp_cons]
      · rw [ite_eq_right h, ite_eq_right (by simpa using h), zero_add]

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

/-! ## The linear map of a table -/

section Table

variable (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed} {n : ℕ} (X : Fin n → KLRWObject P)

/-- The projection `x ↦ e_Y * x * e_X` of the KLRW algebra onto the morphisms from `X` to `Y`. -/
def homProj (X Y : KLRWObject P) : KLRWAlg θ P →ₗ[S] klrwHom θ X Y :=
  (LinearMap.mulLeft S (idemMorph θ Y) ∘ₗ LinearMap.mulRight S (idemMorph θ X)).rangeRestrict

variable {θ} in
/-- The projection onto the morphisms from `X` to `Y` fixes them. -/
lemma homProj_of_mem {X Y : KLRWObject P} {y : KLRWAlg θ P} (hy : y ∈ klrwHom θ X Y) :
    homProj θ X Y y = ⟨y, hy⟩ :=
  Subtype.ext ((mul_assoc _ _ _).symm.trans ((mem_klrwHom_iff y).1 hy))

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
local notation "ℂ(" k ")" => gradedEnd (grading θ P) (fun a => idemMorph θ (X a))
  (fun a : Fin cert.summands.length => RawSummand.hdeg cert.summands[Fin.val a])
  (RawCertificate.shift cert) k

local notation "𝔻" => RawMatrix.interp θ P cert.summands.length cert.components

include hX

omit [DecidableEq S] in
/-- A raw matrix whose components pass `checkDegreeZeroComponent` is a graded endomorphism of
homological degree `0`. -/
lemma interp_mem_gradedEnd_zero {x : RawMatrix S V numRed}
    (hx : x.all (checkDegreeZeroComponent P cert) = true) :
    RawMatrix.interp θ P cert.summands.length x ∈ ℂ(0) := by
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
    exact ⟨a, b', rfl, hb', isFromTo_comp hy h⟩
  · obtain ⟨a', b', ha', hb', h⟩ := exists_isFromTo_of_mem_components hX hc hv
    obtain rfl := Fin.ext (he.trans hb')
    exact ⟨a', b, ha', rfl, isFromTo_comp h hy⟩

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
  have hD : ∀ u ∈ cert.components, u.tgt < cert.summands.length := fun u hu =>
    tgt_lt_of_checkComponent (checkComponent_of_mem hc hu)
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
    (hx : x ∈ ℂ(1)) : F x = 0 := by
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
    (hx : x ∈ ℂ(1)) : w.defectMap θ X 𝔻 x = 0 := by
  simp only [checkRigidity, Bool.and_eq_true] at hw
  refine map_eq_zero_of_mem_gradedEnd (fun a b hab i hi => ?_) hx
  have h := List.all_eq_true.1 (List.all_eq_true.1 hw.2 a (List.mem_range.2 a.2)) b
    (List.mem_range.2 b.2)
  simp only [checkDefects, List.getElem?_eq_getElem a.2, List.getElem?_eq_getElem b.2, hab, ne_eq,
    not_true_eq_false, decide_false, Bool.false_or, List.all_eq_true] at h
  rw [← interp_defect hX hc hw.1.2, hX]
  refine RawMatrix.interp_eq_zero_of_isZero θ P (h _ ?_)
  rwa [RawCertificate.shift_apply, RawCertificate.shift_apply, hX, hX, hab] at hi

/-- **Rigidity, for the matrices of a certificate.** If the witness passes the check, the
matrices with idempotents the identities of the objects of the summands are rigid. -/
theorem isRigid_interp_of_checkRigidity [IsDomain S] (hc : checkComponents θ P cert = true)
    {w : RawRigidityWitness S V numRed} (hw : checkRigidity θ P cert w = true) :
    IsRigid (grading θ P) (fun a => idemMorph θ (X a))
      (fun a : Fin cert.summands.length => cert.summands[a.1].hdeg) cert.shift 𝔻 := by
  intro x hx hd
  have h := defectMap_eq_zero_of_mem_gradedEnd hX hc hw hx
  rw [w.defectMap_apply, hd, map_zero, sub_zero] at h
  simp only [checkRigidity, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hσ : tableMap θ X w.sigma x ∈ ℂ(0) := tableMap_mem θ X w.sigma
    (fun c _ hy => smul_mem_gradedEnd c hy)
    (fun e he => interp_mem_gradedEnd_zero hX (List.all_eq_true.1 hw.1.2 e he)) x
  have := (algBasis θ (P := P)).isTorsionFree
  refine ⟨_, hσ, sub_eq_zero.1 (Matrix.ext fun b a => ?_)⟩
  exact (smul_eq_zero.1 (congrFun (congrFun h b) a)).resolve_left hw.1.1.1

omit hX in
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

omit hX in
/-- The matrix of the differential of the complex of a checked certificate is the matrix of the
list of its components. -/
lemma RawCertificate.dMatrix_eq_interp (hc : cert.check θ P = true) :
    dMatrix (cert.toIdempotentSumComplexOfCheck θ P hc) = 𝔻 :=
  Matrix.ext fun b a => by
    change RawElt.interp θ P (cert.dElt a.1 b.1) = RawElt.interp θ P (RawMatrix.entry _ a.1 b.1)
    rw [dElt, outgoing, List.filter_filter, RawMatrix.entry]
    simp only [Bool.and_comm, Bool.decide_and]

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
  have hid : cert.summands.all (checkIdemEqOne θ P) = true := by
    simp only [checkRigidity, Bool.and_eq_true] at hw
    exact hw.1.1.2
  rw [cert.dMatrix_eq_interp hc, funext (cert.idem_val_eq_idemMorph hc hid)]
  exact isRigid_interp_of_checkRigidity
    (cert.toIdempotentSumComplexOfCheck_obj_toList θ P hc) (check_eq_true_iff.1 hc).2.1 hw

end Soundness

end KLRW.Certificate
