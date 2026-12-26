/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Basis.Enumeration
public import KLRW.ForMathlib.GradedBasis
public import KLRW.Grading.Basic

/-! # The `q`-degree and the basis of normal diagrams

The normal diagrams are a basis `KLRW.algBasis` of the KLRW algebra, over any commutative ring, and
every normal diagram is homogeneous for the `q`-grading. This file shows that finitely many of them
have a given `q`-degree: there are finitely many words of crossings, and a dot has the positive
degree `2`.

## Main definitions

* `KLRW.NormalIndex P`: the indices of the normal diagrams, for all pairs of objects.
* `KLRW.NormalIndex.word`: the word of a normal diagram.

## Main statements

* `KLRW.finite_setOf_strandGenSeqDegree_eq`: finitely many normal diagrams have a given
  `q`-degree.
* `KLRW.repr_eq_zero_of_mem_grading`: an element of `q`-degree `n` is a combination of the normal
  diagrams of `q`-degree `n`.
-/

public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed}

/-! ## The indices of the normal diagrams -/

variable (P) in
/-- The type of the indices of the normal diagrams, for all pairs of objects. -/
abbrev NormalIndex : Type _ :=
  Σ p : KLRWObject P × KLRWObject P, normalIndexSet p.1 p.2

/-- The word of a normal diagram: the dots after the crossings. -/
abbrev NormalIndex.word (i : NormalIndex P) : List (StrandGenOp P) :=
  dotsWord i.2.1.1 ++ i.2.1.2.map .cross

lemma algBasis_eq_wordMorph {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (i : NormalIndex P) :
    algBasis θ i = wordMorph θ i.1.1 i.word :=
  algBasis_apply θ i

/-- There are finitely many normal words. -/
lemma finite_setOf_isNormalWord (n : ℕ) : {v : List (Fin (n - 1)) | IsNormalWord n v}.Finite :=
  ((Straightening.normalWordsNat n).finite_toSet.preimage map_val_injective.injOn).subset
    fun v hv => (map_val_mem_normalWordsNat_iff le_rfl v).2 hv

/-! ## The `q`-degree -/

variable [DecidableRel Γ.Adj]

/-- A word of dots has twice its length as `q`-degree. -/
lemma strandGenSeqDegree_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    strandGenSeqDegree M (ds.map .dot) = 2 * ds.length := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    rw [List.map_cons, strandGenSeqDegree_cons, ih, StrandGenOp.degree_dot, List.length_cons]
    push_cast
    ring

/-- Putting the dots `y^a` after a word raises its `q`-degree by twice the number of dots. -/
lemma strandGenSeqDegree_dotsWord_append (X : KLRWObject P) (a : Fin P.numStrands → ℕ)
    (ops : List (StrandGenOp P)) :
    strandGenSeqDegree X (dotsWord a ++ ops) = 2 * ∑ p, a p + strandGenSeqDegree X ops := by
  rw [strandGenSeqDegree_append, dotsWord_eq_map, strandGenSeqDegree_map_dot, List.length_flatMap]
  simp [Fin.sum_univ_def]

/-- The normal diagrams of `q`-degree `n` have a bounded number of dots on each strand. -/
lemma exists_forall_le_of_strandGenSeqDegree_eq (n : ℤ) :
    ∃ K : ℕ, ∀ i : NormalIndex P, strandGenSeqDegree i.1.1 i.word = n → ∀ p, i.2.1.1 p ≤ K := by
  obtain ⟨K, hK⟩ := ((Set.finite_univ.prod (finite_setOf_isNormalWord P.numStrands)).image
    fun q : KLRWObject P × _ => n - strandGenSeqDegree q.1 (q.2.map .cross)).bddAbove
  refine ⟨K.toNat, fun i hi p => ?_⟩
  have h := hK (Set.mem_image_of_mem _ (Set.mk_mem_prod (Set.mem_univ i.1.1) i.2.2.1))
  have hp := Finset.single_le_sum (fun q _ => Nat.zero_le (i.2.1.1 q)) (Finset.mem_univ p)
  rw [NormalIndex.word, strandGenSeqDegree_dotsWord_append] at hi
  dsimp only at h
  omega

/-- Finitely many normal diagrams have a given `q`-degree. -/
theorem finite_setOf_strandGenSeqDegree_eq (n : ℤ) :
    {i : NormalIndex P | strandGenSeqDegree i.1.1 i.word = n}.Finite := by
  obtain ⟨K, hK⟩ := exists_forall_le_of_strandGenSeqDegree_eq (P := P) n
  have hinj : Function.Injective fun i : NormalIndex P => (i.1, i.2.1) := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk p) (Subtype.ext h)
  refine ((Set.finite_univ.prod ((Set.finite_Iic fun _ => K).prod
    (finite_setOf_isNormalWord P.numStrands))).preimage hinj.injOn).subset fun i hi => ?_
  exact ⟨Set.mem_univ _, hK i hi, i.2.2.1⟩

/-- An element of `q`-degree `n` is a combination of the normal diagrams of `q`-degree `n`: its
other coordinates are zero. -/
theorem repr_eq_zero_of_mem_grading {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {n : ℤ}
    {x : KLRWAlg θ P} (hx : x ∈ KLRWAlg.grading θ P n) {i : NormalIndex P}
    (hi : strandGenSeqDegree i.1.1 i.word ≠ n) : (algBasis θ).repr x i = 0 :=
  (algBasis θ).repr_eq_zero_of_mem_of_ne (KLRWAlg.grading θ P)
    (deg := fun i : NormalIndex P => strandGenSeqDegree i.1.1 i.word)
    (fun i => algBasis_eq_wordMorph θ i ▸ KLRWAlg.wordMorph_mem_grading θ _ _) hx hi

end KLRW
