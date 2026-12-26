/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Basic
public import KLRW.Grading.TotalGrading

/-! # The `q`-grading as a total grading

The weights `GeneratorWeights.qWeights V` of the `q`-grading give every parameter the degree `0`.
This file compares the degrees for these weights with the `q`-degrees of `KLRW/Grading/Degree.lean`
and shows that, for coefficients of degree `0`, the total grading
(`KLRW/Grading/TotalGrading.lean`) is the `q`-grading (`KLRW/Grading/Basic.lean`).

On the free algebra the two degrees differ: a dot on a red strand has the `q`-degree `2`, but the
degree `0` for the weights. Such a dot is zero in the KLRW algebra, so the gradings of the algebra
agree. For the same reason the two theorems on the homogeneity of the relations are not literally
special cases of each other.

## Main statements

* `KLRW.GeneratorWeights.wordDegree_qWeights_map_cross`: the two degrees of a word of crossings
  agree.
* `KLRW.KLRWAlg.mem_totalGrading_qWeights_iff`: the total grading for the weights `qWeights` is the
  `q`-grading, if all coefficients have degree `0`.
-/

public section

namespace KLRW

open FreeAlgebra

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}

/-! ## The degrees -/

namespace GeneratorWeights

lemma crossDegree_qWeights (P : KLRWStructure Γ numRed) (a b : StrandData V numRed) :
    (qWeights V).crossDegree P a b = KLRW.crossDegree P a b := by
  rcases a with i | m <;> rcases b with j | m'
  · by_cases h : i = j <;> simp [crossDegree, KLRW.crossDegree, qWeights, h]
  all_goals simp [qWeights]

variable [Fintype V] {P : KLRWStructure Γ numRed}

/-- The two degrees of a word of crossings agree. -/
lemma wordDegree_qWeights_map_cross (M : KLRWObject P) (v : List (Fin (P.numStrands - 1))) :
    (qWeights V).wordDegree M (v.map .cross) = strandGenSeqDegree M (v.map .cross) := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    rw [List.map_cons, wordDegree_cons, strandGenSeqDegree_cons, ih, moveDegree_cross,
      crossDegree_qWeights, StrandGenOp.degree_cross]

end GeneratorWeights

/-! ## The gradings -/

namespace KLRWAlg

open GeneratorWeights

variable [Fintype V] {P : KLRWStructure Γ numRed} {S τ : Type*} [CommRing S] [SetLike τ S]
  {ℛ : ℤ → τ} {θ : KLRWParams S Γ}

/-- A generator has the same degree for the weights `qWeights` and for the `q`-grading, or it is a
dot on a red strand and zero in the KLRW algebra. -/
lemma generatorDegree_qWeights_eq_or (g : StrandGenerator P) :
    (qWeights V).generatorDegree g = g.degree ∨ (klrwRel θ P).mk' (ι S g) = 0 := by
  obtain ⟨M, p | k | _⟩ := g
  · cases h : M.strandSeq p with
    | black i => exact .inl (congrArg (qWeights V).dotDegree h)
    | red m =>
      refine .inr (Eq.trans ?_ (wordMorph_dot_on_red θ (N := M) (p := p) (by rw [h]; rfl)))
      exact ((RingCon.eq _).2 (klrwRel_of_implicit (.idem_right M ⟨M, .dot p⟩ rfl))).symm
  · exact .inl (crossDegree_qWeights ..)
  · exact .inl rfl

/-- A product of generators has, in the KLRW algebra, the `q`-degree given by `qWeights`. -/
lemma mk'_prod_map_ι_mem_grading (l : List (StrandGenerator P)) :
    (klrwRel θ P).mk' (l.map (ι S)).prod ∈
      grading θ P (l.map (qWeights V).generatorDegree).sum := by
  induction l with
  | nil => exact SetLike.one_mem_graded (grading θ P)
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul]
    refine SetLike.mul_mem_graded ?_ ih
    rcases generatorDegree_qWeights_eq_or (θ := θ) g with h | h
    · exact h ▸ mk'_mem_grading (ι_mem_weightedHomogeneousSubmodule g)
    · exact h ▸ zero_mem _

/-- A product of generators has, in the KLRW algebra, the total degree given by the `q`-degrees of
the generators. -/
lemma mk'_prod_map_ι_mem_totalGrading [SetLike.GradedMonoid ℛ] (l : List (StrandGenerator P)) :
    (klrwRel θ P).mk' (l.map (ι S)).prod ∈
      totalGrading ℛ (qWeights V) θ P (l.map StrandGenerator.degree).sum := by
  induction l with
  | nil => exact SetLike.one_mem_graded (totalGrading ℛ (qWeights V) θ P)
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul]
    refine SetLike.mul_mem_graded ?_ ih
    rcases generatorDegree_qWeights_eq_or (θ := θ) g with h | h
    · exact h ▸ mk'_mem_totalGrading (ι_mem_totalHomogeneousFree g)
    · exact h ▸ zero_mem _

/-- **The `q`-grading is a total grading.** If all coefficients have degree `0`, the total grading
of the KLRW algebra for the weights `qWeights` is the `q`-grading. -/
theorem mem_totalGrading_qWeights_iff [SetLike.GradedMonoid ℛ] (h0 : ∀ c, c ∈ ℛ 0)
    (h : ∀ i ≠ 0, ∀ c ∈ ℛ i, c = 0) {n : ℤ} {a : KLRWAlg θ P} :
    a ∈ totalGrading ℛ (qWeights V) θ P n ↔ a ∈ grading θ P n := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, c, hc, l, rfl, rfl⟩ := hx
      rcases eq_or_ne i 0 with rfl | hi
      · rw [zero_add]
        exact Submodule.smul_mem _ c (mk'_prod_map_ι_mem_grading l)
      · rw [h i hi c hc, zero_smul, map_zero]
        exact zero_mem _
    | zero => exact map_zero (klrwRel θ P).mk' ▸ zero_mem _
    | add x y _ _ hx hy => exact map_add (klrwRel θ P).mk' x y ▸ add_mem hx hy
    | neg x _ hx => exact map_neg (klrwRel θ P).mk' x ▸ neg_mem hx
  · rintro ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl, rfl⟩ := hx
      exact mk'_prod_map_ι_mem_totalGrading l
    | zero => exact map_zero (klrwRel θ P).mk' ▸ zero_mem _
    | add x y _ _ hx hy => exact map_add (klrwRel θ P).mk' x y ▸ add_mem hx hy
    | smul c x _ hx => exact zero_add n ▸ smul_mem_totalGrading (h0 c) hx

end KLRWAlg

end KLRW
