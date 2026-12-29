/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.LeftModule
public import KLRW.Minuscule.Presentation

/-! # The cup module of a minuscule state is concentrated in degree zero

Let `X` be a minuscule state and let the parameters be units. Modulo the two-sided ideal `A f A` of
the violated idempotent `f`, the space `e_X A` is spanned by the morphisms of far crossings
(`KLRW.KLRWObject.IsMinuscule.exists_sub_mem_span_violatedIdem`). Far crossings have degree `0`, and
the ideal is homogeneous. So every homogeneous element of `e_X A` of a degree other than `0` lies in
`A f A`.

## Main definitions

* `KLRW.IsCupModuleInDegreeZero θ X`: the homogeneous elements of `e_X A` of a degree other than `0`
  lie in `A f A`.

## Main statements

* `KLRW.farMorph_mem_grading`: the canonical morphisms of a far class have degree `0`.
* `KLRW.KLRWObject.IsMinuscule.isCupModuleInDegreeZero`: the vanishing in the degrees other than
  `0`.
-/

@[expose] public section

namespace KLRW

open KLRWAlg

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {X Y : KLRWObject P}

/-- A word of far crossings has degree `0`. -/
lemma KLRWObject.IsFarWord.strandGenSeqDegree_eq_zero {w : List (Fin (P.numStrands - 1))}
    (hw : Y.IsFarWord w) : strandGenSeqDegree Y (w.map .cross) = 0 := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    obtain ⟨hw, i, j, ⟨hi, hj⟩, hij, hadj⟩ := hw
    rw [List.map_cons, strandGenSeqDegree_cons, ih hw, StrandGenOp.degree_cross, hi, hj,
      crossDegree_black_black_of_not_adj _ hij hadj, add_zero]

/-- Let `I` be a homogeneous left ideal of a graded ring. If two homogeneous elements of different
degrees agree modulo `I`, they lie in `I`. -/
lemma mem_of_sub_mem_of_isHomogeneous {A σ : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℤ → σ} [GradedRing 𝒜] {I : Ideal A} (hI : I.IsHomogeneous 𝒜) {m n : ℤ} (hmn : m ≠ n)
    {x y : A} (hx : x ∈ 𝒜 n) (hy : y ∈ 𝒜 m) (h : x - y ∈ I) : x ∈ I := by
  have h' := hI n h
  rwa [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
    DirectSum.decompose_of_mem_same _ hx, DirectSum.decompose_of_mem_ne _ hy hmn, sub_zero] at h'

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-- The canonical morphisms of a far class have degree `0`. -/
lemma farMorph_mem_grading (X Y : KLRWObject P) : farMorph θ X Y ∈ grading θ P 0 := by
  by_cases h : X.IsFarReachable Y
  · obtain ⟨w, hw, rfl⟩ := h
    have hmem := wordMorph_mem_grading θ Y (w.map .cross)
    rwa [hw.strandGenSeqDegree_eq_zero, ← farMorph_eq_wordMorph θ hw rfl] at hmem
  · rw [farMorph_of_not_isFarReachable θ h]
    exact zero_mem _

/-- The cup module `A e_X / A f A e_X` is concentrated in degree `0`: every homogeneous element of
`e_X A` of a degree other than `0` lies in the two-sided ideal of the violated idempotent `f`. (By
the reflection of the algebra, this is the same as the condition for `A e_X`.) -/
def IsCupModuleInDegreeZero (θ : KLRWParams S Γ) (X : KLRWObject P) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ x ∈ grading θ P n, idemMorph θ X * x = x →
    x ∈ TwoSidedIdeal.span {violatedIdem θ P}

/-- **The cup module is concentrated in degree `0`.** Let `X` be a minuscule state and let the
parameters be units. A homogeneous element of `e_X A` of a degree other than `0` lies in the
two-sided ideal of the violated idempotent. -/
theorem KLRWObject.IsMinuscule.isCupModuleInDegreeZero (hX : X.IsMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    IsCupModuleInDegreeZero θ X := by
  intro n hn x hx hXx
  obtain ⟨u, hu, h⟩ := hX.exists_sub_mem_span_violatedIdem hr ht hu x
  have hu0 : u ∈ grading θ P 0 :=
    (Submodule.span_le (p := grading θ P 0)).2 (by
      rintro _ ⟨Y, rfl⟩
      exact farMorph_mem_grading X Y.1) hu
  rw [hXx] at h
  exact TwoSidedIdeal.mem_asIdeal.1 (mem_of_sub_mem_of_isHomogeneous
    (isHomogeneous_violatedIdeal θ P) hn.symm hx hu0 (TwoSidedIdeal.mem_asIdeal.2 h))

end KLRW
