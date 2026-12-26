/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.WeightedHomogeneous
public import KLRW.Grading.Basis
public import KLRW.Grading.TotalGrading

/-! # The total degree and the basis of normal diagrams

Let `A` be the KLRW algebra over a polynomial ring `k[x_i]`, with parameters that are homogeneous
for weights `w` of the generators (`KLRW/Grading/TotalGrading.lean`). This file describes the
components for the total degree in terms of the basis `KLRW.algBasis` of the normal diagrams, and
shows that they are compatible with the `q`-grading and with the filtration by the powers of the
ideal `I` of the variables.

The main result is that homogeneous elements have bounded order: if the variables have positive
degrees, an element of given `q`-degree and total degree is zero if it lies in `I ^ N • A` for a
large `N` that depends only on the two degrees. The reason is that only finitely many normal
diagrams have a given `q`-degree (`KLRW/Grading/Basis.lean`). The total degrees of these diagrams
are bounded below, so the total degrees of the coordinates are bounded above.

## Main statements

* `KLRW.mem_totalGrading_iff`: an element has total degree `m` if and only if its coordinate at each
  normal diagram `d` is weighted homogeneous of degree `m - deg d`.
* `KLRW.repr_proj_totalGrading`: the coordinates of the components for the total degree.
* `KLRW.proj_totalGrading_mem_grading`, `KLRW.proj_totalGrading_mem_smul_top`: the components for
  the total degree of an element of `q`-degree `n`, or of `I ^ N • A`, are of the same kind.
* `KLRW.exists_forall_eq_zero_of_mem_pow`: homogeneous elements have bounded order.
-/

public section

namespace KLRW

open MvPolynomial

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed}

/-! ## The coordinates of an element that has a total degree -/

variable {σ k : Type*} [CommRing k] [DecidableRel Γ.Adj] {v : σ → ℤ} {w : GeneratorWeights V}
  {θ : KLRWParams (MvPolynomial σ k) Γ}

attribute [local instance] weightedGradedAlgebra

omit [DecidableRel Γ.Adj] in
/-- An additive property holds for all elements of the KLRW algebra if it holds for the multiples
of normal diagrams by weighted homogeneous polynomials. -/
lemma smul_algBasis_induction (v : σ → ℤ) {p : KLRWAlg θ P → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (e : ℤ) (c : MvPolynomial σ k) (i : NormalIndex P),
      IsWeightedHomogeneous v c e → p (c • algBasis θ i)) (x : KLRWAlg θ P) : p x := by
  rw [← (algBasis θ).linearCombination_repr x]
  refine Finset.sum_induction _ p add zero fun i _ => ?_
  change p ((algBasis θ).repr x i • algBasis θ i)
  induction (algBasis θ).repr x i using DirectSum.Decomposition.inductionOn
    (weightedHomogeneousSubmodule k v) with
  | zero => exact (congrArg p (zero_smul (MvPolynomial σ k) _)).mpr zero
  | homogeneous c => exact smul _ _ i c.2
  | add c d hc hd => exact (congrArg p (add_smul c d _)).mpr (add _ _ hc hd)

/-- A multiple of a normal diagram by a homogeneous polynomial has a total degree. -/
lemma smul_algBasis_mem_totalGrading {e : ℤ} {c : MvPolynomial σ k}
    (hc : IsWeightedHomogeneous v c e) (i : NormalIndex P) :
    c • algBasis θ i ∈ KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P
      (e + w.wordDegree i.1.1 i.word) := by
  rw [algBasis_eq_wordMorph]
  exact KLRWAlg.smul_mem_totalGrading (ℛ := weightedHomogeneousSubmodule k v) hc
    (KLRWAlg.wordMorph_mem_totalGrading _ _)

section Proj

variable [GradedRing (KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P)]

/-- The components of a homogeneous multiple of a normal diagram. -/
lemma proj_totalGrading_smul_algBasis {e : ℤ} {c : MvPolynomial σ k}
    (hc : IsWeightedHomogeneous v c e) (m : ℤ) (i : NormalIndex P) :
    GradedRing.proj (KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P) m
        (c • algBasis θ i) =
      weightedHomogeneousComponent v (m - w.wordDegree i.1.1 i.word) c • algBasis θ i := by
  have hci := smul_algBasis_mem_totalGrading (θ := θ) (w := w) hc i
  rw [GradedRing.proj_apply, weightedHomogeneousComponent_of_mem hc]
  by_cases h : e + w.wordDegree i.1.1 i.word = m
  · rw [DirectSum.decompose_of_mem_same _ (h ▸ hci), ite_eq_left (by omega)]
  · rw [DirectSum.decompose_of_mem_ne _ hci h, ite_eq_right (by omega)]
    exact (zero_smul (MvPolynomial σ k) _).symm

/-- The coordinates of the component of total degree `m` of `x` are homogeneous components of the
coordinates of `x`. -/
theorem repr_proj_totalGrading (m : ℤ) (x : KLRWAlg θ P) (i : NormalIndex P) :
    (algBasis θ).repr
        (GradedRing.proj (KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P) m x) i =
      weightedHomogeneousComponent v (m - w.wordDegree i.1.1 i.word) ((algBasis θ).repr x i) := by
  refine smul_algBasis_induction (p := fun x => (algBasis θ).repr (GradedRing.proj _ m x) i =
    weightedHomogeneousComponent v _ ((algBasis θ).repr x i)) v
    ?_ (fun x y hx hy => ?_) (fun e c j hc => ?_) x
  · simp
  · simp only [map_add, Finsupp.add_apply, hx, hy]
  · rw [proj_totalGrading_smul_algBasis hc, map_smul, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.smul_apply]
    rcases eq_or_ne j i with rfl | hji
    · rw [Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    · rw [Finsupp.single_eq_of_ne hji.symm, smul_zero, smul_zero, map_zero]

/-- The components for the total degree of an element of `q`-degree `n` have `q`-degree `n`. -/
theorem proj_totalGrading_mem_grading {n : ℤ} {x : KLRWAlg θ P}
    (hx : x ∈ KLRWAlg.grading θ P n) (m : ℤ) :
    GradedRing.proj (KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P) m x ∈
      KLRWAlg.grading θ P n := by
  rw [← (algBasis θ).linearCombination_repr (GradedRing.proj _ m x),
    Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : strandGenSeqDegree i.1.1 (NormalIndex.word i) = n
  · refine Submodule.smul_mem _ _ (hi ▸ ?_)
    rw [algBasis_eq_wordMorph]
    exact KLRWAlg.wordMorph_mem_grading θ _ _
  · dsimp only
    rw [repr_proj_totalGrading, repr_eq_zero_of_mem_grading hx hi, map_zero]
    exact (zero_smul (MvPolynomial σ k) (algBasis θ i)).symm ▸ zero_mem _

/-- The components for the total degree of an element of `I ^ N • A` lie in `I ^ N • A`. -/
theorem proj_totalGrading_mem_smul_top {N : ℕ} {x : KLRWAlg θ P}
    (hx : x ∈ idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P))) (m : ℤ) :
    GradedRing.proj (KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P) m x ∈
      idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  rw [(algBasis θ).mem_ideal_smul_top_iff] at hx ⊢
  intro i
  rw [repr_proj_totalGrading, mem_pow_idealOfVars_iff']
  intro d hd
  rw [coeff_weightedHomogeneousComponent, (mem_pow_idealOfVars_iff' _ _).1 (hx i) d hd, ite_self]

end Proj

/-- The coordinates of an element of total degree `m` are weighted homogeneous. -/
theorem isWeightedHomogeneous_repr (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w)
    {m : ℤ} {x : KLRWAlg θ P}
    (hx : x ∈ KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P m)
    (i : NormalIndex P) :
    IsWeightedHomogeneous v ((algBasis θ).repr x i) (m - w.wordDegree i.1.1 i.word) := by
  let := KLRWAlg.totalGradedRing P hθ
  have h := repr_proj_totalGrading (v := v) (w := w) m x i
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hx] at h
  rw [h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- **The total degree in coordinates.** For homogeneous parameters, an element has total degree `m`
if and only if its coordinate at each normal diagram `d` is weighted homogeneous of degree
`m - deg d`. -/
theorem mem_totalGrading_iff (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w) {m : ℤ}
    {x : KLRWAlg θ P} :
    x ∈ KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P m ↔
      ∀ i : NormalIndex P,
        IsWeightedHomogeneous v ((algBasis θ).repr x i) (m - w.wordDegree i.1.1 i.word) := by
  refine ⟨isWeightedHomogeneous_repr hθ, fun h => ?_⟩
  rw [← (algBasis θ).linearCombination_repr x]
  refine sum_mem fun i _ => ?_
  have hi := smul_algBasis_mem_totalGrading (θ := θ) (w := w) (h i) i
  rwa [sub_add_cancel] at hi

/-- **Homogeneous elements have bounded order.** Let the variables have positive degrees, and let
the parameters be homogeneous. For all `n` and `m` there is an `N` such that an element of the KLRW
algebra of `q`-degree `n` and total degree `m` is zero if it lies in `I ^ N • A`, where `I` is the
ideal of the variables. -/
theorem exists_forall_eq_zero_of_mem_pow (hv : ∀ i, 0 < v i)
    (hθ : θ.IsHomogeneous (weightedHomogeneousSubmodule k v) w) (n m : ℤ) :
    ∃ N : ℕ, ∀ x ∈ KLRWAlg.grading θ P n,
      x ∈ KLRWAlg.totalGrading (weightedHomogeneousSubmodule k v) w θ P m →
      x ∈ idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) → x = 0 := by
  obtain ⟨B, hB⟩ := ((finite_setOf_strandGenSeqDegree_eq (P := P) n).image
    fun i => m - w.wordDegree i.1.1 i.word).bddAbove
  refine ⟨B.toNat + 1, fun x hn hm hx => (algBasis θ).ext_elem fun i : NormalIndex P => ?_⟩
  rw [map_zero, Finsupp.zero_apply]
  by_cases hi : strandGenSeqDegree i.1.1 i.word = n
  · refine (isWeightedHomogeneous_repr hθ hm i).eq_zero_of_mem_pow hv
      ((algBasis θ).mem_ideal_smul_top_iff.1 hx i) ?_
    have := hB (Set.mem_image_of_mem _ hi)
    omega
  · exact repr_eq_zero_of_mem_grading hn hi

end KLRW
