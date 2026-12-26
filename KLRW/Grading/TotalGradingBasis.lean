/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Basis.Enumeration
public import KLRW.Grading.Basic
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
diagrams have a given `q`-degree: there are finitely many words of crossings, and a dot has the
positive degree `2`. The total degrees of these diagrams are bounded below, so the total degrees
of the coordinates are bounded above.

## Main statements

* `KLRW.finite_setOf_strandGenSeqDegree_eq`: finitely many normal diagrams have a given
  `q`-degree.
* `KLRW.repr_eq_zero_of_mem_grading`: an element of `q`-degree `n` is a combination of the normal
  diagrams of `q`-degree `n`.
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

section Degree

variable [DecidableRel Γ.Adj]

/-- The `q`-degree of a normal diagram: twice the number of dots, plus the degree of the word of
crossings. -/
lemma strandGenSeqDegree_dotsWord_append (X : KLRWObject P) (a : Fin P.numStrands → ℕ)
    (ops : List (StrandGenOp P)) :
    strandGenSeqDegree X (dotsWord a ++ ops) = 2 * ∑ p, a p + strandGenSeqDegree X ops := by
  have h (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
      strandGenSeqDegree M (ds.map .dot) = 2 * ds.length := by
    induction ds with
    | nil => rfl
    | cons p ds ih => simp [ih]; ring
  rw [strandGenSeqDegree_append, dotsWord_eq_map, h, List.length_flatMap]
  simp [Fin.sum_univ_def]

/-- The number of dots of a normal diagram of `q`-degree `n` is bounded. -/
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
    (hi : strandGenSeqDegree i.1.1 i.word ≠ n) : (algBasis θ).repr x i = 0 := by
  have h : (algBasis θ).coord i ∘ₗ GradedAlgebra.proj (KLRWAlg.grading θ P) n = 0 := by
    refine (algBasis θ).ext fun j : NormalIndex P => ?_
    have hj := KLRWAlg.wordMorph_mem_grading θ j.1.1 j.word
    rw [LinearMap.comp_apply, GradedAlgebra.proj_apply, algBasis_eq_wordMorph]
    by_cases hjn : strandGenSeqDegree j.1.1 j.word = n
    · rw [DirectSum.decompose_of_mem_same _ (hjn ▸ hj), ← algBasis_eq_wordMorph,
        Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.zero_apply]
      exact Finsupp.single_eq_of_ne fun h => hi (h ▸ hjn)
    · rw [DirectSum.decompose_of_mem_ne _ hj hjn, map_zero, LinearMap.zero_apply]
  have := LinearMap.congr_fun h x
  rwa [LinearMap.comp_apply, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same _ hx] at this

end Degree

/-! ## The coordinates of an element that has a total degree -/

section Total

variable {σ k : Type*} [CommRing k]

/-- A weighted homogeneous polynomial that lies in a power of the ideal of the variables which
exceeds its degree is zero, if the variables have positive degrees. -/
lemma eq_zero_of_isWeightedHomogeneous_of_mem_pow {v : σ → ℤ} (hv : ∀ i, 0 < v i)
    {p : MvPolynomial σ k} {e : ℤ} (hp : IsWeightedHomogeneous v p e) {N : ℕ}
    (hN : p ∈ idealOfVars σ k ^ N) (he : e < N) : p = 0 := by
  ext d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hd
  have h1 : N ≤ d.degree := not_lt.1 fun h => hd ((mem_pow_idealOfVars_iff' _ _).1 hN d h)
  have h2 : (d.degree : ℤ) ≤ Finsupp.weight v d := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => by simpa using le_mul_of_one_le_right (by simp) (hv i)
  have h3 := hp hd
  omega

variable [DecidableRel Γ.Adj] {v : σ → ℤ} {w : GeneratorWeights V}
  {θ : KLRWParams (MvPolynomial σ k) Γ}

omit [DecidableRel Γ.Adj] in
/-- An additive property holds for all elements of the KLRW algebra if it holds for the multiples
of normal diagrams by weighted homogeneous polynomials. -/
lemma smul_algBasis_induction (v : σ → ℤ) {p : KLRWAlg θ P → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (e : ℤ) (c : MvPolynomial σ k) (i : NormalIndex P),
      IsWeightedHomogeneous v c e → p (c • algBasis θ i)) (x : KLRWAlg θ P) : p x := by
  let := weightedGradedAlgebra k v
  rw [← (algBasis θ).linearCombination_repr x]
  refine Finset.sum_induction _ p add zero fun i _ => ?_
  change p ((algBasis θ).repr x i • algBasis θ i)
  induction (algBasis θ).repr x i using DirectSum.Decomposition.inductionOn
    (MvPolynomial.weightedHomogeneousSubmodule k v) with
  | zero => exact (congrArg p (zero_smul (MvPolynomial σ k) _)).mpr zero
  | homogeneous c => exact smul _ _ i c.2
  | add c d hc hd => exact (congrArg p (add_smul c d _)).mpr (add _ _ hc hd)

/-- A multiple of a normal diagram by a homogeneous polynomial has a total degree. -/
lemma smul_algBasis_mem_totalGrading {e : ℤ} {c : MvPolynomial σ k}
    (hc : IsWeightedHomogeneous v c e) (i : NormalIndex P) :
    c • algBasis θ i ∈ KLRWAlg.totalGrading v w θ P (e + w.wordDegree i.1.1 i.word) := by
  rw [algBasis_eq_wordMorph]
  exact KLRWAlg.smul_mem_totalGrading hc (KLRWAlg.wordMorph_mem_totalGrading _ _)

variable [GradedRing (KLRWAlg.totalGrading v w θ P)]

/-- The coordinates of the component of total degree `m` of `x` are homogeneous components of the
coordinates of `x`. -/
lemma repr_proj_totalGrading (m : ℤ) (x : KLRWAlg θ P) (i : NormalIndex P) :
    (algBasis θ).repr (GradedRing.proj (KLRWAlg.totalGrading v w θ P) m x) i =
      weightedHomogeneousComponent v (m - w.wordDegree i.1.1 i.word) ((algBasis θ).repr x i) := by
  refine smul_algBasis_induction (p := fun x => (algBasis θ).repr (GradedRing.proj _ m x) i =
    weightedHomogeneousComponent v _ ((algBasis θ).repr x i)) v
    ?_ (fun x y hx hy => ?_) (fun e c j hc => ?_) x
  · simp
  · simp only [map_add, Finsupp.add_apply, hx, hy]
  · have hcj := smul_algBasis_mem_totalGrading (θ := θ) (w := w) hc j
    have hr : (algBasis θ).repr (c • algBasis θ j) i = if j = i then c else 0 := by
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
    rw [GradedRing.proj_apply, hr]
    by_cases h : e + w.wordDegree j.1.1 j.word = m
    · rw [DirectSum.decompose_of_mem_same _ (h ▸ hcj), hr]
      split_ifs with hij
      · subst hij
        rw [weightedHomogeneousComponent_of_mem hc, ite_eq_left (by omega)]
      · rw [map_zero]
    · rw [DirectSum.decompose_of_mem_ne _ hcj h, map_zero, Finsupp.zero_apply]
      split_ifs with hij
      · subst hij
        rw [weightedHomogeneousComponent_of_mem hc, ite_eq_right (by omega)]
      · rw [map_zero]

/-- The components for the total degree of an element of `q`-degree `n` have `q`-degree `n`. -/
theorem proj_totalGrading_mem_grading {n : ℤ} {x : KLRWAlg θ P}
    (hx : x ∈ KLRWAlg.grading θ P n) (m : ℤ) :
    GradedRing.proj (KLRWAlg.totalGrading v w θ P) m x ∈ KLRWAlg.grading θ P n := by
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
    GradedRing.proj (KLRWAlg.totalGrading v w θ P) m x ∈
      idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  rw [(algBasis θ).mem_ideal_smul_top_iff] at hx ⊢
  intro i
  rw [repr_proj_totalGrading, mem_pow_idealOfVars_iff']
  intro d hd
  rw [coeff_weightedHomogeneousComponent, (mem_pow_idealOfVars_iff' _ _).1 (hx i) d hd, ite_self]

/-- The coordinates of an element of total degree `m` are weighted homogeneous. -/
theorem isWeightedHomogeneous_repr {m : ℤ} {x : KLRWAlg θ P}
    (hx : x ∈ KLRWAlg.totalGrading v w θ P m) (i : NormalIndex P) :
    IsWeightedHomogeneous v ((algBasis θ).repr x i) (m - w.wordDegree i.1.1 i.word) := by
  have h := repr_proj_totalGrading (v := v) (w := w) m x i
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hx] at h
  rw [h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- **Homogeneous elements have bounded order.** Let the variables have positive degrees. For all
`n` and `m` there is an `N` such that an element of the KLRW algebra of `q`-degree `n` and total
degree `m` is zero if it lies in `I ^ N • A`, where `I` is the ideal of the variables. -/
theorem exists_forall_eq_zero_of_mem_pow (hv : ∀ i, 0 < v i) (n m : ℤ) :
    ∃ N : ℕ, ∀ x ∈ KLRWAlg.grading θ P n, x ∈ KLRWAlg.totalGrading v w θ P m →
      x ∈ idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) → x = 0 := by
  obtain ⟨B, hB⟩ := ((finite_setOf_strandGenSeqDegree_eq (P := P) n).image
    fun i => m - w.wordDegree i.1.1 i.word).bddAbove
  refine ⟨B.toNat + 1, fun x hn hm hx => (algBasis θ).ext_elem fun i : NormalIndex P => ?_⟩
  rw [map_zero, Finsupp.zero_apply]
  by_cases hi : strandGenSeqDegree i.1.1 i.word = n
  · refine eq_zero_of_isWeightedHomogeneous_of_mem_pow hv (isWeightedHomogeneous_repr hm i)
      ((algBasis θ).mem_ideal_smul_top_iff.1 hx i) ?_
    have := hB (Set.mem_image_of_mem _ hi)
    omega
  · exact repr_eq_zero_of_mem_grading hn hi

end Total

end KLRW
