/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ConeResolution

/-!
# Filling in the components of a cone

Let `T` be an `IdempotentSumComplex` in the KLRW category with a rank function. Suppose that two
adjacent intervals `s = [lo, mid)` and `t = [mid, hi)` are resolutions (`IsResolutionOn`) that start
in the degrees `k` and `k + 1`, and that `T` has no components from `t` to `s`. Suppose moreover
that a matrix `m` of components from the summands of `t` of degree `k + 1` to the summands of `s` of
degree `k` is given (`IsLowestComponentMatrix`), and that it maps the boundaries of `t` to
boundaries of `s`. Then `m` extends to a chain map from `t` to `s`, by the usual lifting argument.
The complex with this chain map as additional components is the cone. By the cone lemma, it is again
a resolution, if `m` is injective on the homology of the lowest degree.

The summands, their objects, degrees and idempotents stay fixed and only the differential changes.
Differentials are described by their matrices of left components (`IsLeftDifferential`). The product
of a tuple `x` with a matrix `m`, with the entries `∑ a, x a * m a b`, is the linear combination of
the rows of `m` with coefficients `x`, `Fintype.linearCombination A m x`.

## Main definitions

* `KLRW.IsLeftDifferential`: a matrix of elements of `A` is the matrix of left components of a
  differential on the summands of `T`.
* `KLRW.withLeftComponents`: the complex with the summands of `T` and the given left components.
* `KLRW.IsLowestComponentMatrix`: the matrices of components of the lowest degree.
* `KLRW.IsConeLift`: the matrices that extend `m` to a chain map up to a given degree.

## Main statements

* `KLRW.isResolutionOn_withLeftComponents_iff`: `IsResolutionOn` only depends on the components
  inside the interval.
* `KLRW.exists_isConeLift`: the lift.
* `KLRW.exists_isLeftDifferential`: the complex with the lifted components.
* `KLRW.exists_isResolutionOn_cone`: the cone exists and is a resolution.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P))

/-! ### Changing the differential -/

/-- The matrix `c` of elements of `A` is the matrix of left components of a differential on the
summands of `T`: its entries are morphisms between the objects of the summands that lower the degree
by one and are compatible with the idempotents, and its square is zero. -/
structure IsLeftDifferential (c : T.ι → T.ι → KLRWAlg θ P) : Prop where
  /-- The entry at `(a, b)` is a morphism from the object of `b` to the object of `a`. -/
  mem : ∀ a b, c a b ∈ klrwHom θ (T.obj b).toKLRWObject (T.obj a).toKLRWObject
  /-- The differential lowers the degree by one. -/
  eq_zero : ∀ a b, T.deg a ≠ T.deg b + 1 → c a b = 0
  /-- The entries are compatible with the idempotents of the rows. -/
  idem_mul : ∀ a b, leftIdem T a * c a b = c a b
  /-- The entries are compatible with the idempotents of the columns. -/
  mul_idem : ∀ a b, c a b * leftIdem T b = c a b
  /-- The square of the matrix is zero. -/
  sum_mul : ∀ a b, ∑ i, c a i * c i b = 0

/-- The left components of `T` are the left components of a differential. -/
lemma isLeftDifferential_leftComponent : IsLeftDifferential T (leftComponent T) where
  mem := leftComponent_mem_klrwHom T
  eq_zero _ _ h := leftComponent_eq_zero T h
  idem_mul := leftIdem_mul_leftComponent T
  mul_idem := leftComponent_mul_leftIdem T
  sum_mul := sum_leftComponent_mul_leftComponent T

/-- The complex with the summands of `T` (the same objects, degrees and idempotents) and the
differential with left components `c`. The component from `a` to `b` is the reflection of
`c a b`. -/
@[reducible]
noncomputable def withLeftComponents (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c) :
    IdempotentSumComplex (KLRWCat θ P) where
  ι := T.ι
  deg := T.deg
  obj := T.obj
  idem := T.idem
  idem_idem := T.idem_idem
  d a b := ⟨(KLRWAlg.flip θ (c a b)).unop, KLRWAlg.unop_flip_mem_klrwHom θ (hc.mem a b)⟩
  d_eq_zero a b h := KLRWCat.hom_ext <| by
    simp only [hc.eq_zero a b h, map_zero, MulOpposite.unop_zero, KLRWCat.zero_val]
  idem_comp_d a b := KLRWCat.hom_ext <| by
    have h := congrArg (fun x => (KLRWAlg.flip θ x).unop) (hc.idem_mul a b)
    simp only [unop_flip_mul, leftIdem, KLRWAlg.unop_flip_unop_flip] at h
    exact h
  d_comp_idem a b := KLRWCat.hom_ext <| by
    have h := congrArg (fun x => (KLRWAlg.flip θ x).unop) (hc.mul_idem a b)
    simp only [unop_flip_mul, leftIdem, KLRWAlg.unop_flip_unop_flip] at h
    exact h
  sum_d_comp_d a b := KLRWCat.hom_ext <| by
    simp only [KLRWCat.sum_val, KLRWCat.comp_val, ← unop_flip_mul, ← Finset.unop_sum, ← map_sum,
      hc.sum_mul, map_zero, MulOpposite.unop_zero, KLRWCat.zero_val]

variable {T} {c : T.ι → T.ι → KLRWAlg θ P} (hc : IsLeftDifferential T c)

@[simp]
lemma leftComponent_withLeftComponents (a b : T.ι) :
    leftComponent (withLeftComponents T c hc) a b = c a b :=
  KLRWAlg.unop_flip_unop_flip θ (c a b)

@[simp]
lemma leftIdem_withLeftComponents (a : T.ι) :
    leftIdem (withLeftComponents T c hc) a = leftIdem T a := rfl

variable {rank : T.ι → ℕ} {lo mid hi n k : ℕ} {x y : T.ι → KLRWAlg θ P}
variable {N Ns Nt : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}

/-- The terms of the subquotient complexes do not depend on the differential. -/
lemma leftModuleOn_withLeftComponents :
    leftModuleOn (withLeftComponents T c hc) rank lo hi n = leftModuleOn T rank lo hi n := rfl

/-- On the tuples of an interval, the differential of the interval only depends on the components
inside the interval. -/
lemma leftDOn_withLeftComponents
    (h : ∀ a b, lo ≤ rank a → rank a < hi → lo ≤ rank b → rank b < hi →
      c a b = leftComponent T a b)
    (hx : x ∈ leftModuleOn T rank lo hi n) :
    leftDOn (withLeftComponents T c hc) rank lo hi x = leftDOn T rank lo hi x := by
  refine sub_eq_zero.1 (funext fun b => ?_)
  rw [leftDOn_apply, leftDOn_apply, ← map_sub]
  refine congrFun (rankProj_eq_zero fun b hb hb' => ?_) b
  rw [Pi.sub_apply, sub_eq_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : lo ≤ rank a ∧ rank a < hi
  · rw [leftComponent_withLeftComponents, h a b ha.1 ha.2 hb hb']
  · rw [apply_eq_zero_of_mem_leftModuleOn hx ha, zero_mul, zero_mul]

/-- **Dependence on the components.** Whether an interval is a resolution only depends on the
components inside the interval. -/
theorem isResolutionOn_withLeftComponents_iff
    (h : ∀ a b, lo ≤ rank a → rank a < hi → lo ≤ rank b → rank b < hi →
      c a b = leftComponent T a b) :
    IsResolutionOn (withLeftComponents T c hc) rank lo hi k N ↔
      IsResolutionOn T rank lo hi k N := by
  have hd {n x} (hx : x ∈ leftModuleOn T rank lo hi n) := leftDOn_withLeftComponents hc h hx
  refine ⟨fun H => ⟨H.le_deg, fun n hn x hx h0 => ?_, fun x hx => ?_⟩,
    fun H => ⟨H.le_deg, fun n hn x hx h0 => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨w, hw, hwx⟩ := H.exact n hn x hx ((hd hx).trans h0)
    exact ⟨w, hw, (hd hw).symm.trans hwx⟩
  · rw [← H.boundary x hx]
    exact exists_congr fun w => and_congr_right fun hw => by rw [hd hw]
  · obtain ⟨w, hw, hwx⟩ := H.exact n hn x hx ((hd hx).symm.trans h0)
    exact ⟨w, hw, (hd hw).trans hwx⟩
  · rw [← H.boundary x hx]
    exact exists_congr fun w => and_congr_right fun hw => by rw [hd hw]

/-! ### Products of tuples with matrices -/

/-- The product of a tuple with a matrix `m`, the linear combination of the rows of `m` with the
entries of the tuple as coefficients. -/
lemma linearCombination_apply_apply (m : T.ι → T.ι → KLRWAlg θ P) (x : T.ι → KLRWAlg θ P)
    (b : T.ι) : Fintype.linearCombination (KLRWAlg θ P) m x b = ∑ a, x a * m a b := by
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The differential of `T` is the product with the matrix of left components. -/
lemma leftD_eq_linearCombination :
    leftD T = Fintype.linearCombination (KLRWAlg θ P) (leftComponent T) :=
  LinearMap.ext fun x => funext fun b => (linearCombination_apply_apply _ x b).symm

variable {m F G : T.ι → T.ι → KLRWAlg θ P}

/-- The product with a matrix only depends on the rows at the nonzero entries of the tuple. -/
lemma linearCombination_congr (h : ∀ a, x a ≠ 0 → F a = G a) :
    Fintype.linearCombination (KLRWAlg θ P) F x = Fintype.linearCombination (KLRWAlg θ P) G x := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : x a = 0
  · rw [ha, zero_smul, zero_smul]
  · rw [h a ha]

/-- The product with a matrix is zero, if the rows at the nonzero entries of the tuple are. -/
lemma linearCombination_eq_zero (h : ∀ a, x a ≠ 0 → F a = 0) :
    Fintype.linearCombination (KLRWAlg θ P) F x = 0 := by
  rw [linearCombination_congr (G := 0) h, Fintype.linearCombination_apply]
  exact Finset.sum_eq_zero fun a _ => smul_zero _

/-- The product with a matrix is in a submodule, if the rows at the nonzero entries of the tuple
are. -/
lemma linearCombination_mem (h : ∀ a, x a ≠ 0 → F a ∈ N) :
    Fintype.linearCombination (KLRWAlg θ P) F x ∈ N := by
  rw [Fintype.linearCombination_apply]
  refine sum_mem fun a _ => ?_
  by_cases ha : x a = 0
  · rw [ha, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (h a ha)

/-- The row of the summand `a` in the matrix of left components is the differential of the tuple
with the single entry `ĝ_a` at `a`. -/
lemma leftD_single_leftIdem [DecidableEq T.ι] (a : T.ι) :
    leftD T (Pi.single a (leftIdem T a)) = leftComponent T a := by
  rw [leftD_eq_linearCombination, Fintype.linearCombination_apply_single]
  exact funext fun b => leftIdem_mul_leftComponent T a b

/-- The rows of the matrix of left components are cycles. -/
lemma leftD_leftComponent (a : T.ι) : leftD T (leftComponent T a) = 0 :=
  funext fun b => sum_leftComponent_mul_leftComponent T a b

/-- A tuple of degree `n` on the interval `[lo, hi)` vanishes at the summands that are not of degree
`n` in the interval. -/
lemma apply_eq_zero_of_mem_leftModuleOn_of_not_and (hx : x ∈ leftModuleOn T rank lo hi n) {a : T.ι}
    (ha : ¬((lo ≤ rank a ∧ rank a < hi) ∧ T.deg a = n)) : x a = 0 := by
  by_cases h : T.deg a = n
  · exact apply_eq_zero_of_mem_leftModuleOn hx fun h' => ha ⟨h', h⟩
  · exact eq_zero_of_mem_leftModule hx.1 h

lemma deg_eq_of_leftComponent_ne_zero {a b : T.ι} (h : leftComponent T a b ≠ 0) :
    T.deg a = T.deg b + 1 :=
  not_not.1 fun h' => h (leftComponent_eq_zero T h')

/-! ### Lifting the lowest components -/

variable (T rank) in
/-- The matrix `m` consists of components of the lowest degree from the interval `[mid, hi)` to the
interval `[lo, mid)`: its entry at `(a, b)` is zero unless `a` is a summand of `[mid, hi)` of degree
`k + 1` and `b` a summand of `[lo, mid)` of degree `k`, and the entries are compatible with the
idempotents. -/
structure IsLowestComponentMatrix (lo mid hi k : ℕ) (m : T.ι → T.ι → KLRWAlg θ P) : Prop where
  /-- The support of the matrix. -/
  apply_eq_zero : ∀ a b, ¬((mid ≤ rank a ∧ rank a < hi ∧ T.deg a = k + 1) ∧
    lo ≤ rank b ∧ rank b < mid ∧ T.deg b = k) → m a b = 0
  /-- The entries are compatible with the idempotents of the rows. -/
  idem_mul : ∀ a b, leftIdem T a * m a b = m a b
  /-- The entries are compatible with the idempotents of the columns. -/
  mul_idem : ∀ a b, m a b * leftIdem T b = m a b

variable (T rank) in
/-- The matrix `F` extends the matrix `m` of components of the lowest degree to a chain map from the
interval `[mid, hi)` to `[lo, mid)`, up to degree `n`: its entries are components of degree one from
`[mid, hi)` to `[lo, mid)`, and the rows of the summands of degree at most `n` satisfy the equation
of a chain map. The sign is the one for which the components of `T` and `F` together are a
differential. -/
structure IsConeLift (lo mid hi k : ℕ) (m F : T.ι → T.ι → KLRWAlg θ P) (n : ℕ) : Prop where
  /-- The support of the matrix. -/
  apply_eq_zero : ∀ a b, ¬((mid ≤ rank a ∧ rank a < hi) ∧ (lo ≤ rank b ∧ rank b < mid) ∧
    T.deg a = T.deg b + 1) → F a b = 0
  /-- The entries are compatible with the idempotents of the rows. -/
  idem_mul : ∀ a b, leftIdem T a * F a b = F a b
  /-- The entries are compatible with the idempotents of the columns. -/
  mul_idem : ∀ a b, F a b * leftIdem T b = F a b
  /-- The rows of degree at most `k + 1` are those of `m`. -/
  eq_lowest : ∀ a, T.deg a ≤ k + 1 → F a = m a
  /-- The equation of a chain map in the degrees at most `n`. -/
  leftDOn_eq : ∀ a, T.deg a ≤ n → leftDOn T rank lo mid (F a) =
    -Fintype.linearCombination (KLRWAlg θ P) F (leftComponent T a)

/-- Let `a` be a summand of degree `k + 2` of the interval `[mid, hi)` without components into
the complement of the interval. Then its row in the matrix of left components is a boundary of the
interval. -/
lemma IsResolutionOn.leftComponent_mem (ht : IsResolutionOn T rank mid hi (k + 1) Nt)
    {a : T.ι} (ha : mid ≤ rank a ∧ rank a < hi) (hdeg : T.deg a = k + 2)
    (h : ∀ b, ¬(mid ≤ rank b ∧ rank b < hi) → leftComponent T a b = 0) :
    leftComponent T a ∈ leftModuleOn T rank mid hi (k + 1) ∧ leftComponent T a ∈ Nt := by
  classical
  have hs := single_mem_leftModule (leftIdem_mul_leftIdem T a)
  rw [hdeg] at hs
  have hd : leftDOn T rank mid hi (Pi.single a (leftIdem T a)) = leftComponent T a := by
    rw [leftDOn_apply, leftD_single_leftIdem, rankProj_eq_self h]
  rw [← hd]
  refine ⟨leftDOn_mem_leftModuleOn hs, ht.leftDOn_mem ⟨hs, fun b hb => Pi.single_eq_of_ne ?_ _⟩⟩
  rintro rfl
  exact hb ha

/-- The matrix `m` is a chain map up to degree `k + 1`. -/
lemma IsLowestComponentMatrix.isConeLift (hm : IsLowestComponentMatrix T rank lo mid hi k m)
    (hs : ∀ a, lo ≤ rank a → rank a < mid → k ≤ T.deg a) :
    IsConeLift T rank lo mid hi k m m (k + 1) where
  apply_eq_zero a b h := hm.apply_eq_zero a b (by omega)
  idem_mul := hm.idem_mul
  mul_idem := hm.mul_idem
  eq_lowest _ _ := rfl
  leftDOn_eq a ha := by
    rw [linearCombination_eq_zero fun b hb => funext fun i => hm.apply_eq_zero b i ?_, neg_zero]
    · refine rankProj_eq_zero fun b hb hb' => Finset.sum_eq_zero fun i _ => ?_
      by_cases h : T.deg i = k
      · rw [leftComponent_eq_zero T (by have := hs b hb hb'; omega), mul_zero]
      · rw [hm.apply_eq_zero a i (by omega), zero_mul]
    · have := deg_eq_of_leftComponent_ne_zero hb
      omega

namespace IsConeLift

variable (hF : IsConeLift T rank lo mid hi k m F n)
include hF

/-- The row of a summand of degree `j + 1` is a tuple of degree `j` on `[lo, mid)`. -/
lemma mem_leftModuleOn {a : T.ι} {j : ℕ} (ha : T.deg a = j + 1) :
    F a ∈ leftModuleOn T rank lo mid j :=
  ⟨⟨hF.mul_idem a, fun b hb => hF.apply_eq_zero a b (by omega)⟩,
    fun b hb => hF.apply_eq_zero a b fun h => hb h.2.1⟩

/-- The rows outside `[mid, hi)` are zero. -/
lemma eq_zero {a : T.ι} (ha : ¬(mid ≤ rank a ∧ rank a < hi)) : F a = 0 :=
  funext fun b => hF.apply_eq_zero a b fun h => ha h.1

/-- The product of two entries of the matrix is zero, because the intervals `[lo, mid)` and
`[mid, hi)` are disjoint. -/
lemma apply_mul_apply (a i b : T.ι) : F a i * F i b = 0 := by
  by_cases hi : lo ≤ rank i ∧ rank i < mid
  · rw [hF.apply_eq_zero i b (by omega), mul_zero]
  · rw [hF.apply_eq_zero a i fun h => hi h.2.1, zero_mul]

/-- The equation of a chain map at a summand `b`, multiplied by the component from a summand `a` of
degree `n + 1` to `b`. -/
lemma leftDOn_leftComponent_smul {a : T.ι} (ha : T.deg a = n + 1) (b : T.ι) :
    leftDOn T rank lo mid (leftComponent T a b • F b) =
      -Fintype.linearCombination (KLRWAlg θ P) F (leftComponent T a b • leftComponent T b) := by
  by_cases hb : leftComponent T a b = 0
  · simp only [hb, zero_smul, map_zero, neg_zero]
  · have := deg_eq_of_leftComponent_ne_zero hb
    rw [map_smul, map_smul, hF.leftDOn_eq b (by omega), smul_neg]

/-- The right side of the equation of a chain map at a summand of degree `n + 1` is a cycle. -/
lemma leftDOn_linearCombination_eq_zero {a : T.ι} (ha : T.deg a = n + 1) :
    leftDOn T rank lo mid
      (Fintype.linearCombination (KLRWAlg θ P) F (leftComponent T a)) = 0 := by
  rw [Fintype.linearCombination_apply, map_sum,
    Finset.sum_congr rfl fun b _ => hF.leftDOn_leftComponent_smul ha b,
    Finset.sum_neg_distrib, ← map_sum, ← Fintype.linearCombination_apply,
    ← leftD_eq_linearCombination, leftD_leftComponent, map_zero, neg_zero]

/-- **One step of the lift.** At a summand `a` of `[mid, hi)` of degree `n + 1`, the equation of a
chain map has a solution. -/
lemma exists_leftDOn_eq (hn : k + 1 ≤ n)
    (hs : IsResolutionOn T rank lo mid k Ns) (ht : IsResolutionOn T rank mid hi (k + 1) Nt)
    (hm : ∀ y ∈ leftModuleOn T rank mid hi (k + 1), y ∈ Nt →
      Fintype.linearCombination (KLRWAlg θ P) m y ∈ Ns)
    {a : T.ι} (ha : mid ≤ rank a ∧ rank a < hi) (hdeg : T.deg a = n + 1)
    (h : ∀ b, ¬(mid ≤ rank b ∧ rank b < hi) → leftComponent T a b = 0) :
    ∃ w ∈ leftModuleOn T rank lo mid n, leftDOn T rank lo mid w =
      -Fintype.linearCombination (KLRWAlg θ P) F (leftComponent T a) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hdeg' : ∀ b, leftComponent T a b ≠ 0 → T.deg b = j + 1 := fun b hb => by
    have := deg_eq_of_leftComponent_ne_zero hb
    omega
  have hr := neg_mem (linearCombination_mem fun b hb => hF.mem_leftModuleOn (hdeg' b hb))
  obtain rfl | hj := eq_or_lt_of_le (Nat.le_of_succ_le_succ hn)
  · refine (hs.boundary _ hr).2 (neg_mem ?_)
    obtain ⟨h₁, h₂⟩ := ht.leftComponent_mem ha hdeg h
    rw [linearCombination_congr fun b hb => hF.eq_lowest b (hdeg' b hb).le]
    exact hm _ h₁ h₂
  · exact hs.exact j hj _ hr (by rw [map_neg, hF.leftDOn_linearCombination_eq_zero hdeg, neg_zero])

open Classical in
/-- Replacing the rows `a` of degree `n + 1` by `ĝ_a • w a`, where the `w a` solve the equation
of a chain map, extends the lift by one degree. -/
lemma succ (hn : k + 1 ≤ n) {w : T.ι → T.ι → KLRWAlg θ P}
    (hw : ∀ a, mid ≤ rank a ∧ rank a < hi → T.deg a = n + 1 → w a ∈ leftModuleOn T rank lo mid n ∧
      leftDOn T rank lo mid (w a) = -Fintype.linearCombination (KLRWAlg θ P) F (leftComponent T a))
    (h : ∀ a b, ¬(mid ≤ rank a ∧ rank a < hi) → mid ≤ rank b ∧ rank b < hi →
      leftComponent T a b = 0) :
    IsConeLift T rank lo mid hi k m (fun a =>
      if (mid ≤ rank a ∧ rank a < hi) ∧ T.deg a = n + 1 then leftIdem T a • w a else F a)
      (n + 1) where
  apply_eq_zero a b hab := by
    split_ifs with ha
    · rw [Pi.smul_apply, apply_eq_zero_of_mem_leftModuleOn_of_not_and (hw a ha.1 ha.2).1
        (by omega), smul_zero]
    · exact hF.apply_eq_zero a b hab
  idem_mul a b := by
    split_ifs
    · rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, leftIdem_mul_leftIdem]
    · exact hF.idem_mul a b
  mul_idem a b := by
    split_ifs with ha
    · rw [Pi.smul_apply, smul_eq_mul, mul_assoc, (hw a ha.1 ha.2).1.1.1 b]
    · exact hF.mul_idem a b
  eq_lowest a ha := (ite_eq_right (by omega)).trans (hF.eq_lowest a ha)
  leftDOn_eq a ha := by
    rw [linearCombination_congr (G := F) fun b hb => ite_eq_right fun hb' => by
      have := deg_eq_of_leftComponent_ne_zero hb
      omega]
    split_ifs with ha'
    · rw [map_smul, (hw a ha'.1 ha'.2).2, smul_neg, ← map_smul]
      exact congrArg (fun y => -Fintype.linearCombination (KLRWAlg θ P) F y)
        (funext fun b => leftIdem_mul_leftComponent T a b)
    · by_cases hat : mid ≤ rank a ∧ rank a < hi
      · exact hF.leftDOn_eq a (by omega)
      · rw [hF.eq_zero hat, map_zero, linearCombination_eq_zero, neg_zero]
        exact fun b hb => hF.eq_zero fun hb' => hb (h a b hat hb')

end IsConeLift

/-- **The lift.** Suppose that there are no components between `[mid, hi)` and its complement, that
`[lo, mid)` is a resolution in the degrees `≥ k` and `[mid, hi)` a resolution in the degrees
`≥ k + 1`, and that the matrix `m` of components of the lowest degree maps the boundaries of
`[mid, hi)` to boundaries of `[lo, mid)`. Then `m` extends to a chain map from `[mid, hi)` to
`[lo, mid)` up to every degree. -/
theorem exists_isConeLift (hs : IsResolutionOn T rank lo mid k Ns)
    (ht : IsResolutionOn T rank mid hi (k + 1) Nt)
    (hiso : ∀ a b, ¬((mid ≤ rank a ∧ rank a < hi) ↔ (mid ≤ rank b ∧ rank b < hi)) →
      leftComponent T a b = 0)
    (hm : IsLowestComponentMatrix T rank lo mid hi k m)
    (hmN : ∀ y ∈ leftModuleOn T rank mid hi (k + 1), y ∈ Nt →
      Fintype.linearCombination (KLRWAlg θ P) m y ∈ Ns)
    (hn : k + 1 ≤ n) : ∃ F, IsConeLift T rank lo mid hi k m F n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨m, hm.isConeLift hs.le_deg⟩
  | succ n hn ih =>
    obtain ⟨F, hF⟩ := ih
    choose! w hw using fun a ha hdeg => hF.exists_leftDOn_eq hn hs ht hmN (a := a) ha hdeg
      fun b hb => hiso a b (by tauto)
    exact ⟨_, hF.succ hn hw fun a b ha hb => hiso a b (by tauto)⟩

/-! ### The complex with the lifted components -/

/-- The differential of a tuple of the interval `[lo, hi)` is its differential in the interval, if
there are no components from the interval to its complement. -/
lemma leftDOn_eq_leftD_of_forall_eq_zero
    (h : ∀ a b, lo ≤ rank a ∧ rank a < hi → ¬(lo ≤ rank b ∧ rank b < hi) → leftComponent T a b = 0)
    (hx : ∀ a, ¬(lo ≤ rank a ∧ rank a < hi) → x a = 0) : leftDOn T rank lo hi x = leftD T x :=
  rankProj_eq_self fun b hb => Finset.sum_eq_zero fun a _ => by
    by_cases ha : lo ≤ rank a ∧ rank a < hi
    · rw [h a b ha hb, mul_zero]
    · rw [hx a ha, zero_mul]

/-- A chain map in all degrees, added to the components of `T`, gives a differential. -/
theorem IsConeLift.isLeftDifferential (hF : IsConeLift T rank lo mid hi k m F n)
    (hn : ∀ a, T.deg a ≤ n)
    (hiso : ∀ a b, lo ≤ rank a ∧ rank a < mid → ¬(lo ≤ rank b ∧ rank b < mid) →
      leftComponent T a b = 0) :
    IsLeftDifferential T (leftComponent T + F) where
  mem a b := add_mem (leftComponent_mem_klrwHom T a b) <| by
    rw [mem_klrwHom_iff, mul_assoc, mul_idemMorph_of_mul_leftIdem (hF.mul_idem a b),
      ← hF.idem_mul, ← mul_assoc, idemMorph_mul_of_mem _ (leftIdem_mem_klrwHom T a)]
  eq_zero a b h := by
    rw [Pi.add_apply, Pi.add_apply, leftComponent_eq_zero T h, zero_add]
    exact hF.apply_eq_zero a b fun h' => h h'.2.2
  idem_mul a b := by
    rw [Pi.add_apply, Pi.add_apply, mul_add, leftIdem_mul_leftComponent, hF.idem_mul]
  mul_idem a b := by
    rw [Pi.add_apply, Pi.add_apply, add_mul, leftComponent_mul_leftIdem, hF.mul_idem]
  sum_mul a b := by
    have h₁ := congrFun (hF.leftDOn_eq a (hn a)) b
    rw [leftDOn_eq_leftD_of_forall_eq_zero hiso fun i hi => hF.apply_eq_zero a i fun h =>
      hi h.2.1, leftD_apply, Pi.neg_apply, linearCombination_apply_apply] at h₁
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, h₁,
      hF.apply_mul_apply, sum_leftComponent_mul_leftComponent, add_zero, zero_add,
      neg_add_cancel]

/-- The vanishing components in the construction of the cone on `[lo, hi)`: those that raise the
rank, those between `[lo, hi)` and its complement, and those from `[mid, hi)` to `[lo, mid)`. -/
lemma IsTriangular.leftComponent_eq_zero_of_cone (hT : IsTriangular T rank)
    (hiso : ∀ a b, ¬((lo ≤ rank a ∧ rank a < hi) ↔ (lo ≤ rank b ∧ rank b < hi)) →
      leftComponent T a b = 0)
    (hts : ∀ a b, mid ≤ rank a → rank a < hi → lo ≤ rank b → rank b < mid →
      leftComponent T a b = 0)
    {a b : T.ι} (h : (mid ≤ rank a ∧ rank a < hi ∧ lo ≤ rank b ∧ rank b < mid) ∨
      rank a ≤ rank b ∨ ¬((lo ≤ rank a ∧ rank a < hi) ↔ (lo ≤ rank b ∧ rank b < hi))) :
    leftComponent T a b = 0 :=
  h.elim (fun h => hts a b h.1 h.2.1 h.2.2.1 h.2.2.2) (Or.rec (hT a b) (hiso a b))

/-- **Filling in the components.** Let the differential of `T` be triangular and `lo ≤ mid ≤ hi`.
Suppose that there are no components between `[lo, hi)` and its complement (`hiso`), and none from
`[mid, hi)` to `[lo, mid)` (`hts`), that `[lo, mid)` is a resolution in the degrees `≥ k` with
boundaries `Ns` and `[mid, hi)` one in the degrees `≥ k + 1` with boundaries `Nt`, and that the
matrix `m` of components of the lowest degree maps `Nt` into `Ns`. Then there is a triangular
differential with the components `m` in the lowest degree from `[mid, hi)` to `[lo, mid)`, that
agrees with the differential of `T` except for the components from `[mid, hi)` to `[lo, mid)`. -/
theorem exists_isLeftDifferential (hT : IsTriangular T rank) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (hiso : ∀ a b, ¬((lo ≤ rank a ∧ rank a < hi) ↔ (lo ≤ rank b ∧ rank b < hi)) →
      leftComponent T a b = 0)
    (hts : ∀ a b, mid ≤ rank a → rank a < hi → lo ≤ rank b → rank b < mid →
      leftComponent T a b = 0)
    (hs : IsResolutionOn T rank lo mid k Ns) (ht : IsResolutionOn T rank mid hi (k + 1) Nt)
    (hm : IsLowestComponentMatrix T rank lo mid hi k m)
    (hmN : ∀ y ∈ leftModuleOn T rank mid hi (k + 1), y ∈ Nt →
      Fintype.linearCombination (KLRWAlg θ P) m y ∈ Ns) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, ¬((mid ≤ rank a ∧ rank a < hi) ∧ lo ≤ rank b ∧ rank b < mid) →
        c a b = leftComponent T a b) ∧
      (∀ a b, mid ≤ rank a → rank a < hi → T.deg a = k + 1 → lo ≤ rank b → rank b < mid →
        c a b = m a b) ∧
      IsTriangular (withLeftComponents T c hc) rank := by
  obtain ⟨F, hF⟩ := exists_isConeLift (n := max (k + 1) (Finset.univ.sup T.deg)) hs ht
    (fun _ _ h => hT.leftComponent_eq_zero_of_cone hiso hts (by omega)) hm hmN (le_max_left _ _)
  refine ⟨_, hF.isLeftDifferential (fun a => (Finset.le_sup (Finset.mem_univ a)).trans
    (le_max_right _ _)) fun _ _ _ _ => hT.leftComponent_eq_zero_of_cone hiso hts (by omega),
    fun a b h => ?_,
    fun a b ha ha' hdeg hb hb' => ?_, fun a b h => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, hF.apply_eq_zero a b (by tauto), add_zero]
  · rw [Pi.add_apply, Pi.add_apply, hts a b ha ha' hb hb', zero_add, hF.eq_lowest a hdeg.le]
  · rw [leftComponent_withLeftComponents, Pi.add_apply, Pi.add_apply, hT a b h, zero_add,
      hF.apply_eq_zero a b (by omega)]

/-- On the tuples of degree `k + 1` of `[mid, hi)`, the differential into `[lo, mid)` is the product
with the matrix `m` of the components of the lowest degree. -/
lemma leftDOn_withLeftComponents_eq_linearCombination
    (hm : IsLowestComponentMatrix T rank lo mid hi k m)
    (hcm : ∀ a b, mid ≤ rank a → rank a < hi → T.deg a = k + 1 → lo ≤ rank b → rank b < mid →
      c a b = m a b)
    (hy : y ∈ leftModuleOn T rank mid hi (k + 1)) :
    leftDOn (withLeftComponents T c hc) rank lo mid y =
      Fintype.linearCombination (KLRWAlg θ P) m y := by
  ext b
  rw [leftDOn_apply, rankProj_apply, linearCombination_apply_apply]
  split_ifs with hb
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : (mid ≤ rank a ∧ rank a < hi) ∧ T.deg a = k + 1
    · rw [leftComponent_withLeftComponents, hcm a b ha.1.1 ha.1.2 ha.2 hb.1 hb.2]
    · rw [apply_eq_zero_of_mem_leftModuleOn_of_not_and hy ha, zero_mul, zero_mul]
  · refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [hm.apply_eq_zero a b (by omega), mul_zero]

/-- The image of the differential from `[mid, hi)` into `[lo, mid)` in the lowest degree is the
image of the matrix `m`. -/
lemma map_leftDOn_withLeftComponents (hm : IsLowestComponentMatrix T rank lo mid hi k m)
    (hcm : ∀ a b, mid ≤ rank a → rank a < hi → T.deg a = k + 1 → lo ≤ rank b → rank b < mid →
      c a b = m a b) :
    (leftModuleOn T rank mid hi (k + 1)).map
      (leftDOn (withLeftComponents T c hc) rank lo mid) =
    (leftModuleOn T rank mid hi (k + 1)).map (Fintype.linearCombination (KLRWAlg θ P) m) :=
  SetLike.coe_injective (Set.image_congr fun _ hy =>
    leftDOn_withLeftComponents_eq_linearCombination hc hm hcm hy)

/-- **The cone exists.** In the situation of `exists_isLeftDifferential`, suppose moreover that only
the tuples in `Nt` are mapped into `Ns` by the matrix `m`, that is, `m` is injective on the homology
of the lowest degree. Then, for the complex with the new components, the interval `[lo, hi)` is a
resolution in the degrees `≥ k`, with boundaries generated by `Ns` and the image of `m`. -/
theorem exists_isResolutionOn_cone (hT : IsTriangular T rank) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (hiso : ∀ a b, ¬((lo ≤ rank a ∧ rank a < hi) ↔ (lo ≤ rank b ∧ rank b < hi)) →
      leftComponent T a b = 0)
    (hts : ∀ a b, mid ≤ rank a → rank a < hi → lo ≤ rank b → rank b < mid →
      leftComponent T a b = 0)
    (hs : IsResolutionOn T rank lo mid k Ns) (ht : IsResolutionOn T rank mid hi (k + 1) Nt)
    (hm : IsLowestComponentMatrix T rank lo mid hi k m)
    (hmN : ∀ y ∈ leftModuleOn T rank mid hi (k + 1), y ∈ Nt →
      Fintype.linearCombination (KLRWAlg θ P) m y ∈ Ns)
    (hinj : ∀ y ∈ leftModuleOn T rank mid hi (k + 1),
      Fintype.linearCombination (KLRWAlg θ P) m y ∈ Ns → y ∈ Nt) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, ¬((mid ≤ rank a ∧ rank a < hi) ∧ lo ≤ rank b ∧ rank b < mid) →
        c a b = leftComponent T a b) ∧
      (∀ a b, mid ≤ rank a → rank a < hi → T.deg a = k + 1 → lo ≤ rank b → rank b < mid →
        c a b = m a b) ∧
      IsTriangular (withLeftComponents T c hc) rank ∧
      IsResolutionOn (withLeftComponents T c hc) rank lo hi k
        (Ns ⊔ (leftModuleOn T rank mid hi (k + 1)).map
          (Fintype.linearCombination (KLRWAlg θ P) m)) := by
  obtain ⟨c, hc, hcT, hcm, hT'⟩ := exists_isLeftDifferential hT h₁ h₂ hiso hts hs ht hm hmN
  have hd {y} (hy : y ∈ leftModuleOn T rank mid hi (k + 1)) :=
    leftDOn_withLeftComponents_eq_linearCombination hc hm hcm hy
  have hs' := (isResolutionOn_withLeftComponents_iff hc fun a b _ _ _ _ =>
    hcT a b (by omega)).2 hs
  have ht' := (isResolutionOn_withLeftComponents_iff hc fun a b _ _ _ _ =>
    hcT a b (by omega)).2 ht
  refine ⟨c, hc, hcT, hcm, hT', ?_⟩
  rw [← map_leftDOn_withLeftComponents hc hm hcm]
  exact IsResolutionOn.cone hT' h₁ h₂ hs' ht' fun y hy h => hinj y hy ((hd hy).symm ▸ h)

end KLRW
