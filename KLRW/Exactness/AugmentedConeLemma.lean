/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ConeResolution
public import Mathlib.Data.Matrix.Mul

/-! # The cone of two resolutions with augmentations

Let `T` be an `IdempotentSumComplex` in the KLRW category with algebra `A = KLRWAlg θ P`, and let
its differential be triangular for a rank function. The cone lemma `KLRW.IsResolutionOn.cone`
describes the boundaries of the cone of two blocks as a submodule of tuples. Here the boundaries of
both blocks are given by *augmentations*: right multiplications `x ↦ ∑ a, x a * u a` to `A`, for a
family `u` of elements, followed by the quotient map to `A / I` for a left ideal `I`.

Let the lower block have the augmentation `u` and the ideal `I`, and the upper block, which starts
one degree higher, the augmentation `u'` with values in `A e` and the ideal `I'`. If the components
between the blocks induce on the augmentations the right multiplication by an element `m`, and this
multiplication is injective from `A e / I'` to `A / I`, then both blocks together are a resolution
with the augmentation `u` and the ideal `I + A m`. In short, an exact sequence
`0 → A e / I' → A e₀ / I → A e₀ / (I + A m) → 0` and resolutions of its first two terms give a
resolution of the third one. This file uses no relations of the KLRW algebra.

## Main statements

* `KLRW.IsResolutionOn.cone_of_augmentation`: the cone lemma for resolutions with augmentations.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

/-- The product of a row, a matrix and a column, as an equation of sums. -/
lemma sum_sum_mul_mul {ι κ A : Type*} [Fintype ι] [Fintype κ] [Semiring A] (x : ι → A)
    (f : ι → κ → A) (u : κ → A) :
    ∑ b, (∑ a, x a * f a b) * u b = ∑ a, x a * ∑ b, f a b * u b :=
  (Matrix.dotProduct_mulVec x (Matrix.of f) u).symm

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo mid hi k : ℕ}
variable {u u' y : T.ι → KLRWAlg θ P} {I I' : Ideal (KLRWAlg θ P)} {e m : KLRWAlg θ P}

/-- An augmentation that is zero outside of an interval only sees the projection onto it. -/
lemma linearCombination_rankProj (hu : ∀ a, ¬(lo ≤ rank a ∧ rank a < mid) → u a = 0)
    (y : T.ι → KLRWAlg θ P) :
    Fintype.linearCombination (KLRWAlg θ P) u (rankProj rank lo mid y) =
      Fintype.linearCombination (KLRWAlg θ P) u y := by
  simp only [Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : lo ≤ rank a ∧ rank a < mid
  · rw [rankProj_apply_of_mem y h]
  · rw [hu a h, smul_zero, smul_zero]

/-- If the components from the summands of degree `k` in `[mid, hi)` to `[lo, mid)` induce the right
multiplication by `m` on the augmentations, up to the ideal `I`, then so does the differential from
`[mid, hi)` to `[lo, mid)` on the tuples of degree `k`. -/
lemma linearCombination_leftDOn_sub_mem (hu : ∀ a, ¬(lo ≤ rank a ∧ rank a < mid) → u a = 0)
    (hlead : ∀ a, mid ≤ rank a → rank a < hi → T.deg a = k →
      ∑ b, leftComponent T a b * u b - u' a * m ∈ I)
    (hy : y ∈ leftModuleOn T rank mid hi k) :
    Fintype.linearCombination (KLRWAlg θ P) u (leftDOn T rank lo mid y) -
      Fintype.linearCombination (KLRWAlg θ P) u' y * m ∈ I := by
  rw [leftDOn_apply, linearCombination_rankProj hu]
  simp only [Fintype.linearCombination_apply, leftD_apply, smul_eq_mul, sum_sum_mul_mul]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun a _ => ?_
  rw [mul_assoc, ← mul_sub]
  by_cases ha : (mid ≤ rank a ∧ rank a < hi) ∧ T.deg a = k
  · exact I.mul_mem_left _ (hlead a ha.1.1 ha.1.2 ha.2)
  · rw [apply_eq_zero_of_mem_leftModuleOn_of_not_and hy ha, zero_mul]
    exact zero_mem _

/-- If moreover the augmentation of `[mid, hi)` reaches `e` up to the ideal `I'`, and `e * m = m`,
then every multiple of `m` is the augmentation of the differential of a tuple of `[mid, hi)`, up to
the ideal `I`. -/
lemma exists_linearCombination_leftDOn_sub_mem
    (hu : ∀ a, ¬(lo ≤ rank a ∧ rank a < mid) → u a = 0) (hm : e * m = m)
    (hle : ∀ x ∈ I', x * m ∈ I)
    (hlead : ∀ a, mid ≤ rank a → rank a < hi → T.deg a = k →
      ∑ b, leftComponent T a b * u b - u' a * m ∈ I)
    (hsurj : ∃ y ∈ leftModuleOn T rank mid hi k, ∑ a, y a * u' a - e ∈ I') (z : KLRWAlg θ P) :
    ∃ y ∈ leftModuleOn T rank mid hi k,
      Fintype.linearCombination (KLRWAlg θ P) u (leftDOn T rank lo mid y) - z * m ∈ I := by
  obtain ⟨y, hy, h⟩ := hsurj
  refine ⟨z • y, Submodule.smul_mem _ _ hy, ?_⟩
  have h' := I.mul_mem_left z (add_mem (linearCombination_leftDOn_sub_mem hu hlead hy) (hle _ h))
  simp only [Fintype.linearCombination_apply _ u', smul_eq_mul] at h'
  rwa [sub_mul, hm, sub_add_sub_cancel, mul_sub, ← smul_eq_mul, ← map_smul, ← map_smul] at h'

/-- The boundaries of the cone in terms of the augmentation: they are the tuples whose augmentation
is in the left ideal generated by `I` and `m`. -/
lemma comap_sup_map_leftDOn_eq (hu : ∀ a, ¬(lo ≤ rank a ∧ rank a < mid) → u a = 0)
    (hm : e * m = m) (hle : ∀ x ∈ I', x * m ∈ I)
    (hlead : ∀ a, mid ≤ rank a → rank a < hi → T.deg a = k →
      ∑ b, leftComponent T a b * u b - u' a * m ∈ I)
    (hsurj : ∃ y ∈ leftModuleOn T rank mid hi k, ∑ a, y a * u' a - e ∈ I') :
    Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u) I ⊔
        (leftModuleOn T rank mid hi k).map (leftDOn T rank lo mid) =
      Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u) (I ⊔ Ideal.span {m}) := by
  refine le_antisymm (sup_le (Submodule.comap_mono le_sup_left) ?_) fun x hx => ?_
  · refine Submodule.map_le_iff_le_comap.2 fun y hy => ?_
    rw [Submodule.mem_comap, Submodule.mem_comap, ← sub_add_cancel (Fintype.linearCombination _ u _)
      (Fintype.linearCombination (KLRWAlg θ P) u' y * m)]
    exact Submodule.add_mem_sup (linearCombination_leftDOn_sub_mem hu hlead hy)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self m))
  · obtain ⟨c, hc, _, hz, h⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hx)
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    obtain ⟨y, hy, hyz⟩ := exists_linearCombination_leftDOn_sub_mem hu hm hle hlead hsurj z
    refine Submodule.mem_sup.2 ⟨x - leftDOn T rank lo mid y, ?_, _, Submodule.mem_map_of_mem hy,
      sub_add_cancel _ _⟩
    rw [Submodule.mem_comap, map_sub, ← h, add_sub_assoc, ← neg_sub]
    exact add_mem hc (neg_mem hyz)

/-- **The cone lemma for resolutions with augmentations.** Let the differential of `T` be triangular
and `lo ≤ mid ≤ hi`. Let the block `[lo, mid)` be a resolution in the degrees `≥ k` whose boundaries
are the tuples `x` with `∑ a, x a * u a ∈ I`, and the block `[mid, hi)` a resolution in the degrees
`≥ k + 1` whose boundaries are the tuples `y` with `∑ a, y a * u' a ∈ I'`. Suppose that the second
augmentation has values in `A e` and is surjective onto the classes of `A e` modulo `I'` (`hu'`,
`hsurj`), that the right multiplication by `m = e * m` is a well-defined and injective map from the
classes of `A e` modulo `I'` to `A / I` (`hle`, `hinj`), and that the components between the lowest
degrees induce this map (`hlead`). Then the block `[lo, hi)` is a resolution in the degrees `≥ k`
whose boundaries are the tuples `x` with `∑ a, x a * u a ∈ I + A m`. -/
theorem IsResolutionOn.cone_of_augmentation (hT : IsTriangular T rank) (h₁ : lo ≤ mid)
    (h₂ : mid ≤ hi)
    (hs : IsResolutionOn T rank lo mid k
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u) I))
    (ht : IsResolutionOn T rank mid hi (k + 1)
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u') I'))
    (hu : ∀ a, ¬(lo ≤ rank a ∧ rank a < mid) → u a = 0) (hu' : ∀ a, u' a * e = u' a)
    (hm : e * m = m) (hle : ∀ x ∈ I', x * m ∈ I) (hinj : ∀ x, x * e = x → x * m ∈ I → x ∈ I')
    (hlead : ∀ a, mid ≤ rank a → rank a < hi → T.deg a = k + 1 →
      ∑ b, leftComponent T a b * u b - u' a * m ∈ I)
    (hsurj : ∃ y ∈ leftModuleOn T rank mid hi (k + 1), ∑ a, y a * u' a - e ∈ I') :
    IsResolutionOn T rank lo hi k
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) u) (I ⊔ Ideal.span {m})) := by
  rw [← comap_sup_map_leftDOn_eq hu hm hle hlead hsurj]
  refine .cone hT h₁ h₂ hs ht fun y hy h => hinj _ ?_ ?_
  · simp only [Fintype.linearCombination_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, hu']
  · simpa only [sub_sub_cancel] using
      sub_mem (Submodule.mem_comap.1 h) (linearCombination_leftDOn_sub_mem hu hlead hy)

end KLRW
