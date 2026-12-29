/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.IntervalResolution
public import KLRW.Exactness.LeftChainMap

/-! # A block of a complex that is a retract of a resolution

Let `M` be an `IdempotentSumComplex` in the KLRW category with a rank function on its summands. The
summands with rank in an interval `[lo, hi)` form a subquotient complex
(`KLRW/Exactness/IntervalResolution.lean`), the *block*. Let `T` be a second complex, and suppose
that the block is a retract of `T`, with the degrees raised by `k`: there are matrices `f` from the
block to `T` and `g` back that commute with the differentials, such that `f` followed by `g` is the
identity of the block. If `T` is a resolution, so is the block. No condition on the other composite
is needed: the boundaries of the block are the tuples that `f` maps to boundaries of `T`.

`KLRW/Exactness/LeftChainMap.lean` treats retracts of whole complexes. Here only one block of `M` is
compared with `T`, so different blocks can be retracts of different resolutions, and their
idempotents are arbitrary.

## Main definitions

* `KLRW.IsBlockRetract M T rank lo hi k f g`: the matrices `f` and `g` make the block of `M` on
  `[lo, hi)` a retract of `T`, with the degrees raised by `k`.

## Main statements

* `KLRW.IsBlockRetract.isResolutionOn`: a block that is a retract of a resolution is a resolution.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- The block of `M` on the interval `[lo, hi)` of ranks is a retract of the complex `T`, with the
degrees raised by `k`: the matrices `f` and `g`, acting by right multiplication on tuples, are chain
maps from the block to `T` and back, and `f` followed by `g` is the identity of the block. -/
structure IsBlockRetract (M T : IdempotentSumComplex (KLRWCat θ P)) (rank : M.ι → ℕ)
    (lo hi k : ℕ) (f : M.ι → T.ι → KLRWAlg θ P) (g : T.ι → M.ι → KLRWAlg θ P) : Prop where
  /-- The summands of the block have degree at least `k`. -/
  le_deg : ∀ a, lo ≤ rank a → rank a < hi → k ≤ M.deg a
  /-- The entries of `f` absorb the idempotents of `T`. -/
  inclusion_mul_leftIdem : ∀ a b, f a b * leftIdem T b = f a b
  /-- The entries of `g` absorb the idempotents of `M`. -/
  retraction_mul_leftIdem : ∀ b a, g b a * leftIdem M a = g b a
  /-- The entries of `f` start in the block and raise the degree by `-k`. -/
  inclusion_eq_zero : ∀ a b,
    ¬((lo ≤ rank a ∧ rank a < hi) ∧ M.deg a = k + T.deg b) → f a b = 0
  /-- The entries of `g` end in the block and raise the degree by `k`. -/
  retraction_eq_zero : ∀ b a,
    ¬((lo ≤ rank a ∧ rank a < hi) ∧ M.deg a = k + T.deg b) → g b a = 0
  /-- The matrix `f` commutes with the differentials. -/
  inclusion_comm : ∀ a, lo ≤ rank a → rank a < hi → ∀ c,
    ∑ b, f a b * leftComponent T b c = ∑ b, leftComponent M a b * f b c
  /-- The matrix `g` commutes with the differentials of `T` and of the block. -/
  retraction_comm : ∀ b c, lo ≤ rank c → rank c < hi →
    ∑ a, g b a * leftComponent M a c = ∑ b', leftComponent T b b' * g b' c
  /-- The diagonal entries of the composite are the idempotents of the block. -/
  sum_mul_self : ∀ a, lo ≤ rank a → rank a < hi → ∑ b, f a b * g b a = leftIdem M a
  /-- The other entries of the composite are zero. -/
  sum_mul_of_ne : ∀ a c, lo ≤ rank a → rank a < hi → a ≠ c → ∑ b, f a b * g b c = 0

namespace IsBlockRetract

variable {M T : IdempotentSumComplex (KLRWCat θ P)} {rank : M.ι → ℕ} {lo hi k n : ℕ}
variable {f : M.ι → T.ι → KLRWAlg θ P} {g : T.ι → M.ι → KLRWAlg θ P}
variable {x : M.ι → KLRWAlg θ P} {y : T.ι → KLRWAlg θ P}
variable (h : IsBlockRetract M T rank lo hi k f g)
include h

/-- The inclusion maps the block to `T`. -/
lemma inclusion_mem (hx : x ∈ leftModuleOn M rank lo hi (k + n)) :
    Fintype.linearCombination (KLRWAlg θ P) f x ∈ leftModule T n := by
  refine ⟨fun b => ?_, fun b hb => ?_⟩ <;> rw [linearCombination_matrix_apply]
  · simp only [Finset.sum_mul, mul_assoc, h.inclusion_mul_leftIdem]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : M.deg a = k + n
    · rw [h.inclusion_eq_zero a b fun h' => hb (by omega), mul_zero]
    · rw [hx.1.2 a ha, zero_mul]

/-- The image of the retraction is zero outside the block and in other degrees. -/
lemma linearCombination_retraction_eq_zero (hy : y ∈ leftModule T n) {a : M.ι}
    (ha : ¬((lo ≤ rank a ∧ rank a < hi) ∧ M.deg a = k + n)) :
    Fintype.linearCombination (KLRWAlg θ P) g y a = 0 := by
  refine (linearCombination_matrix_apply g y a).trans (Finset.sum_eq_zero fun b _ => ?_)
  by_cases hb : T.deg b = n
  · rw [h.retraction_eq_zero b a (hb ▸ ha), mul_zero]
  · rw [hy.2 b hb, zero_mul]

/-- The retraction maps `T` to the block. -/
lemma retraction_mem (hy : y ∈ leftModule T n) :
    Fintype.linearCombination (KLRWAlg θ P) g y ∈ leftModuleOn M rank lo hi (k + n) := by
  refine ⟨⟨fun a => ?_, fun a ha => h.linearCombination_retraction_eq_zero hy fun h' => ha h'.2⟩,
    fun a ha => h.linearCombination_retraction_eq_zero hy fun h' => ha h'.1⟩
  simp only [linearCombination_matrix_apply, Finset.sum_mul, mul_assoc, h.retraction_mul_leftIdem]

/-- The inclusion only sees the block. -/
lemma sum_leftDOn_mul_inclusion (x : M.ι → KLRWAlg θ P) (c : T.ι) :
    ∑ b, leftDOn M rank lo hi x b * f b c = ∑ b, leftD M x b * f b c := by
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : lo ≤ rank b ∧ rank b < hi
  · rw [leftDOn_apply, rankProj_apply_of_mem _ hb]
  · rw [h.inclusion_eq_zero b c fun h' => hb h'.1, mul_zero, mul_zero]

/-- The inclusion is a chain map. -/
lemma leftD_inclusion (hx : x ∈ leftModuleOn M rank lo hi n) :
    leftD T (Fintype.linearCombination (KLRWAlg θ P) f x) =
      Fintype.linearCombination (KLRWAlg θ P) f (leftDOn M rank lo hi x) := by
  ext c
  rw [linearCombination_matrix_apply, h.sum_leftDOn_mul_inclusion]
  simp only [leftD_apply, linearCombination_matrix_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases ha : lo ≤ rank a ∧ rank a < hi
  · rw [h.inclusion_comm a ha.1 ha.2]
  · rw [hx.2 a ha, zero_mul, zero_mul]

/-- The retraction is a chain map. -/
lemma leftDOn_retraction (y : T.ι → KLRWAlg θ P) :
    leftDOn M rank lo hi (Fintype.linearCombination (KLRWAlg θ P) g y) =
      Fintype.linearCombination (KLRWAlg θ P) g (leftD T y) := by
  ext c
  rw [linearCombination_matrix_apply]
  by_cases hc : lo ≤ rank c ∧ rank c < hi
  · rw [leftDOn_apply, rankProj_apply_of_mem _ hc]
    simp only [leftD_apply, linearCombination_matrix_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, h.retraction_comm b c hc.1 hc.2]
  · rw [leftDOn_apply, rankProj_apply_of_notMem _ hc]
    exact (Finset.sum_eq_zero fun b _ => by
      rw [h.retraction_eq_zero b c fun h' => hc h'.1, mul_zero]).symm

/-- The inclusion followed by the retraction is the identity of the block. -/
lemma retraction_inclusion (hx : x ∈ leftModuleOn M rank lo hi n) :
    Fintype.linearCombination (KLRWAlg θ P) g (Fintype.linearCombination (KLRWAlg θ P) f x) =
      x := by
  ext c
  rw [linearCombination_linearCombination_apply,
    Finset.sum_eq_single c (fun a _ ha => ?_) (by simp)]
  · by_cases hc : lo ≤ rank c ∧ rank c < hi
    · rw [h.sum_mul_self c hc.1 hc.2, hx.1.1 c]
    · rw [hx.2 c hc, zero_mul]
  · by_cases ha' : lo ≤ rank a ∧ rank a < hi
    · rw [h.sum_mul_of_ne a c ha'.1 ha'.2 ha, mul_zero]
    · rw [hx.2 a ha', zero_mul]

/-- **A block that is a retract of a resolution is a resolution.** Let all summands of `T` together
be a resolution with boundaries `N` in degree `0`. If the block of `M` on `[lo, hi)` is a retract of
`T` with the degrees raised by `k`, it is a resolution that starts in degree `k`, and its boundaries
are the tuples that the inclusion maps to `N`. -/
theorem isResolutionOn {rankT : T.ι → ℕ} {hiT : ℕ}
    {N : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)} (hT : IsResolutionOn T rankT 0 hiT 0 N)
    (hall : ∀ b, rankT b < hiT) :
    IsResolutionOn M rank lo hi k (N.comap (Fintype.linearCombination (KLRWAlg θ P) f)) where
  le_deg := h.le_deg
  exact n hn x hx hd := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    obtain ⟨z, hz, hzx⟩ := hT.exists_leftD_eq hall m _ (h.inclusion_mem hx)
      (by rw [h.leftD_inclusion hx, hd, map_zero])
    exact ⟨_, h.retraction_mem hz, by rw [h.leftDOn_retraction, hzx, h.retraction_inclusion hx]⟩
  boundary x hx := by
    rw [Submodule.mem_comap, ← hT.exists_leftD_eq_iff hall _ (h.inclusion_mem (n := 0) hx)]
    refine ⟨fun ⟨z, hz, hzx⟩ => ⟨_, h.inclusion_mem hz, by rw [h.leftD_inclusion hz, hzx]⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    exact ⟨_, h.retraction_mem hz, by rw [h.leftDOn_retraction, hzx, h.retraction_inclusion hx]⟩

end IsBlockRetract

end KLRW
