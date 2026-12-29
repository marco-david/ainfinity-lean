/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.RigidOfExact

/-! # Unobstructed differentials, and the cohomology of the graded endomorphisms

Let `D` be a differential on the graded projective right module `P = ⊕ₐ g_a A`, as in
`KLRW/Deformation/GradedEnd.lean`. The graded endomorphisms of homological degrees `0, -1, -2, ...`
form a complex with the differential `x ↦ D * x - (-1) ^ k * x * D` on the endomorphisms of
homological degree `-k`. The summands are rigid (`KLRW.IsRigid`) if its first cohomology group
vanishes, and *unobstructed* (`KLRW.IsUnobstructed`) if the second one does. The first condition
gives the uniqueness of deformations of `D`, the second one their existence
(`KLRW/Deformation/Existence.lean`).

As for rigidity (`KLRW/Deformation/RigidOfExact.lean`), it suffices that the maps of right modules
from the summands to `P` form complexes that are exact in some degrees. If for all `a` with
`deg a > k` the complex `P g_a` is exact in the degree `deg a - (k + 1)`, then the cohomology group
of the graded endomorphisms of homological degree `-(k + 1)` vanishes
(`KLRW.exists_eq_commutator_of_isExactAtDepth`). Rigidity is the case `k = 0`, and the summands
are unobstructed by the case `k = 1` (`KLRW.isUnobstructed_of_isExactAtDepth`). The sign in the
differential is an arbitrary integer `c` in this statement; it is used for `c = 1` and `c = -1`.

## Main definitions

* `KLRW.IsUnobstructed 𝒜 g deg s D`: the second cohomology group vanishes.
* `KLRW.IsExactAtDepth g deg D a k`: the complex `P g_a` is exact in the degree `deg a - k`.
* `KLRW.IsGradedExactAtDepth 𝒜 g deg s D a k`: the same for the homogeneous elements of the degrees
  that occur in graded endomorphisms.
-/

@[expose] public section

namespace KLRW

section Ring

variable {ι A σ : Type*} [Fintype ι] [Ring A] [SetLike σ A] [AddSubgroupClass σ A]

/-- The summands are unobstructed for the matrix `D`: every graded endomorphism `y` of homological
degree `-2` that commutes with `D` is of the form `D * h + h * D` for a graded endomorphism `h` of
homological degree `-1`. If `D` is a differential, that is `D ∈ gradedEnd 𝒜 g deg s 1` and
`D * D = 0`, this says that the second cohomology group of the complex of graded endomorphisms
vanishes, which contains the obstructions to deformations of `D`. -/
def IsUnobstructed (𝒜 : ℤ → σ) (g : ι → A) (deg : ι → ℕ) (s : ι → ℤ) (D : Matrix ι ι A) : Prop :=
  ∀ y ∈ gradedEnd 𝒜 g deg s 2, D * y - y * D = 0 → ∃ h ∈ gradedEnd 𝒜 g deg s 1, y = D * h + h * D

/-- The column complex of the summand `a` is exact in the homological degree `deg a - k`: a family
`ξ b ∈ g_b A g_a` in this degree with `D ξ = 0` is of the form `D η`. The entries of `ξ` and `η`
need not be homogeneous. The condition is empty if `deg a < k`. For `k = 1` it is
`KLRW.IsExactBelow`. -/
def IsExactAtDepth (g : ι → A) (deg : ι → ℕ) (D : Matrix ι ι A) (a : ι) (k : ℕ) : Prop :=
  ∀ ξ : ι → A, (∀ b, g b * ξ b = ξ b ∧ ξ b * g a = ξ b) → (∀ b, deg a ≠ deg b + k → ξ b = 0) →
    D.mulVec ξ = 0 → ∃ η : ι → A, D.mulVec η = ξ

/-- The column complex of the summand `a` is exact in the homological degree `deg a - k`, for
homogeneous families: a family `ξ b ∈ g_b A g_a` in this degree with `D ξ = 0`, whose entries have
the degree `s a - s b` of the entries of a graded endomorphism, is of the form `D η`. This is weaker
than `KLRW.IsExactAtDepth`, and suffices for the cohomology of the graded endomorphisms. -/
def IsGradedExactAtDepth (𝒜 : ℤ → σ) (g : ι → A) (deg : ι → ℕ) (s : ι → ℤ) (D : Matrix ι ι A)
    (a : ι) (k : ℕ) : Prop :=
  ∀ ξ : ι → A, (∀ b, g b * ξ b = ξ b ∧ ξ b * g a = ξ b ∧ ξ b ∈ 𝒜 (s a - s b)) →
    (∀ b, deg a ≠ deg b + k → ξ b = 0) → D.mulVec ξ = 0 → ∃ η : ι → A, D.mulVec η = ξ

omit [AddSubgroupClass σ A] in
/-- Exactness for all families shows exactness for homogeneous families. -/
lemma IsExactAtDepth.isGradedExactAtDepth {g : ι → A} {deg : ι → ℕ} {D : Matrix ι ι A} {a : ι}
    {k : ℕ} (h : IsExactAtDepth g deg D a k) (𝒜 : ℤ → σ) (s : ι → ℤ) :
    IsGradedExactAtDepth 𝒜 g deg s D a k :=
  fun ξ hξ => h ξ fun b => ⟨(hξ b).1, (hξ b).2.1⟩

lemma isExactAtDepth_one_iff {g : ι → A} {deg : ι → ℕ} {D : Matrix ι ι A} {a : ι} :
    IsExactAtDepth g deg D a 1 ↔ IsExactBelow g deg D a :=
  Iff.rfl

end Ring

/-! ## Vanishing of the cohomology from exactness -/

variable {ι S A : Type*} [Fintype ι] [CommRing S] [Ring A] [Algebra S A] {𝒜 : ℤ → Submodule S A}
  [GradedAlgebra 𝒜] {g : ι → A} {deg : ι → ℕ} {s : ι → ℤ} {D : Matrix ι ι A} {k : ℕ} {c : ℤ}

/-- The projections onto the graded endomorphisms commute with the product with a differential on
the left, in every homological degree. -/
lemma mul_gradedEndProj_succ (hD : D ∈ gradedEnd 𝒜 g deg s 1) (k : ℕ) (x : Matrix ι ι A) :
    D * gradedEndProj 𝒜 g deg s k x = gradedEndProj 𝒜 g deg s (k + 1) (D * x) := by
  ext b a
  rw [gradedEndProj_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (Finset.sum_ite_irrel _ _ _ _ |>.trans
    (if_congr Iff.rfl rfl Finset.sum_const_zero))
  obtain ⟨h0, hb, he, hs⟩ := hD b e
  by_cases h : deg e = deg b + 1
  · rw [gradedEndProj_apply, mul_ite, mul_zero]
    refine if_congr (by omega) ?_ rfl
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply, ← sub_add_sub_cancel' (s e) (s b) (s a),
      DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hs, ← mul_assoc, ← mul_assoc, ← mul_assoc, hb,
      he]
  · simp [h0 h]

omit [GradedAlgebra 𝒜] in
/-- A column of a graded endomorphism of homological degree `-k` that `D` maps to zero is of the
form `D η`, if the column complex is exact in its degree. -/
lemma exists_mulVec_eq_of_isGradedExactAtDepth {a : ι}
    (hex : k ≤ deg a → IsGradedExactAtDepth 𝒜 g deg s D a k)
    {y : Matrix ι ι A} (hy : y ∈ gradedEnd 𝒜 g deg s k) (hDy : ∀ b, (D * y) b a = 0) :
    ∃ η : ι → A, D.mulVec η = fun b => y b a := by
  by_cases h : k ≤ deg a
  · exact hex h _ (fun b => (hy b a).2) (fun b => (hy b a).1) (funext hDy)
  · exact ⟨0, by ext b; simp [(hy b a).1 (by omega)]⟩

/-- **Correction in one homological degree.** Let `y` be a graded endomorphism of homological
degree `-(k + 1)` with `D * y = -c * y * D` that vanishes on the summands of degree less than `n`.
If the column complexes are exact in the degrees `deg a - (k + 1)`, then there is a graded `h` of
homological degree `-k` with `y = D * h - c * h * D` on the summands of degree at most `n`. -/
lemma exists_gradedEnd_eq_of_isGradedExactAtDepth (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1)
    (hex : ∀ a, k + 1 ≤ deg a → IsGradedExactAtDepth 𝒜 g deg s D a (k + 1)) {n : ℕ}
    {y : Matrix ι ι A}
    (hy : y ∈ gradedEnd 𝒜 g deg s (k + 1)) (hDy : D * y = -(c • (y * D)))
    (hn : ∀ a, deg a < n → ∀ b, y b a = 0) :
    ∃ h ∈ gradedEnd 𝒜 g deg s k, ∀ a, deg a < n + 1 → ∀ b, y b a = (D * h - c • (h * D)) b a := by
  choose! η hη using fun a (ha : deg a = n) => exists_mulVec_eq_of_isGradedExactAtDepth (hex a) hy
    fun b => by rw [hDy, Matrix.neg_apply, Matrix.smul_apply, mul_apply_eq_zero_of_mem_gradedEnd hD
      fun e he => hn e (by omega) b, smul_zero, neg_zero]
  let K : Matrix ι ι A := .of fun b a => if deg a = n then η a b else 0
  have hK (a) (ha : deg a < n + 1) (b) : (D * K) b a = y b a := by
    by_cases h : deg a = n
    · simpa [K, Matrix.mul_apply, h, Matrix.mulVec, dotProduct] using congrFun (hη a h) b
    · simp [K, Matrix.mul_apply, h, hn a (by omega)]
  refine ⟨_, gradedEndProj_mem hgi hg0 K, fun a ha b => ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, mul_apply_eq_zero_of_mem_gradedEnd hD fun e he => by
    simp [K, gradedEndProj_apply, show deg e ≠ n by omega], smul_zero, sub_zero,
    mul_gradedEndProj_succ hD, gradedEndProj_apply, hK a ha, ← gradedEndProj_apply,
    gradedEndProj_eq_self hy]

/-- If `x` is a cocycle for a differential `D`, so is `x - (D * h - c * h * D)`. -/
lemma mul_sub_smul_commutator_eq_neg {R : Type*} [NonUnitalRing R] {D x : R} (hDD : D * D = 0)
    (hDx : D * x = -(c • (x * D))) (h : R) :
    D * (x - (D * h - c • (h * D))) = -(c • ((x - (D * h - c • (h * D))) * D)) := by
  have h1 : D * (D * h) = 0 := by rw [← mul_assoc, hDD, zero_mul]
  have h2 : h * D * D = 0 := by rw [mul_assoc, hDD, mul_zero]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2, hDx, mul_assoc, smul_sub,
    smul_zero]
  abel

/-- The primitive of `KLRW.exists_eq_commutator_of_isGradedExactAtDepth` on the summands of degree
less than `n`. -/
lemma exists_gradedEnd_of_isGradedExactAtDepth (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1) (hDD : D * D = 0)
    (hex : ∀ a, k + 1 ≤ deg a → IsGradedExactAtDepth 𝒜 g deg s D a (k + 1)) {x : Matrix ι ι A}
    (hx : x ∈ gradedEnd 𝒜 g deg s (k + 1)) (hDx : D * x = -(c • (x * D))) (n : ℕ) :
    ∃ h ∈ gradedEnd 𝒜 g deg s k, ∀ a, deg a < n → ∀ b, x b a = (D * h - c • (h * D)) b a := by
  induction n with
  | zero => exact ⟨0, zero_mem _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨h, hh, hxh⟩ := ih
    obtain ⟨h', hh', hyh⟩ := exists_gradedEnd_eq_of_isGradedExactAtDepth hgi hg0 hD hex (n := n)
      (sub_mem hx (sub_mem (add_comm 1 k ▸ mul_mem_gradedEnd hD hh)
        (zsmul_mem (mul_mem_gradedEnd hh hD) c)))
      (mul_sub_smul_commutator_eq_neg hDD hDx h)
      fun a ha b => by rw [Matrix.sub_apply, hxh a ha, sub_self]
    refine ⟨h + h', add_mem hh hh', fun a ha b => ?_⟩
    rw [mul_add, add_mul, smul_add, add_sub_add_comm, Matrix.add_apply, ← hyh a ha b,
      ← Matrix.add_apply, add_sub_cancel]

/-- **Vanishing of the cohomology of the graded endomorphisms, from exactness.** Suppose that for
every summand `a` with `deg a ≥ k + 1` the complex of the maps of right modules from `g_a A` to
`⊕_b g_b A` is exact in the degree `deg a - (k + 1)`, for the maps of the internal degrees of the
graded endomorphisms. Then every graded endomorphism `x` of homological degree `-(k + 1)` with
`D * x = -c * x * D` is of the form `D * h - c * h * D`. For `c = (-1) ^ k` this is the vanishing of
the cohomology group in the degree `k + 1`. -/
theorem exists_eq_commutator_of_isGradedExactAtDepth (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1) (hDD : D * D = 0)
    (hex : ∀ a, k + 1 ≤ deg a → IsGradedExactAtDepth 𝒜 g deg s D a (k + 1)) {x : Matrix ι ι A}
    (hx : x ∈ gradedEnd 𝒜 g deg s (k + 1)) (hDx : D * x = -(c • (x * D))) :
    ∃ h ∈ gradedEnd 𝒜 g deg s k, x = D * h - c • (h * D) := by
  obtain ⟨h, hh, hxh⟩ := exists_gradedEnd_of_isGradedExactAtDepth hgi hg0 hD hDD hex hx hDx
    (Finset.univ.sup deg + 1)
  exact ⟨h, hh, Matrix.ext fun b a =>
    hxh a (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))) b⟩

/-- `KLRW.exists_eq_commutator_of_isGradedExactAtDepth` for complexes of maps that are exact for
all maps, not only for the homogeneous ones. -/
theorem exists_eq_commutator_of_isExactAtDepth (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1) (hDD : D * D = 0)
    (hex : ∀ a, k + 1 ≤ deg a → IsExactAtDepth g deg D a (k + 1)) {x : Matrix ι ι A}
    (hx : x ∈ gradedEnd 𝒜 g deg s (k + 1)) (hDx : D * x = -(c • (x * D))) :
    ∃ h ∈ gradedEnd 𝒜 g deg s k, x = D * h - c • (h * D) :=
  exists_eq_commutator_of_isGradedExactAtDepth hgi hg0 hD hDD
    (fun a ha => (hex a ha).isGradedExactAtDepth 𝒜 s) hx hDx

/-- **Unobstructedness from exactness.** If, for every summand `a` of homological degree at least
`2`, the complex of the maps of right modules from `g_a A` to `⊕_b g_b A` is exact in the degree
`deg a - 2`, then the summands are unobstructed for the differential `D`. -/
theorem isUnobstructed_of_isExactAtDepth (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1) (hDD : D * D = 0)
    (hex : ∀ a, 2 ≤ deg a → IsExactAtDepth g deg D a 2) : IsUnobstructed 𝒜 g deg s D :=
  fun y hy hDy => by
    simpa using exists_eq_commutator_of_isExactAtDepth (c := -1) hgi hg0 hD hDD hex hy
      (by simpa using sub_eq_zero.1 hDy)

end KLRW
