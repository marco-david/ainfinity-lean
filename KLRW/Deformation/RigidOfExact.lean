/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.Polynomial

/-! # Rigidity from exactness

Let `D` be a differential on the graded projective right module `P = ⊕ₐ g_a A`, as in
`KLRW/Deformation/GradedEnd.lean`. The maps of right modules from `g_a A` to `P` are the columns
`ξ : ι → A` with `ξ b ∈ g_b A g_a`. They form `P g_a`, and `D` acts on them by the product of
matrices. The complex `P` is *exact below `a`* (`KLRW.IsExactBelow`) if every such `ξ` in the
homological degree `deg a - 1` with `D ξ = 0` is of the form `D η`, that is, if
`H_{deg a - 1} (P g_a) = 0`.

If this holds for every summand `a` of positive degree, then the summands are rigid for `D`
(`KLRW.isRigid_of_isExactBelow`). `P` need not be a resolution: nothing is assumed about the
homology of `P g_a` in the other degrees. The homotopy is constructed one homological degree at a
time, as in the comparison theorem for projective resolutions.
-/

@[expose] public section

namespace KLRW

variable {ι S A : Type*} [Fintype ι] [CommRing S] [Ring A] [Algebra S A] {𝒜 : ℤ → Submodule S A}
  [GradedAlgebra 𝒜] {g : ι → A} {deg : ι → ℕ} {s : ι → ℤ} {D : Matrix ι ι A}

/-- The projection onto the graded endomorphisms commutes with the product with a graded
endomorphism on the left. -/
lemma mul_gradedEndProj (hD : D ∈ gradedEnd 𝒜 g deg s 1) (k : Matrix ι ι A) :
    D * gradedEndProj 𝒜 g deg s 0 k = gradedEndProj 𝒜 g deg s 1 (D * k) := by
  ext b a
  by_cases ha : deg a = deg b + 1
  swap
  · rw [gradedEndProj_apply, ite_eq_right ha, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : deg c = deg b + 1
    · rw [gradedEndProj_apply, ite_eq_right (by omega), mul_zero]
    · rw [(hD b c).1 h, zero_mul]
  rw [gradedEndProj_apply, ite_eq_left ha, Matrix.mul_apply, Matrix.mul_apply, map_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨h0, hb, hc, hs⟩ := hD b c
  by_cases h : deg c = deg b + 1
  · have hdeg : s a - s b = (s c - s b) + (s a - s c) := by ring
    rw [gradedEndProj_apply, ite_eq_left (by omega), GradedAlgebra.proj_apply,
      GradedAlgebra.proj_apply, hdeg, DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hs,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, hb, hc]
  · rw [h0 h, zero_mul, zero_mul, map_zero, mul_zero, zero_mul]

/-- The column complex of the summand `a` is exact below `a`: a family `ξ b ∈ g_b A g_a` in the
homological degree `deg a - 1` with `D ξ = 0` is of the form `D η`. The entries of `ξ` and `η` need
not be homogeneous. The condition is empty if `deg a = 0`. -/
def IsExactBelow (g : ι → A) (deg : ι → ℕ) (D : Matrix ι ι A) (a : ι) : Prop :=
  ∀ ξ : ι → A, (∀ b, g b * ξ b = ξ b ∧ ξ b * g a = ξ b) → (∀ b, deg a ≠ deg b + 1 → ξ b = 0) →
    D.mulVec ξ = 0 → ∃ η : ι → A, D.mulVec η = ξ

omit [GradedAlgebra 𝒜] in
/-- The entry `(b, a)` of `k * D` vanishes if the row `b` of `k` vanishes in the homological degree
`deg a - 1`. -/
lemma mul_apply_eq_zero_of_mem_gradedEnd (hD : D ∈ gradedEnd 𝒜 g deg s 1) {k : Matrix ι ι A}
    {b a : ι} (hk : ∀ c, deg a = deg c + 1 → k b c = 0) : (k * D) b a = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : deg a = deg c + 1
  · rw [hk c hc, zero_mul]
  · rw [(hD c a).1 hc, mul_zero]

omit [GradedAlgebra 𝒜] in
/-- The choice of the homotopy on one summand: a column `y · a` with `D * y = 0` is of the form
`D η`. -/
lemma exists_mulVec_eq_of_isExactBelow {a : ι} (hex : deg a ≠ 0 → IsExactBelow g deg D a)
    {y : Matrix ι ι A} (hy : y ∈ gradedEnd 𝒜 g deg s 1) (hDy : ∀ b, (D * y) b a = 0) :
    ∃ η : ι → A, D.mulVec η = fun b => y b a := by
  by_cases h0 : deg a = 0
  · exact ⟨0, by ext b; simp [(hy b a).1 (by omega)]⟩
  · exact hex h0 _ (fun b => (hy b a).2.imp_right (·.1)) (fun b => (hy b a).1) (funext hDy)

/-- If `D * k` agrees with `y` on the summand `a`, and `k` vanishes on the summands of degree
`deg a - 1`, then the graded part of `k` has the commutator `y` with `D` on the summand `a`. -/
lemma eq_commutator_gradedEndProj (hD : D ∈ gradedEnd 𝒜 g deg s 1) {y k : Matrix ι ι A}
    (hy : y ∈ gradedEnd 𝒜 g deg s 1) {a : ι}
    (hk : ∀ c, deg a = deg c + 1 → ∀ b, k b c = 0) (hDk : ∀ b, (D * k) b a = y b a) (b : ι) :
    y b a = (D * gradedEndProj 𝒜 g deg s 0 k - gradedEndProj 𝒜 g deg s 0 k * D) b a := by
  rw [Matrix.sub_apply, mul_apply_eq_zero_of_mem_gradedEnd hD fun c hc => by
    simp [gradedEndProj_apply, hk c hc], sub_zero, mul_gradedEndProj hD, gradedEndProj_apply, hDk,
    ← gradedEndProj_apply, gradedEndProj_eq_self hy]

/-- **Correction in one homological degree.** Let `y` be a graded endomorphism of homological
degree `-1` that anticommutes with `D` and vanishes on the summands of degree less than `n`. If the
column complexes of the summands of degree `n` are exact, then there is a graded `k` with
`y = D * k - k * D` on the summands of degree at most `n`. -/
lemma exists_gradedEnd_eq_of_isExactBelow (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1) {n : ℕ}
    (hex : ∀ a, deg a = n → deg a ≠ 0 → IsExactBelow g deg D a) {y : Matrix ι ι A}
    (hy : y ∈ gradedEnd 𝒜 g deg s 1) (hDy : D * y = -(y * D))
    (hn : ∀ a, deg a < n → ∀ b, y b a = 0) :
    ∃ k ∈ gradedEnd 𝒜 g deg s 0, ∀ a, deg a < n + 1 → ∀ b, y b a = (D * k - k * D) b a := by
  choose! η hη using fun a (ha : deg a = n) => exists_mulVec_eq_of_isExactBelow (hex a ha) hy
    fun b => by rw [hDy, Matrix.neg_apply, neg_eq_zero, mul_apply_eq_zero_of_mem_gradedEnd hD
      fun c hc => hn c (by omega) b]
  refine ⟨_, gradedEndProj_mem hgi hg0 (.of fun b a => if deg a = n then η a b else 0),
    fun a ha => eq_commutator_gradedEndProj hD hy
      (fun c hc b => ite_eq_right (by omega)) fun b => ?_⟩
  by_cases h : deg a = n
  · simpa [Matrix.mul_apply, h, Matrix.mulVec, dotProduct] using congrFun (hη a h) b
  · simp [Matrix.mul_apply, h, hn a (by omega)]

/-- If `x` anticommutes with a differential `D`, so does `x - (D * h - h * D)`. -/
lemma mul_sub_commutator_eq_neg {R : Type*} [NonUnitalRing R] {D x : R} (hDD : D * D = 0)
    (hDx : D * x + x * D = 0) (h : R) :
    D * (x - (D * h - h * D)) = -((x - (D * h - h * D)) * D) := by
  rw [mul_sub, mul_sub, ← mul_assoc D D, hDD, zero_mul, sub_mul, sub_mul, mul_assoc h D D, hDD,
    mul_zero, eq_neg_of_add_eq_zero_left hDx, mul_assoc]
  abel

/-- One step of the construction of the homotopy `h` in `KLRW.isRigid_of_isExactBelow`. -/
lemma exists_gradedEnd_succ_of_isExactBelow (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1) (hDD : D * D = 0)
    (hex : ∀ a, deg a ≠ 0 → IsExactBelow g deg D a) {x h : Matrix ι ι A}
    (hx : x ∈ gradedEnd 𝒜 g deg s 1) (hDx : D * x + x * D = 0) (hh : h ∈ gradedEnd 𝒜 g deg s 0)
    {n : ℕ} (hxh : ∀ a, deg a < n → ∀ b, x b a = (D * h - h * D) b a) :
    ∃ h' ∈ gradedEnd 𝒜 g deg s 0, ∀ a, deg a < n + 1 → ∀ b, x b a = (D * h' - h' * D) b a := by
  have hy : x - (D * h - h * D) ∈ gradedEnd 𝒜 g deg s 1 :=
    sub_mem hx (sub_mem (mul_mem_gradedEnd hD hh) (zero_add 1 ▸ mul_mem_gradedEnd hh hD))
  obtain ⟨k, hk, hyk⟩ := exists_gradedEnd_eq_of_isExactBelow hgi hg0 hD (n := n)
    (fun a _ => hex a) hy (mul_sub_commutator_eq_neg hDD hDx h)
    fun a ha b => by rw [Matrix.sub_apply, hxh a ha, sub_self]
  refine ⟨h + k, add_mem hh hk, fun a ha b => ?_⟩
  rw [mul_add, add_mul, add_sub_add_comm, Matrix.add_apply, ← hyk a ha b, ← Matrix.add_apply,
    add_sub_cancel]

/-- The homotopy of `KLRW.isRigid_of_isExactBelow` on the summands of degree less than `n`. -/
lemma exists_gradedEnd_of_isExactBelow (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ 𝒜 0) (hD : D ∈ gradedEnd 𝒜 g deg s 1) (hDD : D * D = 0)
    (hex : ∀ a, deg a ≠ 0 → IsExactBelow g deg D a) {x : Matrix ι ι A}
    (hx : x ∈ gradedEnd 𝒜 g deg s 1) (hDx : D * x + x * D = 0) (n : ℕ) :
    ∃ h ∈ gradedEnd 𝒜 g deg s 0, ∀ a, deg a < n → ∀ b, x b a = (D * h - h * D) b a := by
  induction n with
  | zero => exact ⟨0, zero_mem _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨h, hh, hxh⟩ := ih
    exact exists_gradedEnd_succ_of_isExactBelow hgi hg0 hD hDD hex hx hDx hh hxh

/-- **Rigidity from exactness.** If, for every summand `a` of positive homological degree, the
complex of the maps of right modules from `g_a A` to `⊕_b g_b A` is exact in the degree `deg a - 1`,
then the summands are rigid for the differential `D`. -/
theorem isRigid_of_isExactBelow (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ 𝒜 0)
    (hD : D ∈ gradedEnd 𝒜 g deg s 1) (hDD : D * D = 0)
    (hex : ∀ a, deg a ≠ 0 → IsExactBelow g deg D a) : IsRigid 𝒜 g deg s D := by
  intro x hx hDx
  obtain ⟨h, hh, hxh⟩ := exists_gradedEnd_of_isExactBelow hgi hg0 hD hDD hex hx hDx
    (Finset.univ.sup deg + 1)
  exact ⟨h, hh, Matrix.ext fun b a =>
    hxh a (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))) b⟩

end KLRW
