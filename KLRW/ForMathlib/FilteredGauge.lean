/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Tactic.NoncommRing

/-! # Gauge equivalence of square-zero elements, order by order

Let `E` be a ring with a decreasing chain of two-sided ideals `F 0 ⊇ F 1 ⊇ ...` such that
`F j * F k ⊆ F (j + k)`, and let `d` and `d'` be elements with `d * d = 0`, `d' * d' = 0` and
`d' - d ∈ F 1`. In the application `E` is the ring of endomorphisms of a graded module over an
algebra with parameters, `F k` is the `k`-th power of the ideal of the parameters, and `d`, `d'`
are two differentials that agree modulo the parameters.

If `d' * (1 + h) - (1 + h) * d ∈ F k` for some `h ∈ F 1`, the error `y` is a cocycle modulo
`F (k + 1)`: `d * y + y * d ∈ F (k + 1)`. If every such cocycle is a coboundary modulo
`F (k + 1)`, that is `y + d * c - c * d ∈ F (k + 1)` for some `c ∈ F k`, then `h` can be improved
to `h + c + h * c`, for which the error is in `F (k + 1)`. This is the standard argument of
deformation theory: the obstruction to the uniqueness of a deformation up to gauge equivalence
is a first cohomology group.

The elements `h` are taken in an additive subgroup `E₀` (endomorphisms of degree `0`), and `d`,
`d'` and the errors in an additive subgroup `E₁` (endomorphisms of degree `-1`), so that the
hypothesis on cocycles is needed only in `E₁`.

## Main statements

* `TwoSidedIdeal.exists_mul_one_add_sub_mem`: if the cocycles of `E₁` are coboundaries at
  every order below `N`, there is `h ∈ E₀ ∩ F 1` with `d' * (1 + h) - (1 + h) * d ∈ F N`.
* `TwoSidedIdeal.one_add_mul_geom_sum_sub_one_mem`,
  `TwoSidedIdeal.geom_sum_mul_one_add_sub_one_mem`: the partial geometric series is a right and
  a left inverse of `1 + h` modulo `F N`, so the conclusion says that `d'` and `d` are conjugate
  modulo `F N`.
-/

public section

namespace TwoSidedIdeal

variable {E : Type*} [Ring E] {F : ℕ → TwoSidedIdeal E}

/-- The error `y = d' * (1 + h) - (1 + h) * d` of `h` as a gauge transformation from `d` to `d'`
satisfies `d * y + y * d = (d - d') * y`. -/
lemma mul_gaugeError_add_gaugeError_mul {d d' : E} (hdd : d * d = 0) (hdd' : d' * d' = 0)
    (h : E) :
    d * (d' * (1 + h) - (1 + h) * d) + (d' * (1 + h) - (1 + h) * d) * d =
      (d - d') * (d' * (1 + h) - (1 + h) * d) := by
  have h1 : (1 + h) * d * d = 0 := by rw [mul_assoc, hdd, mul_zero]
  have h2 : d' * (d' * (1 + h)) = 0 := by rw [← mul_assoc, hdd', zero_mul]
  simp only [mul_sub, sub_mul, h1, h2]
  noncomm_ring

/-- If the error of `h` lies in `F N`, it is a cocycle modulo `F (N + 1)`. -/
lemma gaugeError_cocycle_mem (hF : ∀ ⦃j k x y⦄, x ∈ F j → y ∈ F k → x * y ∈ F (j + k))
    {d d' h : E} (hdd : d * d = 0) (hdd' : d' * d' = 0) (h1 : d' - d ∈ F 1) {N : ℕ}
    (hy : d' * (1 + h) - (1 + h) * d ∈ F N) :
    d * (d' * (1 + h) - (1 + h) * d) + (d' * (1 + h) - (1 + h) * d) * d ∈ F (N + 1) := by
  rw [mul_gaugeError_add_gaugeError_mul hdd hdd', add_comm N 1]
  exact hF (by simpa using (F 1).neg_mem h1) hy

/-- The error of the gauge transformation `(1 + h) * (1 + c)`, in terms of the error of
`1 + h`. -/
lemma gaugeError_mul (d d' h c : E) :
    d' * (1 + (h + c + h * c)) - (1 + (h + c + h * c)) * d =
      (d' * (1 + h) - (1 + h) * d + d * c - c * d) + (d' * (1 + h) - (1 + h) * d) * c +
        h * (d * c - c * d) := by
  noncomm_ring

/-- **Gauge equivalence, order by order.** Let `d` and `d'` be square-zero elements of `E₁`
that agree modulo `F 1`. Suppose that for `1 ≤ k < N` every `x ∈ E₁ ∩ F k` with
`d * x + x * d ∈ F (k + 1)` is of the form `c * d - d * c` modulo `F (k + 1)`, with
`c ∈ E₀ ∩ F k`. Then there is `h ∈ E₀ ∩ F 1` with `d' * (1 + h) - (1 + h) * d ∈ F N`. -/
theorem exists_mul_one_add_sub_mem {E₀ E₁ : AddSubgroup E}
    (h00 : ∀ ⦃x y⦄, x ∈ E₀ → y ∈ E₀ → x * y ∈ E₀)
    (h10 : ∀ ⦃x y⦄, x ∈ E₁ → y ∈ E₀ → x * y ∈ E₁)
    (h01 : ∀ ⦃x y⦄, x ∈ E₀ → y ∈ E₁ → x * y ∈ E₁)
    (hF : ∀ ⦃j k x y⦄, x ∈ F j → y ∈ F k → x * y ∈ F (j + k)) (hanti : Antitone F)
    {d d' : E} (hd : d ∈ E₁) (hd' : d' ∈ E₁) (hdd : d * d = 0) (hdd' : d' * d' = 0)
    (h1 : d' - d ∈ F 1) (N : ℕ)
    (H : ∀ k, 1 ≤ k → k < N → ∀ x ∈ E₁, x ∈ F k → d * x + x * d ∈ F (k + 1) →
      ∃ c ∈ E₀, c ∈ F k ∧ x + d * c - c * d ∈ F (k + 1)) :
    ∃ h ∈ E₀, h ∈ F 1 ∧ d' * (1 + h) - (1 + h) * d ∈ F N := by
  induction N with
  | zero => exact ⟨0, E₀.zero_mem, (F 1).zero_mem, by simpa using hanti (Nat.zero_le 1) h1⟩
  | succ N ih =>
    obtain ⟨h, h0, hh1, hy⟩ := ih fun k hk hkN => H k hk (Nat.lt_succ_of_lt hkN)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, E₀.zero_mem, (F 1).zero_mem, by simpa using h1⟩
    have hyE : d' * (1 + h) - (1 + h) * d ∈ E₁ := by
      rw [mul_add, add_mul, mul_one, one_mul, add_sub_add_comm]
      exact E₁.add_mem (E₁.sub_mem hd' hd) (E₁.sub_mem (h10 hd' h0) (h01 h0 hd))
    obtain ⟨c, c0, hcN, hc⟩ := H N hN (Nat.lt_succ_self N) _ hyE hy
      (gaugeError_cocycle_mem hF hdd hdd' h1 hy)
    refine ⟨h + c + h * c, E₀.add_mem (E₀.add_mem h0 c0) (h00 h0 c0), ?_, ?_⟩
    · exact (F 1).add_mem ((F 1).add_mem hh1 (hanti hN hcN)) ((F 1).mul_mem_right _ _ hh1)
    · rw [gaugeError_mul]
      refine (F _).add_mem ((F _).add_mem hc (hanti (by omega) (hF hy hcN))) ?_
      rw [add_comm N 1]
      exact hF hh1 ((F N).sub_mem ((F N).mul_mem_left _ _ hcN) ((F N).mul_mem_right _ _ hcN))

/-- The powers of an element of `F 1` go down the filtration. -/
lemma pow_mem_of_mem_one (hF : ∀ ⦃j k x y⦄, x ∈ F j → y ∈ F k → x * y ∈ F (j + k)) {h : E}
    (h1 : h ∈ F 1) {N : ℕ} (hN : 0 < N) : h ^ N ∈ F N := by
  induction N, hN using Nat.le_induction with
  | base => simpa using h1
  | succ n _ ih => rw [pow_succ]; exact hF ih h1

/-- For `h ∈ F 1` and `N ≥ 1`, the partial geometric series is a right inverse of `1 + h` modulo
`F N`. -/
theorem one_add_mul_geom_sum_sub_one_mem
    (hF : ∀ ⦃j k x y⦄, x ∈ F j → y ∈ F k → x * y ∈ F (j + k)) {h : E} (h1 : h ∈ F 1) {N : ℕ}
    (hN : 0 < N) : (1 + h) * (∑ i ∈ Finset.range N, (-h) ^ i) - 1 ∈ F N := by
  rw [← sub_neg_eq_add 1 h, mul_neg_geom_sum, sub_sub_cancel_left]
  exact (F N).neg_mem (pow_mem_of_mem_one hF ((F 1).neg_mem h1) hN)

/-- For `h ∈ F 1` and `N ≥ 1`, the partial geometric series is also a left inverse of `1 + h`
modulo `F N`. -/
theorem geom_sum_mul_one_add_sub_one_mem
    (hF : ∀ ⦃j k x y⦄, x ∈ F j → y ∈ F k → x * y ∈ F (j + k)) {h : E} (h1 : h ∈ F 1) {N : ℕ}
    (hN : 0 < N) : (∑ i ∈ Finset.range N, (-h) ^ i) * (1 + h) - 1 ∈ F N := by
  rw [← sub_neg_eq_add 1 h, geom_sum_mul_neg, sub_sub_cancel_left]
  exact (F N).neg_mem (pow_mem_of_mem_one hF ((F 1).neg_mem h1) hN)

end TwoSidedIdeal
