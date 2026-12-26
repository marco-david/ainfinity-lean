/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Weighted homogeneous polynomials in powers of the ideal of the variables

If the variables have positive degrees, the order of a monomial is at most its weighted degree. So
a weighted homogeneous polynomial of degree `e` that lies in a power of the ideal of the variables
with exponent larger than `e` is zero (`MvPolynomial.IsWeightedHomogeneous.eq_zero_of_mem_pow`).
-/

public section

namespace MvPolynomial

variable {σ k : Type*} [CommRing k]

/-- A weighted homogeneous polynomial that lies in a power of the ideal of the variables which
exceeds its degree is zero, if the variables have positive degrees. -/
lemma IsWeightedHomogeneous.eq_zero_of_mem_pow {v : σ → ℤ} (hv : ∀ i, 0 < v i)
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

end MvPolynomial
