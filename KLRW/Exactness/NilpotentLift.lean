/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel

/-! # Lifting a contracting homotopy up to a nilpotent error

Let `D` and `G` be elements of a ring with `D * D = 0`, `G * G = G` and `D * G = G * D = D`: for
instance the differential and the idempotent of a complex of modules, as endomorphisms
(`CategoryTheory.IdempotentSumComplex.homD`, `homIdem`). A contracting homotopy is an `h` with
`D * h + h * D = G`. This file shows that an approximate one is enough: if `k` is any element
whose error `G - (D * k + k * D)`, cut down by `G` on both sides, is nilpotent, then there is a
contracting homotopy. It also gives a criterion for nilpotency of an endomorphism of a module,
in terms of a spanning family and a bounded potential that the endomorphism lowers.

## Main statements

* `IsNilpotent.exists_mul_add_mul_eq`: the lift. With `ε = G * (G - (D * k + k * D)) * G`
  nilpotent, `h = G * k * G * (1 + ε + ε² + ⋯)` satisfies `D * h + h * D = G`.
* `LinearMap.isNilpotent_of_lt`: an endomorphism that maps each element `b i` of a spanning
  family into the span of the `b j` with smaller potential `φ j < φ i`, for a bounded potential
  `φ`, is nilpotent.
-/

@[expose] public section

section Lift

variable {A : Type*} [Ring A] {D G : A}

/-- The geometric series of a nilpotent element `ε` with `G * ε = ε`: `G - ε` times the series is
`G`. -/
lemma sub_mul_geom_sum_of_pow_eq_zero {ε : A} (hGε : G * ε = ε) {N : ℕ} (hN : ε ^ N = 0) :
    (G - ε) * ∑ i ∈ Finset.range N, ε ^ i = G := by
  have h : G - ε = G * (1 - ε) := by rw [mul_sub, mul_one, hGε]
  rw [h, mul_assoc, mul_neg_geom_sum, hN, sub_zero, mul_one]

@[deprecated (since := "2026-12-28")]
alias KLRW.sub_mul_geom_sum_of_pow_eq_zero := sub_mul_geom_sum_of_pow_eq_zero

/-- If `D * h₁ + h₁ * D = G - ε` for a nilpotent `ε` that commutes with `D` and satisfies
`G * ε = ε`, then `D * h + h * D = G` for `h = h₁ * (1 + ε + ε² + ⋯)`. -/
lemma IsNilpotent.exists_mul_add_mul_eq_of_eq_sub {h₁ ε : A} (hh : D * h₁ + h₁ * D = G - ε)
    (hεD : Commute ε D) (hGε : G * ε = ε) (hε : IsNilpotent ε) : ∃ h, D * h + h * D = G := by
  obtain ⟨N, hN⟩ := hε
  refine ⟨h₁ * ∑ i ∈ Finset.range N, ε ^ i, ?_⟩
  have hs : (∑ i ∈ Finset.range N, ε ^ i) * D = D * ∑ i ∈ Finset.range N, ε ^ i :=
    (Commute.sum_left _ _ _ fun i _ => hεD.pow_left i).eq
  rw [mul_assoc, ← mul_assoc, hs, ← mul_assoc, ← add_mul, hh,
    sub_mul_geom_sum_of_pow_eq_zero hGε hN]

@[deprecated (since := "2026-12-28")]
alias KLRW.exists_mul_add_mul_eq_of_sub := IsNilpotent.exists_mul_add_mul_eq_of_eq_sub

/-- If `D * D = 0`, then `D * k + k * D` commutes with `D`. -/
lemma Commute.mul_add_mul_of_mul_self_eq_zero (hDD : D * D = 0) (k : A) :
    Commute (D * k + k * D) D := by
  rw [Commute, SemiconjBy, add_mul, mul_add, mul_assoc k, hDD, ← mul_assoc D D, hDD, mul_zero,
    zero_mul, add_zero, zero_add, mul_assoc]

@[deprecated (since := "2026-12-28")]
alias KLRW.commute_mul_add_mul := Commute.mul_add_mul_of_mul_self_eq_zero

/-- The error `G - (D * k + k * D)` of `k` in terms of an approximation `B` of `D`. -/
lemma sub_mul_add_mul_eq_neg_sub_sub (B D G k : A) :
    G - (D * k + k * D) = -(B * k + k * B - G) - (D - B) * k - k * (D - B) := by
  simp only [sub_mul, mul_sub]
  abel

@[deprecated (since := "2026-12-28")]
alias KLRW.sub_mul_add_mul_eq := sub_mul_add_mul_eq_neg_sub_sub

variable (hDD : D * D = 0) (hGG : G * G = G) (hDG : D * G = D) (hGD : G * D = D)
include hDD hGG hDG hGD

omit hDD in
/-- The error of `G * k * G`, as an approximate contracting homotopy, is `G * E * G` for the
error `E = G - (D * k + k * D)` of `k`. -/
lemma mul_conj_add_conj_mul_eq_sub (k : A) :
    D * (G * k * G) + G * k * G * D = G - G * (G - (D * k + k * D)) * G := by
  have hDG' (x : A) : D * (G * x) = D * x := by rw [← mul_assoc, hDG]
  have hGD' (x : A) : G * (D * x) = D * x := by rw [← mul_assoc, hGD]
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hDG, hGD, hGG, hDG', hGD',
    sub_sub_cancel]

@[deprecated (since := "2026-12-28")]
alias KLRW.mul_add_mul_eq_sub := mul_conj_add_conj_mul_eq_sub

/-- The error `G * E * G` commutes with `D`. -/
lemma Commute.mul_sub_mul_of_mul_self_eq_zero (k : A) :
    Commute (G * (G - (D * k + k * D)) * G) D := by
  have h : Commute G D := hGD.trans hDG.symm
  rw [← sub_sub_cancel G (G * (G - (D * k + k * D)) * G),
    ← mul_conj_add_conj_mul_eq_sub hGG hDG hGD k]
  exact h.sub_left (Commute.mul_add_mul_of_mul_self_eq_zero hDD _)

@[deprecated (since := "2026-12-28")]
alias KLRW.commute_mul_sub_mul := Commute.mul_sub_mul_of_mul_self_eq_zero

/-- **Lifting an approximate contracting homotopy.** Let `D * D = 0`, `G * G = G` and
`D * G = G * D = D`. If the error `G * (G - (D * k + k * D)) * G` of an element `k` is nilpotent,
then there is a contracting homotopy: an `h` with `D * h + h * D = G`. -/
theorem IsNilpotent.exists_mul_add_mul_eq {k : A}
    (hk : IsNilpotent (G * (G - (D * k + k * D)) * G)) : ∃ h, D * h + h * D = G :=
  IsNilpotent.exists_mul_add_mul_eq_of_eq_sub (mul_conj_add_conj_mul_eq_sub hGG hDG hGD k)
    (Commute.mul_sub_mul_of_mul_self_eq_zero hDD hGG hDG hGD k)
    (by rw [← mul_assoc, ← mul_assoc, hGG]) hk

@[deprecated (since := "2026-12-28")]
alias KLRW.exists_mul_add_mul_eq_of_isNilpotent := IsNilpotent.exists_mul_add_mul_eq

end Lift

namespace LinearMap

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
variable {ε : M →ₗ[R] M} {b : ι → M} {φ : ι → ℤ} {L : ℤ}

/-- If `ε` maps each `b i` into the span of the `b j` with `φ j < φ i`, and `φ ≥ L`, then
`ε ^ k` kills the `b i` with `φ i < L + k`. -/
lemma pow_apply_eq_zero_of_lt (hL : ∀ i, L ≤ φ i)
    (hε : ∀ i, ε (b i) ∈ Submodule.span R (b '' {j | φ j < φ i})) :
    ∀ (k : ℕ) (i : ι), φ i < L + k → (ε ^ k) (b i) = 0
  | 0, i, hi => absurd (hL i) (by omega)
  | k + 1, i, hi => by
    rw [pow_succ, Module.End.mul_apply]
    refine (Submodule.span_le (p := LinearMap.ker (ε ^ k)).2 ?_) (hε i)
    rintro _ ⟨j, hj, rfl⟩
    exact pow_apply_eq_zero_of_lt hL hε k j (by simp only [Set.mem_ofPred_eq] at hj; omega)

/-- **A nilpotency criterion.** Let the family `b` span the module, and let `φ` be a bounded
potential on its indices. If the endomorphism `ε` maps each `b i` into the span of the `b j` with
`φ j < φ i`, then `ε` is nilpotent. -/
theorem isNilpotent_of_lt (hb : Submodule.span R (Set.range b) = ⊤) {U : ℤ}
    (hφ : ∀ i, L ≤ φ i ∧ φ i ≤ U)
    (hε : ∀ i, ε (b i) ∈ Submodule.span R (b '' {j | φ j < φ i})) : IsNilpotent ε := by
  refine ⟨(U - L + 1).toNat, LinearMap.ext_on_range hb fun i => ?_⟩
  rw [LinearMap.zero_apply]
  exact pow_apply_eq_zero_of_lt (fun i => (hφ i).1) hε _ i (by have := (hφ i).2; omega)

end LinearMap
