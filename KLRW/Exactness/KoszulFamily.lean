/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.AntisymmetricSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.Ring

/-! # The Koszul differential of a family of elements of a commutative ring

Let `R` be a commutative ring, `σ` a finite linearly ordered type and `a : σ → R` a family. This
file defines the differential of the Koszul complex of `a`, on all exterior degrees at once: on the
module `Finset σ → R`, where the component `x J` of `x` is the coefficient of
`e_J = e_{j₁} ∧ ⋯ ∧ e_{j_k}`, with `j₁ < ⋯ < j_k` the elements of `J`. In components,
`(d x)_J = ∑_{i ∉ J} ± a i * x_{J ∪ {i}}`.

The case of the variables of a polynomial ring is in `KLRW/Exactness/Koszul.lean`.

## Main definitions

* `Finset.koszulSign i J`: the sign `(-1) ^ #{j ∈ J | j < i}` of inserting `e_i` into
  `e_J`.
* `Finset.koszulDiff a`: the Koszul differential of the family `a`.

## Main statements

* `Finset.koszulDiff_koszulDiff`: `d ∘ d = 0`.
-/

@[expose] public section

/-! ### The sign -/

namespace Finset

variable {σ : Type*} [LinearOrder σ]

/-- The Koszul sign `(-1) ^ #{j ∈ J | j < i}`: the sign of the permutation that moves `e_i` to
its place in `e_i ∧ e_J = ± e_{J ∪ {i}}`, for `i ∉ J`. -/
def koszulSign (i : σ) (J : Finset σ) : ℤ :=
  (-1) ^ (J.filter (· < i)).card

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign := Finset.koszulSign

lemma koszulSign_insert_of_lt {i j : σ} {J : Finset σ} (hj : j ∉ J) (h : j < i) :
    koszulSign i (insert j J) = -koszulSign i J := by
  rw [koszulSign, Finset.filter_insert, ite_eq_left h,
    Finset.card_insert_of_notMem (by simp [hj]), pow_succ, mul_neg_one, koszulSign]

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign_insert_of_lt := Finset.koszulSign_insert_of_lt

lemma koszulSign_insert_of_gt {i j : σ} {J : Finset σ} (h : i < j) :
    koszulSign i (insert j J) = koszulSign i J := by
  rw [koszulSign, Finset.filter_insert, ite_eq_right (not_lt.2 h.le), koszulSign]

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign_insert_of_gt := Finset.koszulSign_insert_of_gt

lemma koszulSign_eq_one {i : σ} {J : Finset σ} (h : ∀ j ∈ J, i < j) : koszulSign i J = 1 := by
  rw [koszulSign, Finset.filter_eq_empty_iff.2 fun j hj => not_lt.2 (h j hj).le,
    Finset.card_empty, pow_zero]

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign_eq_one := Finset.koszulSign_eq_one

/-- The two signs obtained by inserting `i` and `k` into `J` in either order are opposite. -/
lemma koszulSign_mul_koszulSign {i k : σ} {J : Finset σ} (hi : i ∉ J) (hk : k ∉ J)
    (hik : i ≠ k) :
    koszulSign k J * koszulSign i (insert k J) = -(koszulSign i J * koszulSign k (insert i J)) := by
  rcases lt_or_gt_of_ne hik with h | h
  · rw [koszulSign_insert_of_gt h, koszulSign_insert_of_lt hi h]
    ring
  · rw [koszulSign_insert_of_lt hk h, koszulSign_insert_of_gt h]
    ring

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign_mul_koszulSign := Finset.koszulSign_mul_koszulSign

/-- The square of a sign is one. -/
lemma koszulSign_mul_self (i : σ) (J : Finset σ) : koszulSign i J * koszulSign i J = 1 := by
  rw [koszulSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign_mul_self := Finset.koszulSign_mul_self

/-- The signs of removing `i` and inserting `k` in either order are opposite. -/
lemma koszulSign_mul_add {i k : σ} {J : Finset σ} (hi : i ∉ J) (hk : k ∉ J) (hik : i ≠ k) :
    koszulSign i (insert k J) * koszulSign k (insert i J) + koszulSign k J * koszulSign i J =
      0 := by
  rcases lt_or_gt_of_ne hik with h | h
  · rw [koszulSign_insert_of_gt h, koszulSign_insert_of_lt hi h]
    ring
  · rw [koszulSign_insert_of_lt hk h, koszulSign_insert_of_gt h]
    ring

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign_mul_add := Finset.koszulSign_mul_add

/-- An order embedding preserves the signs. -/
lemma koszulSign_map {τ : Type*} [LinearOrder τ] (emb : σ ↪o τ) (i : σ) (J : Finset σ) :
    koszulSign (emb i) (J.map emb.toEmbedding) = koszulSign i J := by
  simp [koszulSign, Finset.filter_map]

@[deprecated (since := "2026-12-28")]
alias _root_.MvPolynomial.koszulSign_map := Finset.koszulSign_map

/-! ### The differential -/

section Differential

variable [Fintype σ] {R : Type*} [CommRing R]

/-- The Koszul differential of a family `a`, on all exterior degrees at once:
`(d x)_J = ∑_{i ∉ J} koszulSign i J • a i * x_{J ∪ {i}}`. -/
def koszulDiff (a : σ → R) : (Finset σ → R) →ₗ[R] (Finset σ → R) where
  toFun x J := ∑ i ∈ Jᶜ, koszulSign i J • (a i * x (insert i J))
  map_add' x y := by
    funext J
    simp only [Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' p x := by
    funext J
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_smul_comm,
      mul_left_comm]

lemma koszulDiff_apply (a : σ → R) (x : Finset σ → R) (J : Finset σ) :
    koszulDiff a x J = ∑ i ∈ Jᶜ, koszulSign i J • (a i * x (insert i J)) :=
  rfl

/-- The Koszul differential of a family squares to zero. -/
theorem koszulDiff_koszulDiff (a : σ → R) (x : Finset σ → R) :
    koszulDiff a (koszulDiff a x) = 0 := by
  funext J
  simp only [koszulDiff_apply, Finset.mul_sum, Finset.smul_sum, Finset.compl_insert,
    Pi.zero_apply]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_).trans
    (Finset.sum_sum_erase_eq_zero_of_antisymm _
      (fun i k => (koszulSign i J * koszulSign k (insert i J)) •
        (a i * a k * x (insert k (insert i J)))) fun i hi k hk hik => ?_)
  · rw [mul_smul_comm, smul_smul, mul_assoc]
  · rw [Finset.mem_compl] at hi hk
    rw [Finset.insert_comm, koszulSign_mul_koszulSign hi hk hik, neg_smul, mul_comm (a k)]

end Differential

end Finset
