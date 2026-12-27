/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Divided difference operators on multivariate polynomials

For a commutative ring `R`, a type `σ` with decidable equality and two variables `p q : σ`, this
file defines the divided difference (Demazure) operator
`divDiff p q : MvPolynomial σ R →ₗ[R] MvPolynomial σ R`,
$$∂_{pq} f = \frac{f - s_{pq} f}{X_p - X_q},$$
where `s_{pq} = rename (Equiv.swap p q)` swaps the variables `X p` and `X q`. By convention
`divDiff p p = 0`.

This file does not mention anything specific to KLRW algebras and is a candidate for Mathlib.

## Main definitions

* `MvPolynomial.divDiff p q`: the divided difference operator.

## Main statements

* `MvPolynomial.isRegular_X_sub_X`: for `p ≠ q`, `X p - X q` is a non-zero-divisor, over any
  commutative ring.
* `MvPolynomial.X_sub_X_dvd_sub_rename_swap`: `X p - X q` divides `f - s_{pq} f`.
* `MvPolynomial.X_sub_X_mul_divDiff`: the defining equation
  `(X p - X q) * divDiff p q f = f - s_{pq} f`.
* `MvPolynomial.divDiff_mul`: the twisted Leibniz rule.
* `MvPolynomial.rename_divDiff`: equivariance under injective renaming of variables.
* `MvPolynomial.divDiff_divDiff_self`: `∂_{pq} ∘ ∂_{pq} = 0`.
* `MvPolynomial.divDiff_comm`: divided differences in disjoint pairs of variables commute.
* `MvPolynomial.divDiff_divDiff_eq_add`: the three-term relation
  `∂_{pq} ∂_{qr} = ∂_{pr} ∂_{pq} + ∂_{qr} ∂_{pr}`.
* `MvPolynomial.divDiff_braid`: the braid relation
  `∂_{pq} ∂_{qr} ∂_{pq} = ∂_{qr} ∂_{pq} ∂_{qr}`.
* `MvPolynomial.rename_swap_braid`, `MvPolynomial.divDiff_rename_swap_rename_swap_left`,
  `MvPolynomial.divDiff_rename_swap_rename_swap_right`: the braid relations between swaps, and
  between two swaps and a divided difference.

## Implementation notes

The quotient is chosen with `Classical.choose`, so `divDiff` is noncomputable. The basic identities
are proved by multiplying with regular elements `X a - X b` and cancelling; others follow from the
Leibniz rule and from the equivariance under renaming.
-/

@[expose] public section

namespace MvPolynomial

variable {R σ τ : Type*} [CommRing R] [DecidableEq σ]

/-! ### Regularity of `X p - X q` -/

section Regular

/-- For `p ≠ q`, the element `X p - X q` is a non-zero-divisor in `MvPolynomial σ R`, over any
commutative ring `R`. Viewing `MvPolynomial σ R` as polynomials in `X p` over the other
variables, `X p - X q` becomes the monic polynomial `X - C (X q)`. -/
theorem isRegular_X_sub_X {p q : σ} (h : p ≠ q) : IsRegular (X p - X q : MvPolynomial σ R) := by
  let e := (renameEquiv R (Equiv.optionSubtypeNe p).symm).trans (optionEquivLeft R _)
  have he : e (X p - X q) = Polynomial.X - Polynomial.C (X ⟨q, h.symm⟩) := by
    simp [e, optionEquivLeft_X_none, Equiv.optionSubtypeNe_symm_of_ne h.symm]
  rw [← isLeftRegular_iff_isRegular]
  intro f g hfg
  apply e.injective
  apply (Polynomial.monic_X_sub_C (X ⟨q, h.symm⟩)).isRegular.left
  simpa only [map_mul, he] using congrArg e hfg

lemma X_sub_X_mul_cancel {p q : σ} (h : p ≠ q) {f g : MvPolynomial σ R}
    (hfg : (X p - X q) * f = (X p - X q) * g) : f = g :=
  (isRegular_X_sub_X h).left hfg

end Regular

/-! ### Renaming by a swap -/

section Swap

/-- `X p - X q` divides `f - s_{pq} f`, where `s_{pq}` swaps the variables `X p` and `X q`:
modulo `X p - X q`, the renaming `s_{pq}` is the identity. -/
theorem X_sub_X_dvd_sub_rename_swap (p q : σ) (f : MvPolynomial σ R) :
    X p - X q ∣ f - rename (Equiv.swap p q) f := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk R,
    ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  rw [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  rcases eq_or_ne i p with rfl | hp
  · simp
  rcases eq_or_ne i q with rfl | hq
  · exact ⟨-1, by simp⟩
  · simp [Equiv.swap_apply_of_ne_of_ne hp hq]

end Swap

/-! ### The divided difference operator -/

/-- The underlying function of `divDiff`: a chosen quotient of `f - s_{pq} f` by `X p - X q`,
and `0` if `p = q`. -/
noncomputable def divDiffFun (p q : σ) (f : MvPolynomial σ R) : MvPolynomial σ R :=
  if p = q then 0 else Classical.choose (X_sub_X_dvd_sub_rename_swap p q f)

lemma X_sub_X_mul_divDiffFun (p q : σ) (f : MvPolynomial σ R) :
    (X p - X q) * divDiffFun p q f = f - rename (Equiv.swap p q) f := by
  unfold divDiffFun
  split_ifs with h
  · subst h
    simp
  · exact (Classical.choose_spec (X_sub_X_dvd_sub_rename_swap p q f)).symm

/-- The divided difference (Demazure) operator `∂_{pq} f = (f - s_{pq} f) / (X p - X q)`, where
`s_{pq}` swaps the variables `X p` and `X q`. It is the unique `R`-linear map with
`(X p - X q) * divDiff p q f = f - s_{pq} f` for `p ≠ q`, and `divDiff p p = 0`. -/
noncomputable def divDiff (p q : σ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun := divDiffFun p q
  map_add' f g := by
    by_cases h : p = q
    · simp [divDiffFun, h]
    · refine X_sub_X_mul_cancel h ?_
      rw [mul_add, X_sub_X_mul_divDiffFun, X_sub_X_mul_divDiffFun, X_sub_X_mul_divDiffFun,
        map_add]
      ring
  map_smul' c f := by
    by_cases h : p = q
    · simp [divDiffFun, h]
    · refine X_sub_X_mul_cancel h ?_
      rw [RingHom.id_apply, mul_smul_comm, X_sub_X_mul_divDiffFun, X_sub_X_mul_divDiffFun,
        map_smul, smul_sub]

variable (p q : σ) (f g : MvPolynomial σ R)

/-- The defining equation of the divided difference operator. -/
theorem X_sub_X_mul_divDiff :
    (X p - X q) * divDiff p q f = f - rename (Equiv.swap p q) f :=
  X_sub_X_mul_divDiffFun p q f

@[simp]
theorem divDiff_self : divDiff p p = (0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) := by
  ext f
  simp [divDiff, divDiffFun]

variable {p q f g} in
/-- Characterization of `divDiff p q f` for `p ≠ q`. -/
theorem divDiff_eq_iff (h : p ≠ q) :
    divDiff p q f = g ↔ (X p - X q) * g = f - rename (Equiv.swap p q) f := by
  refine ⟨fun hg ↦ hg ▸ X_sub_X_mul_divDiff p q f, fun hg ↦ X_sub_X_mul_cancel h ?_⟩
  rw [hg, X_sub_X_mul_divDiff]

theorem divDiff_swap_args : divDiff q p f = -divDiff p q f := by
  rcases eq_or_ne p q with rfl | h
  · simp
  · rw [divDiff_eq_iff h.symm, Equiv.swap_comm]
    linear_combination X_sub_X_mul_divDiff p q f

variable {p q f} in
theorem divDiff_of_rename_swap_eq (hf : rename (Equiv.swap p q) f = f) : divDiff p q f = 0 := by
  rcases eq_or_ne p q with rfl | h
  · simp
  · rw [divDiff_eq_iff h, hf]
    simp

/-- The twisted Leibniz rule for divided differences. -/
theorem divDiff_mul :
    divDiff p q (f * g) = divDiff p q f * g + rename (Equiv.swap p q) f * divDiff p q g := by
  rcases eq_or_ne p q with rfl | h
  · simp
  · rw [divDiff_eq_iff h, map_mul]
    linear_combination g * X_sub_X_mul_divDiff p q f +
      rename (Equiv.swap p q) f * X_sub_X_mul_divDiff p q g

variable {p q f} in
/-- Divided differences are linear over polynomials symmetric in `X p` and `X q`. -/
theorem divDiff_mul_of_rename_swap_eq (hf : rename (Equiv.swap p q) f = f) :
    divDiff p q (f * g) = f * divDiff p q g := by
  rw [divDiff_mul, divDiff_of_rename_swap_eq hf, hf, zero_mul, zero_add]

/-- Renaming along an injective map conjugates the swap of `p` and `q` to the swap of their
images. -/
lemma rename_rename_swap [DecidableEq τ] {e : σ → τ} (he : Function.Injective e) :
    rename e (rename (Equiv.swap p q) f) = rename (Equiv.swap (e p) (e q)) (rename e f) := by
  rw [rename_rename, rename_rename, he.swap_comp]

variable {p q f} in
/-- Divided differences are equivariant under injective renaming of variables. -/
theorem rename_divDiff [DecidableEq τ] {e : σ → τ} (he : Function.Injective e) :
    rename e (divDiff p q f) = divDiff (e p) (e q) (rename e f) := by
  rcases eq_or_ne p q with rfl | h
  · simp
  · rw [eq_comm, divDiff_eq_iff (he.ne h), ← rename_X (R := R) e p, ← rename_X (R := R) e q,
      ← map_sub, ← map_mul, X_sub_X_mul_divDiff, map_sub, rename_rename_swap p q f he]

theorem divDiff_rename_swap :
    divDiff p q (rename (Equiv.swap p q) f) = -divDiff p q f := by
  rcases eq_or_ne p q with rfl | h
  · simp
  · rw [divDiff_eq_iff h, rename_leftInverse (Equiv.swap_apply_self p q)]
    linear_combination -X_sub_X_mul_divDiff p q f

theorem rename_swap_divDiff :
    rename (Equiv.swap p q) (divDiff p q f) = divDiff p q f := by
  rw [rename_divDiff (Equiv.injective _), Equiv.swap_apply_left, Equiv.swap_apply_right,
    divDiff_swap_args, divDiff_rename_swap, neg_neg]

@[simp]
theorem divDiff_divDiff_self : divDiff p q (divDiff p q f) = 0 :=
  divDiff_of_rename_swap_eq (rename_swap_divDiff p q f)

@[simp]
theorem divDiff_C (a : R) : divDiff p q (C a : MvPolynomial σ R) = 0 :=
  divDiff_of_rename_swap_eq (rename_C _ a)

/-- Divided differences commute with the multiplication by a constant. -/
theorem divDiff_C_mul (a : R) : divDiff p q (C a * f) = C a * divDiff p q f :=
  divDiff_mul_of_rename_swap_eq _ (rename_C _ a)

@[simp]
theorem divDiff_one : divDiff p q (1 : MvPolynomial σ R) = 0 :=
  divDiff_of_rename_swap_eq (map_one _)

variable {p q} in
@[simp]
theorem divDiff_X_left (h : p ≠ q) : divDiff p q (X p : MvPolynomial σ R) = 1 := by
  rw [divDiff_eq_iff h, rename_X, Equiv.swap_apply_left, mul_one]

variable {p q} in
@[simp]
theorem divDiff_X_right (h : p ≠ q) : divDiff p q (X q : MvPolynomial σ R) = -1 := by
  rw [divDiff_eq_iff h, rename_X, Equiv.swap_apply_right]
  ring

variable {p q} in
theorem divDiff_X_of_ne {i : σ} (hp : i ≠ p) (hq : i ≠ q) :
    divDiff p q (X i : MvPolynomial σ R) = 0 := by
  rw [divDiff_of_rename_swap_eq]
  rw [rename_X, Equiv.swap_apply_of_ne_of_ne hp hq]

variable {p q} in
theorem divDiff_X_left_mul (h : p ≠ q) :
    divDiff p q (X p * f) = f + X q * divDiff p q f := by
  rw [divDiff_mul, divDiff_X_left h, rename_X, Equiv.swap_apply_left, one_mul]

variable {p q} in
theorem divDiff_X_right_mul (h : p ≠ q) :
    divDiff p q (X q * f) = -f + X p * divDiff p q f := by
  rw [divDiff_mul, divDiff_X_right h, rename_X, Equiv.swap_apply_right, neg_one_mul]

variable {p q} in
theorem divDiff_X_mul_of_ne {i : σ} (hp : i ≠ p) (hq : i ≠ q) :
    divDiff p q (X i * f) = X i * divDiff p q f := by
  rw [divDiff_mul_of_rename_swap_eq]
  rw [rename_X, Equiv.swap_apply_of_ne_of_ne hp hq]

variable {p q} in
theorem divDiff_X_pow (h : p ≠ q) (n : ℕ) :
    divDiff p q (X p ^ n : MvPolynomial σ R) =
      ∑ a ∈ Finset.range n, X p ^ a * X q ^ (n - 1 - a) := by
  rw [divDiff_eq_iff h, map_pow, rename_X, Equiv.swap_apply_left, mul_comm, geom_sum₂_mul]

/-! ### Relations between divided differences -/

section Relations

variable {p q}

/-- Renaming by `s_{ab}` applied to the defining equation of `divDiff`: if `s_{ab}` sends `p` and
`q` to `p'` and `q'`, then `(X p' - X q') * s_{ab} (∂_{pq} f) = s_{ab} f - s_{ab} (s_{pq} f)`. -/
lemma X_sub_X_mul_rename_swap_divDiff {a b p' q' : σ} (hp : Equiv.swap a b p = p')
    (hq : Equiv.swap a b q = q') :
    (X p' - X q') * rename (Equiv.swap a b) (divDiff p q f) =
      rename (Equiv.swap a b) f - rename (Equiv.swap a b) (rename (Equiv.swap p q) f) := by
  rw [← hp, ← hq, ← rename_X (R := R) (Equiv.swap a b) p, ← rename_X (Equiv.swap a b) q,
    ← map_sub, ← map_mul, X_sub_X_mul_divDiff, map_sub]

lemma rename_swap_rename_swap_eq {a b c d a' b' c' d' : σ}
    (h : ⇑(Equiv.swap a b) ∘ ⇑(Equiv.swap c d) = ⇑(Equiv.swap a' b') ∘ ⇑(Equiv.swap c' d')) :
    rename (Equiv.swap a b) (rename (Equiv.swap c d) f) =
      rename (Equiv.swap a' b') (rename (Equiv.swap c' d') f) := by
  rw [rename_rename, rename_rename, h]

lemma rename_swap_rename_swap_comm {p' q' : σ} (hpp' : p ≠ p') (hpq' : p ≠ q') (hqp' : q ≠ p')
    (hqq' : q ≠ q') :
    rename (Equiv.swap p q) (rename (Equiv.swap p' q') f) =
      rename (Equiv.swap p' q') (rename (Equiv.swap p q) f) := by
  rw [rename_rename_swap p' q' f (Equiv.injective _),
    Equiv.swap_apply_of_ne_of_ne hpp'.symm hqp'.symm,
    Equiv.swap_apply_of_ne_of_ne hpq'.symm hqq'.symm]

/-- Divided differences in disjoint pairs of variables commute. -/
theorem divDiff_comm {p' q' : σ} (hpq : p ≠ q) (hp'q' : p' ≠ q') (hpp' : p ≠ p')
    (hpq' : p ≠ q') (hqp' : q ≠ p') (hqq' : q ≠ q') :
    divDiff p q (divDiff p' q' f) = divDiff p' q' (divDiff p q f) := by
  have _ := hp'q'
  rw [divDiff_eq_iff hpq, ← divDiff_mul_of_rename_swap_eq, X_sub_X_mul_divDiff, map_sub,
    rename_divDiff (Equiv.injective _), Equiv.swap_apply_of_ne_of_ne hpp'.symm hqp'.symm,
    Equiv.swap_apply_of_ne_of_ne hpq'.symm hqq'.symm]
  rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hpp' hpq',
    Equiv.swap_apply_of_ne_of_ne hqp' hqq']

section ThreeTerm

variable {r : σ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
include hpq hpr hqr

lemma rename_swap_rename_swap_left_eq :
    rename (Equiv.swap p q) (rename (Equiv.swap q r) f) =
      rename (Equiv.swap q r) (rename (Equiv.swap p r) f) := by
  have _ := hqr
  rw [rename_rename_swap p r f (Equiv.injective _), Equiv.swap_apply_of_ne_of_ne hpq hpr,
    Equiv.swap_apply_right]

omit hpr in
lemma rename_swap_rename_swap_right_eq :
    rename (Equiv.swap p r) (rename (Equiv.swap p q) f) =
      rename (Equiv.swap q r) (rename (Equiv.swap p r) f) := by
  rw [rename_rename_swap p q f (Equiv.injective _), Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hpq.symm hqr, Equiv.swap_comm]

/-- The three-term relation `∂_{pq} ∂_{qr} = ∂_{pr} ∂_{pq} + ∂_{qr} ∂_{pr}` between divided
differences in three distinct variables. -/
theorem divDiff_divDiff_eq_add :
    divDiff p q (divDiff q r f) =
      divDiff p r (divDiff p q f) + divDiff q r (divDiff p r f) := by
  refine X_sub_X_mul_cancel hpq (X_sub_X_mul_cancel hpr (X_sub_X_mul_cancel hqr ?_))
  have e₃ := X_sub_X_mul_rename_swap_divDiff (p := q) (q := r) (a := p) (b := q) f
    (Equiv.swap_apply_right p q) (Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm)
  have e₆ := X_sub_X_mul_rename_swap_divDiff (p := p) (q := q) (a := p) (b := r) f
    (Equiv.swap_apply_left p r) (Equiv.swap_apply_of_ne_of_ne hpq.symm hqr)
  have e₉ := X_sub_X_mul_rename_swap_divDiff (p := p) (q := r) (a := q) (b := r) f
    (Equiv.swap_apply_of_ne_of_ne hpq hpr) (Equiv.swap_apply_right q r)
  linear_combination (X p - X r) * (X q - X r) * X_sub_X_mul_divDiff p q (divDiff q r f) +
    (X p - X r) * X_sub_X_mul_divDiff q r f - (X q - X r) * e₃ -
    (X p - X q) * (X q - X r) * X_sub_X_mul_divDiff p r (divDiff p q f) -
    (X q - X r) * X_sub_X_mul_divDiff p q f - (X p - X q) * e₆ -
    (X p - X q) * (X p - X r) * X_sub_X_mul_divDiff q r (divDiff p r f) -
    (X p - X q) * X_sub_X_mul_divDiff p r f + (X p - X r) * e₉ +
    (X q - X r) * rename_swap_rename_swap_left_eq f hpq hpr hqr +
    (X p - X q) * rename_swap_rename_swap_right_eq f hpq hqr

/-- The braid relation `∂_{pq} ∂_{qr} ∂_{pq} = ∂_{qr} ∂_{pq} ∂_{qr}` between divided differences
in three distinct variables. -/
theorem divDiff_braid :
    divDiff p q (divDiff q r (divDiff p q f)) = divDiff q r (divDiff p q (divDiff q r f)) := by
  rw [divDiff_divDiff_eq_add _ hpq hpr hqr, divDiff_divDiff_eq_add _ hpq hpr hqr, map_add,
    divDiff_divDiff_self, divDiff_divDiff_self, map_zero, zero_add, add_zero]

end ThreeTerm

end Relations

end MvPolynomial

namespace MvPolynomial

/-! ### Braid relations with swaps -/

variable {σ S : Type*} [CommRing S] [DecidableEq σ] {p q r : σ}

/-- The braid relation `s_{pq} s_{qr} s_{pq} = s_{qr} s_{pq} s_{qr}` for swaps of variables. -/
lemma rename_swap_braid (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (f : MvPolynomial σ S) :
    rename (Equiv.swap p q) (rename (Equiv.swap q r) (rename (Equiv.swap p q) f)) =
      rename (Equiv.swap q r) (rename (Equiv.swap p q) (rename (Equiv.swap q r) f)) := by
  rw [rename_swap_rename_swap_left_eq (rename (Equiv.swap p q) f) hpq hpr hqr,
    rename_swap_rename_swap_right_eq f hpq hqr, ← rename_swap_rename_swap_left_eq f hpq hpr hqr]

/-- `∂_{qr} s_{pq} s_{qr} = s_{pq} s_{qr} ∂_{pq}`. -/
lemma divDiff_rename_swap_rename_swap_left (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : MvPolynomial σ S) :
    divDiff q r (rename (Equiv.swap p q) (rename (Equiv.swap q r) f)) =
      rename (Equiv.swap p q) (rename (Equiv.swap q r) (divDiff p q f)) := by
  rw [rename_divDiff (Equiv.injective _), rename_divDiff (Equiv.injective _)]
  simp [Equiv.swap_apply_of_ne_of_ne, hpq, hpr, hpr.symm, hqr.symm]

/-- `∂_{pq} s_{qr} s_{pq} = s_{qr} s_{pq} ∂_{qr}`. -/
lemma divDiff_rename_swap_rename_swap_right (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : MvPolynomial σ S) :
    divDiff p q (rename (Equiv.swap q r) (rename (Equiv.swap p q) f)) =
      rename (Equiv.swap q r) (rename (Equiv.swap p q) (divDiff q r f)) := by
  rw [rename_divDiff (Equiv.injective _), rename_divDiff (Equiv.injective _)]
  simp [Equiv.swap_apply_of_ne_of_ne, hpq, hpr, hpr.symm, hqr.symm]

end MvPolynomial
