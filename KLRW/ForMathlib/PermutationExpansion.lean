/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.PolynomialRep.DividedDifference
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Expansions of operators in permutations of the variables

Many operators on a polynomial ring in finitely many variables become, after multiplication by a
power of the discriminant `∏_{p ≠ q} (X_p - X_q)`, a combination `f ↦ ∑_τ c_τ · τ(f)` of the
permutations of the variables with polynomial coefficients. By Dedekind's lemma these
coefficients are unique.

## Main definitions

* `MvPolynomial.discr`: the product of `X_p - X_q` over all ordered pairs of distinct variables.
* `MvPolynomial.HasExpansion φ N c`: `discr ^ N * φ f = ∑ τ, c τ * rename τ f` for all `f`.

## Main results

* `MvPolynomial.eq_zero_of_sum_mul_rename_eq_zero`: the coefficients of an expansion are unique
  (Dedekind's lemma).
* `MvPolynomial.HasExpansion.comp_of_X_sub_X_mul`: an expansion of `ψ ∘ φ` from one of `φ`, when
  `(X_p - X_q) ψ` is a combination of the identity and the swap of `p` and `q`.
-/

@[expose] public section

namespace MvPolynomial

variable {σ S : Type*} [CommRing S]

/-- Renaming along distinct permutations gives distinct ring endomorphisms. -/
lemma injective_rename_toMonoidHom [Nontrivial S] :
    Function.Injective fun τ : Equiv.Perm σ =>
      ((rename τ : MvPolynomial σ S →ₐ[S] MvPolynomial σ S) :
        MvPolynomial σ S →* MvPolynomial σ S) :=
  fun τ τ' h => Equiv.ext fun p => X_injective (R := S) <| by
    simpa using DFunLike.congr_fun h (X p)

/-- The difference of two distinct variables is not zero. -/
lemma X_sub_X_ne_zero [Nontrivial S] {p q : σ} (h : p ≠ q) :
    (X p - X q : MvPolynomial σ S) ≠ 0 :=
  sub_ne_zero.mpr ((X_injective (R := S)).ne h)

lemma ne_zero_of_mul_add_mul_rename_ne_zero {a b x y : MvPolynomial σ S} {γ : Equiv.Perm σ}
    (h : a * x + b * rename γ y ≠ 0) (hx : x = 0) : y ≠ 0 :=
  fun hy => h (by simp [hx, hy])

/-- Renaming a vanishing sum by `γ⁻¹`. -/
lemma sum_rename_inv_mul_eq_zero {ι : Type*} {s : Finset ι} (γ : Equiv.Perm σ)
    {A B c : ι → MvPolynomial σ S} (h : ∑ i ∈ s, A i * (B i * rename γ (c i)) = 0) :
    ∑ i ∈ s, rename ⇑γ⁻¹ (A i * B i) * c i = 0 := by
  simpa [map_sum, mul_assoc, rename_leftInverse γ.left_inv _] using congrArg (rename ⇑γ⁻¹) h

/-- If the combination of `a` and of the permutations in `s` with the coefficients `c` vanishes, so
does the combination of those in `s` with the coefficients `c τ * (X (τ p) - X (a p))`. -/
lemma sum_mul_X_sub_X_mul_rename_eq_zero {a : Equiv.Perm σ} {s : Finset (Equiv.Perm σ)}
    {c : Equiv.Perm σ → MvPolynomial σ S}
    (h : ∀ f, c a * rename a f + ∑ τ ∈ s, c τ * rename τ f = 0) (p : σ) (f : MvPolynomial σ S) :
    ∑ τ ∈ s, c τ * (X (τ p) - X (a p)) * rename τ f = 0 := by
  have h₁ := h (X p * f)
  rw [map_mul, rename_X] at h₁
  have h₂ : ∑ τ ∈ s, c τ * (X (τ p) - X (a p)) * rename τ f =
      ∑ τ ∈ s, c τ * rename τ (X p * f) - X (a p) * ∑ τ ∈ s, c τ * rename τ f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by rw [map_mul, rename_X]; ring
  linear_combination h₂ + h₁ - X (a p) * h f

/-- Dedekind's lemma for a finite set of permutations of the variables. -/
lemma forall_mem_eq_zero_of_sum_mul_rename_eq_zero {s : Finset (Equiv.Perm σ)}
    {c : Equiv.Perm σ → MvPolynomial σ S} (h : ∀ f, ∑ τ ∈ s, c τ * rename τ f = 0) :
    ∀ τ ∈ s, c τ = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha] at h
    rw [Finset.forall_mem_insert]
    refine (and_iff_right_of_imp fun hs => ?_).2 fun τ hτ => ?_
    · have h₁ := h 1
      rwa [Finset.sum_eq_zero fun τ hτ => by rw [hs τ hτ, zero_mul], add_zero, map_one,
        mul_one] at h₁
    · obtain ⟨p, hp⟩ := DFunLike.ne_iff.1 (ne_of_mem_of_not_mem hτ ha)
      have h₀ := ih (sum_mul_X_sub_X_mul_rename_eq_zero h p) τ hτ
      exact (isRegular_X_sub_X hp).right (h₀.trans (zero_mul _).symm)

section Discr

variable [Fintype σ]

/-- The discriminant, up to sign: the product of `X_p - X_q` over all ordered pairs `(p, q)` of
distinct variables. It is invariant under all permutations of the variables, and every
`X_p - X_q` divides it. -/
noncomputable def discr : MvPolynomial σ S :=
  ∏ x ∈ (Finset.univ : Finset σ).offDiag, (X x.1 - X x.2)

/-- The discriminant is invariant under permutations of the variables. -/
lemma rename_discr (τ : Equiv.Perm σ) : rename τ (discr : MvPolynomial σ S) = discr := by
  rw [discr, map_prod]
  exact Finset.prod_equiv (τ.prodCongr τ) (by simp) (by simp)

lemma discr_ne_zero [IsDomain S] : (discr : MvPolynomial σ S) ≠ 0 := by
  rw [discr]
  exact Finset.prod_ne_zero_iff.mpr fun x hx =>
    X_sub_X_ne_zero (Finset.mem_offDiag.mp hx).2.2

lemma X_sub_X_dvd_discr {p q : σ} (h : p ≠ q) : X p - X q ∣ (discr : MvPolynomial σ S) := by
  rw [discr]
  exact Finset.dvd_prod_of_mem (fun x : σ × σ => (X x.1 - X x.2 : MvPolynomial σ S)) (a := (p, q))
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, h⟩)

variable [DecidableEq σ]

/-- `HasExpansion φ N c`: multiplied by `discr ^ N`, the operator `φ` is the combination
`f ↦ ∑ τ, c τ * τ(f)` of the permutations of the variables with polynomial coefficients. -/
def HasExpansion (φ : MvPolynomial σ S →ₗ[S] MvPolynomial σ S) (N : ℕ)
    (c : Equiv.Perm σ → MvPolynomial σ S) : Prop :=
  ∀ f, discr ^ N * φ f = ∑ τ, c τ * rename τ f

/-- Dedekind's lemma for the permutations of the variables: the coefficients of a combination of
the permutations that vanishes are zero. The ring of coefficients need not be a domain, because the
difference of two distinct variables is a non-zero-divisor. -/
theorem eq_zero_of_sum_mul_rename_eq_zero {c : Equiv.Perm σ → MvPolynomial σ S}
    (h : ∀ f, ∑ τ, c τ * rename τ f = 0) : c = 0 :=
  funext fun τ => forall_mem_eq_zero_of_sum_mul_rename_eq_zero h τ (Finset.mem_univ τ)

lemma hasExpansion_id : HasExpansion (LinearMap.id : MvPolynomial σ S →ₗ[S] _) 0
    (Pi.single 1 1) := fun f => by
  simp [Pi.single_apply]

variable {φ ψ : MvPolynomial σ S →ₗ[S] MvPolynomial σ S} {N : ℕ}
  {c : Equiv.Perm σ → MvPolynomial σ S}

/-- An expansion with a larger power of the discriminant. -/
lemma HasExpansion.discr_pow_mul (h : HasExpansion φ N c) (k : ℕ) :
    HasExpansion φ (N + k) (fun τ => discr ^ k * c τ) := fun f => by
  rw [pow_add, mul_comm (discr ^ N) (discr ^ k), mul_assoc, h f, Finset.mul_sum]
  simp only [mul_assoc]

/-- An expansion with the power `K ≥ N` of the discriminant. -/
lemma HasExpansion.discr_pow_sub_mul (h : HasExpansion φ N c) {K : ℕ} (hK : N ≤ K) :
    HasExpansion φ K (fun τ => discr ^ (K - N) * c τ) := by
  simpa only [Nat.add_sub_cancel' hK] using h.discr_pow_mul (K - N)

/-- An expansion of `g * φ`. -/
lemma HasExpansion.mulLeft (h : HasExpansion φ N c) (g : MvPolynomial σ S) :
    HasExpansion (LinearMap.mulLeft S g ∘ₗ φ) N (fun τ => g * c τ) := fun f => by
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_left_comm _ g, h f,
    Finset.mul_sum, mul_assoc]

/-- Applying a combination of permutations after a permutation. -/
lemma rename_sum_mul_rename (s : Equiv.Perm σ) (f : MvPolynomial σ S) :
    rename s (∑ τ, c τ * rename τ f) = ∑ ρ, rename s (c (s⁻¹ * ρ)) * rename ρ f := by
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun τ => ?_
  rw [map_mul, rename_rename]
  simp [← Equiv.Perm.coe_mul]

/-- Composition with an operator `ψ`: if `(X_p - X_q) ψ = a + b · swap p q` and
`discr = (X_p - X_q) e`, an expansion of `φ` gives one of `ψ ∘ φ`. -/
lemma HasExpansion.comp_of_X_sub_X_mul (h : HasExpansion φ N c) {p q : σ}
    {a b e : MvPolynomial σ S}
    (hψ : ∀ g, (X p - X q) * ψ g = a * g + b * rename (Equiv.swap p q) g)
    (he : discr = (X p - X q) * e) :
    HasExpansion (ψ ∘ₗ φ) (N + 1) fun ρ =>
      e * a * c ρ + e * b * rename (Equiv.swap p q) (c (Equiv.swap p q * ρ)) := fun f => by
  have hs := rename_sum_mul_rename (c := c) (Equiv.swap p q) f
  rw [Equiv.swap_inv, ← h f, map_mul, map_pow, rename_discr] at hs
  calc discr ^ (N + 1) * (ψ ∘ₗ φ) f = e * (a * (discr ^ N * φ f) + b * (discr ^ N *
        rename (Equiv.swap p q) (φ f))) := by
        rw [LinearMap.comp_apply, pow_succ, he, mul_comm (X p - X q) e, ← mul_assoc,
          mul_assoc _ _ (ψ _), hψ]
        ring
    _ = _ := by
      rw [hs, h f, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => by ring

/-- Combinations of operators with expansions: the coefficients add up. -/
lemma sum_mul_discr_pow_mul_eq {ι : Type*} {s : Finset ι}
    {Φ : ι → MvPolynomial σ S →ₗ[S] MvPolynomial σ S} {M : ι → ℕ}
    {d : ι → Equiv.Perm σ → MvPolynomial σ S} (h : ∀ i ∈ s, HasExpansion (Φ i) (M i) (d i))
    (Q : ι → MvPolynomial σ S) (f : MvPolynomial σ S) :
    ∑ i ∈ s, Q i * discr ^ M i * Φ i f = ∑ τ, (∑ i ∈ s, Q i * d i τ) * rename τ f := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi f, Finset.mul_sum]

/-- A combination of operators with expansions vanishes, once multiplied by the powers of the
discriminant, if the combinations of their coefficients do. -/
lemma sum_mul_discr_pow_mul_eq_zero_of_forall {ι : Type*} {s : Finset ι}
    {Φ : ι → MvPolynomial σ S →ₗ[S] MvPolynomial σ S} {M : ι → ℕ}
    {d : ι → Equiv.Perm σ → MvPolynomial σ S} (h : ∀ i ∈ s, HasExpansion (Φ i) (M i) (d i))
    {Q : ι → MvPolynomial σ S} (hQ : ∀ τ, ∑ i ∈ s, Q i * d i τ = 0) (f : MvPolynomial σ S) :
    ∑ i ∈ s, Q i * discr ^ M i * Φ i f = 0 := by
  simp [sum_mul_discr_pow_mul_eq h Q f, hQ]

/-- If a combination of operators with expansions vanishes, so does the combination of their
coefficients, once the powers of the discriminant are made equal. -/
lemma sum_mul_discr_pow_mul_eq_zero [IsDomain S] {ι : Type*} {s : Finset ι}
    {Φ : ι → MvPolynomial σ S →ₗ[S] MvPolynomial σ S} {M : ι → ℕ}
    {d : ι → Equiv.Perm σ → MvPolynomial σ S} (h : ∀ i ∈ s, HasExpansion (Φ i) (M i) (d i))
    {K : ℕ} (hK : ∀ i ∈ s, M i ≤ K) {Q : ι → MvPolynomial σ S}
    (hQ : ∀ f, ∑ i ∈ s, Q i * Φ i f = 0) (τ : Equiv.Perm σ) :
    ∑ i ∈ s, Q i * discr ^ (K - M i) * d i τ = 0 := by
  refine congrFun (eq_zero_of_sum_mul_rename_eq_zero
    (c := fun τ => ∑ i ∈ s, Q i * discr ^ (K - M i) * d i τ) fun f => ?_) τ
  simp only [mul_assoc]
  rw [← sum_mul_discr_pow_mul_eq (fun i hi => (h i hi).discr_pow_sub_mul (hK i hi)) Q f]
  simp only [mul_right_comm _ (discr ^ K), ← Finset.sum_mul, hQ f, zero_mul]

end Discr

end MvPolynomial
