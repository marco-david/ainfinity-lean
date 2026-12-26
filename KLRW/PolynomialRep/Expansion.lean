/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.PolynomialRep.Operator

/-! # Expansions of operators in permutations

Every operator of the polynomial representation becomes, after multiplication by a power of the
discriminant `∏_{p ≠ q} (X_p - X_q)`, a combination `f ↦ ∑_τ c_τ · τ(f)` of the permutations of
the variables with polynomial coefficients. By Dedekind's lemma these coefficients are unique
over a domain. This is the tool that proves that the operators of the normal words are linearly
independent (`KLRW/Basis/Independence.lean`).

## Main definitions

* `MvPolynomial.discr`: the product of `X_p - X_q` over all ordered pairs of distinct variables.
* `MvPolynomial.HasExpansion φ N c`: `discr ^ N * φ f = ∑ τ, c τ * rename τ f` for all `f`.

## Main results

* `MvPolynomial.eq_zero_of_sum_mul_rename_eq_zero`: the coefficients of an expansion are unique
  over a domain (Dedekind's lemma).
* `MvPolynomial.HasExpansion.comp_of_X_sub_X_mul`: an expansion of `ψ ∘ φ` from one of `φ`, when
  `(X_p - X_q) ψ` is a combination of the identity and the swap of `p` and `q`.
* `KLRW.exists_X_sub_X_mul_crossOp_eq`: the operator of a crossing has this form, with a nonzero
  coefficient of the swap unless both strands are red.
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
    sub_ne_zero.mpr ((X_injective (R := S)).ne (Finset.mem_offDiag.mp hx).2.2)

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

/-- Dedekind's lemma for the permutations of the variables: over a domain, the coefficients of
a combination of the permutations that vanishes are zero. -/
theorem eq_zero_of_sum_mul_rename_eq_zero [IsDomain S] {c : Equiv.Perm σ → MvPolynomial σ S}
    (h : ∀ f, ∑ τ, c τ * rename τ f = 0) : c = 0 := by
  have hli := (linearIndependent_monoidHom (MvPolynomial σ S) (MvPolynomial σ S)).comp _
    injective_rename_toMonoidHom
  funext τ
  refine Fintype.linearIndependent_iff.mp hli c (_root_.funext fun f => ?_) τ
  simpa [Finset.sum_apply] using h f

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

/-- One more crossing: if `(X_p - X_q) ψ = a + b · swap p q` and `discr = (X_p - X_q) e`, an
expansion of `φ` gives one of `ψ ∘ φ`. -/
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

namespace KLRW

open MvPolynomial

variable {σ S : Type*} [CommRing S]

/-! ## The local form of a crossing -/

section Crossing

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V} {numRed : ℕ}
  {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} [DecidableEq σ]

/-- For nondegenerate parameters over a domain, the factor of a crossing that does not cross two
red strands is nonzero. -/
lemma crossFactor_ne_zero [IsDomain S] (hθ : θ.IsNondegenerate) {p q : σ} (hpq : p ≠ q)
    {d d' : StrandData V numRed} (hd : ¬ (d.color = .red ∧ d'.color = .red)) :
    crossFactor θ P d d' p q ≠ 0 := by
  rcases d with i | m <;> rcases d' with j | m'
  · by_cases h : Γ.Adj i j ∧ j < i
    · rw [crossFactor_black_black_of_adj_of_lt h.1 h.2]
      intro h0
      have := congrArg (eval (Pi.single p 1)) h0
      simp [hpq.symm, hθ.t_ne_zero] at this
    · simp [crossFactor_black_black_of_not h]
  · simp [hθ.u_ne_zero, X_ne_zero]
  · simp
  · simp at hd

/-- The local form of a crossing: `(X_p - X_q)` times the operator of a crossing is a combination
of the identity and the swap of `p` and `q`, and the coefficient of the swap is nonzero unless
both strands are red (for nondegenerate parameters over a domain). -/
theorem exists_X_sub_X_mul_crossOp_eq (d d' : StrandData V numRed) {p q : σ} (hpq : p ≠ q) :
    ∃ a b : MvPolynomial σ S,
      (∀ f, (X p - X q) * crossOp θ P d d' p q f = a * f + b * rename (Equiv.swap p q) f) ∧
      (IsDomain S → θ.IsNondegenerate → ¬ (d.color = .red ∧ d'.color = .red) → b ≠ 0) := by
  by_cases hd : d = d'
  · subst hd
    rcases d with i | m
    · refine ⟨C (θ.r i), -C (θ.r i), fun f => ?_, fun _ hθ _ => by simp [hθ.r_ne_zero]⟩
      rw [crossOp_black_self, smul_eq_C_mul, mul_left_comm, X_sub_X_mul_divDiff]
      ring
    · exact ⟨0, 0, fun f => by simp, fun _ _ h => absurd ⟨rfl, rfl⟩ h⟩
  · refine ⟨0, (X p - X q) * crossFactor θ P d d' p q, fun f => ?_, fun _ hθ h => ?_⟩
    · rw [crossOp_of_ne hd]
      ring
    · exact mul_ne_zero (sub_ne_zero.mpr ((X_injective (R := S)).ne hpq))
        (crossFactor_ne_zero hθ hpq h)

end Crossing

end KLRW
