/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.SlOmega1.EdgePoly

/-! # The linear relation between the edge polynomials, and the edge polynomials as variables

The `n + 2` edge polynomials of `KLRW/SlOmega1/EdgePoly.lean` are linear forms in the `n + 1`
variables `X_0, …, X_n`: the edge `e` involves the variables `X_{e-1}` and `X_e` only. So they
satisfy one linear relation, `∑ e, edgeCoeff θ e * edgePoly θ e = 0`, with explicit coefficients
that are products of parameters, and units if the parameters `t` and `u` are units. These are
the coefficients of the differential of the resolution of the cup module.

The first `n + 1` edge polynomials are a triangular change of the variables: if the parameters
`t` and `u` are units, there is an automorphism `edgeAlgEquiv` of the polynomial ring that takes
`X_k` to the polynomial of the edge `k`.

## Main definitions

* `KLRW.SlOmega1.edgeHead θ i`, `KLRW.SlOmega1.edgeTail θ i`: the coefficients of `X_i` in the
  polynomials of the edges before and after the black strand `i`.
* `KLRW.SlOmega1.edgeCoeff θ e`: the coefficients of the linear relation.
* `KLRW.SlOmega1.edgeInv θ k`: the variable `X_k` in terms of the first `n + 1` edge polynomials.
* `KLRW.SlOmega1.edgeAlgEquiv θ ht hu`: the automorphism `X_k ↦ edgePoly θ k.castSucc`.

## Main statements

* `KLRW.SlOmega1.constantCoeff_edgePoly`, `KLRW.SlOmega1.constantCoeff_transitionPoly_cupObject`:
  the edge polynomials, and the transition polynomials from the cup object to itself through
  another object, have no constant term.
* `KLRW.SlOmega1.sum_edgeCoeff_mul_edgePoly`: the linear relation.
* `KLRW.SlOmega1.isUnit_edgeCoeff`: its coefficients are units if the parameters are.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial

variable {n : ℕ} {S : Type*} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1)))

/-! ## The coefficients of the edge polynomials -/

/-- The coefficient of `X_i` in the polynomial of the edge before the black strand `i`: the
parameter `u_0` for `i = 0` and `t_{i,i-1}` otherwise. -/
noncomputable def edgeHead (i : Fin (n + 1)) : S :=
  (edgePoly θ i.castSucc).coeff (Finsupp.single i 1)

/-- The coefficient of `X_i` in the polynomial of the edge after the black strand `i`: the
parameter `u_n` for `i = n` and `t_{i,i+1}` otherwise. -/
noncomputable def edgeTail (i : Fin (n + 1)) : S :=
  (edgePoly θ i.succ).coeff (Finsupp.single i 1)

lemma edgeHead_zero : edgeHead θ 0 = θ.u 0 := by
  simp [edgeHead, edgePoly_zero, coeff_C_mul]

lemma edgeTail_last : edgeTail θ (Fin.last n) = θ.u (Fin.last n) := by
  simp [edgeTail, edgePoly_last, coeff_C_mul]

lemma edgeHead_succ (i : Fin n) :
    edgeHead θ i.succ = θ.t ⟨(i.succ, i.castSucc), (adj_castSucc_succ i).symm⟩ := by
  rw [edgeHead, edgePoly_succ_castSucc]
  simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj, Fin.castSucc_lt_succ.ne]

lemma edgeTail_castSucc (i : Fin n) :
    edgeTail θ i.castSucc = θ.t ⟨(i.castSucc, i.succ), adj_castSucc_succ i⟩ := by
  rw [edgeTail, Fin.succ_castSucc, edgePoly_succ_castSucc]
  simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj, Fin.castSucc_lt_succ.ne']

/-- The polynomial of the edge `0` is a multiple of the variable `X_0`. -/
lemma edgePoly_zero_eq : edgePoly θ 0 = C (edgeHead θ 0) * X 0 := by
  rw [edgeHead_zero, edgePoly_zero]

/-- The polynomial of the edge between the black strands `i` and `i + 1` involves their two
variables. -/
lemma edgePoly_succ_castSucc_eq (i : Fin n) :
    edgePoly θ i.succ.castSucc =
      C (edgeTail θ i.castSucc) * X i.castSucc + C (edgeHead θ i.succ) * X i.succ := by
  rw [edgeTail_castSucc, edgeHead_succ, edgePoly_succ_castSucc]

/-- The polynomial of the last edge is a multiple of the variable `X_n`. -/
lemma edgePoly_last_eq :
    edgePoly θ (Fin.last (n + 1)) = C (edgeTail θ (Fin.last n)) * X (Fin.last n) := by
  rw [edgeTail_last, edgePoly_last]

variable {θ}

lemma isUnit_edgeHead (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (i : Fin (n + 1)) :
    IsUnit (edgeHead θ i) := by
  cases i using Fin.cases with
  | zero => exact edgeHead_zero θ ▸ hu 0
  | succ i => exact edgeHead_succ θ i ▸ ht _

/-- The coefficient `edgeHead` is invertible in the polynomial ring if the parameters are units. -/
lemma C_inverse_edgeHead_mul_C (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (k : Fin (n + 1)) : C (Ring.inverse (edgeHead θ k)) * C (edgeHead θ k) =
      (1 : MvPolynomial (Fin (n + 1)) S) := by
  rw [← C_mul, Ring.inverse_mul_cancel _ (isUnit_edgeHead ht hu k), C_1]

lemma isUnit_edgeTail (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (i : Fin (n + 1)) :
    IsUnit (edgeTail θ i) := by
  cases i using Fin.lastCases with
  | last => exact edgeTail_last θ ▸ hu _
  | cast i => exact edgeTail_castSucc θ i ▸ ht _

variable (θ)

/-! ## The constant terms -/

/-- The edge polynomials have no constant term. -/
lemma constantCoeff_edgePoly (e : Fin (n + 2)) : constantCoeff (edgePoly θ e) = 0 := by
  cases e using Fin.cases with
  | zero => simp [edgePoly_zero_eq]
  | succ e =>
    cases e using Fin.lastCases with
    | last => simp [edgePoly_last_eq, Fin.succ_last]
    | cast i => rw [Fin.succ_castSucc, edgePoly_succ_castSucc_eq]; simp

/-- The transition polynomial from the cup object to itself through another object has no
constant term: it is the product of the polynomials of the reversed edges. -/
lemma constantCoeff_transitionPoly_cupObject {Z : KLRWObject (structureA n)}
    (hZ : Z ≠ cupObject n) :
    constantCoeff (transitionPoly θ (cupObject n) Z (cupObject n)) = 0 := by
  obtain ⟨e, -, he, -⟩ := exists_mem_reversedEdges_and_notMem hZ
  rw [transitionPoly_eq_prod, map_prod]
  exact Finset.prod_eq_zero (i := e) (by simp [Finset.mem_symmDiff, he])
    (constantCoeff_edgePoly θ e)

/-! ## The linear relation -/

/-- The coefficients of the linear relation between the edge polynomials: up to the sign
`(-1) ^ e`, the product of the coefficients `edgeHead` of the black strands before the edge `e`
and of the coefficients `edgeTail` of the black strands after it. -/
noncomputable def edgeCoeff (e : Fin (n + 2)) : S :=
  (-1) ^ e.val * (∏ i : Fin (n + 1) with i.val < e.val, edgeHead θ i) *
    ∏ i : Fin (n + 1) with e.val ≤ i.val, edgeTail θ i

/-- The two contributions to the coefficient of `X_i` in the linear relation cancel. -/
lemma edgeCoeff_castSucc_mul_add (i : Fin (n + 1)) :
    edgeCoeff θ i.castSucc * edgeHead θ i + edgeCoeff θ i.succ * edgeTail θ i = 0 := by
  have h₁ : Finset.univ.filter (fun j : Fin (n + 1) => j.val < i.succ.val) =
      insert i (Finset.univ.filter fun j => j.val < i.castSucc.val) := by grind
  have h₂ : Finset.univ.filter (fun j : Fin (n + 1) => i.castSucc.val ≤ j.val) =
      insert i (Finset.univ.filter fun j => i.succ.val ≤ j.val) := by grind
  rw [edgeCoeff, edgeCoeff, h₁, h₂, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Fin.val_succ, Fin.val_castSucc]
  ring

/-- An edge polynomial is the sum of a term in the variable of the black strand before the edge
and a term in the variable of the black strand after it, if these exist. -/
lemma edgePoly_eq_add (e : Fin (n + 2)) :
    edgePoly θ e =
      Fin.cases (motive := fun _ => MvPolynomial (Fin (n + 1)) S) 0
        (fun i => C (edgeTail θ i) * X i) e +
      Fin.lastCases (motive := fun _ => MvPolynomial (Fin (n + 1)) S) 0
        (fun i => C (edgeHead θ i) * X i) e := by
  cases e using Fin.cases with
  | zero => rw [← Fin.castSucc_zero, Fin.lastCases_castSucc]; simp [edgePoly_zero_eq]
  | succ e =>
    cases e using Fin.lastCases with
    | last => rw [Fin.cases_succ, Fin.succ_last, Fin.lastCases_last, edgePoly_last_eq, add_zero]
    | cast i => rw [Fin.cases_succ, Fin.succ_castSucc, Fin.lastCases_castSucc,
        edgePoly_succ_castSucc_eq]

/-- **The linear relation between the edge polynomials.** -/
theorem sum_edgeCoeff_mul_edgePoly : ∑ e, C (edgeCoeff θ e) * edgePoly θ e = 0 := by
  simp only [edgePoly_eq_add, mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := n + 1)]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
    zero_add, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← add_mul, ← C_add,
    add_comm (edgeCoeff θ _ * _), edgeCoeff_castSucc_mul_add, C_0, zero_mul]

variable {θ} in
/-- The coefficients of the linear relation are units if the parameters `t` and `u` are. -/
theorem isUnit_edgeCoeff (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (e : Fin (n + 2)) : IsUnit (edgeCoeff θ e) :=
  ((isUnit_neg_one.pow _).mul (IsUnit.prod_iff.2 fun i _ => isUnit_edgeHead ht hu i)).mul
    (IsUnit.prod_iff.2 fun i _ => isUnit_edgeTail ht hu i)

/-! ## The edge polynomials as variables -/

/-- The variable `X_k` as a polynomial in the first `n + 1` edge polynomials, which are the
variables of this polynomial. It has this meaning only if the parameters `t` and `u` are units. -/
noncomputable def edgeInv (k : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) S :=
  Fin.induction (motive := fun _ => MvPolynomial (Fin (n + 1)) S)
    (C (Ring.inverse (edgeHead θ 0)) * X 0)
    (fun i p => C (Ring.inverse (edgeHead θ i.succ)) *
      (X i.succ - C (edgeTail θ i.castSucc) * p)) k

lemma edgeInv_zero : edgeInv θ 0 = C (Ring.inverse (edgeHead θ 0)) * X 0 := rfl

lemma edgeInv_succ (i : Fin n) :
    edgeInv θ i.succ = C (Ring.inverse (edgeHead θ i.succ)) *
      (X i.succ - C (edgeTail θ i.castSucc) * edgeInv θ i.castSucc) := rfl

variable {θ} in
/-- Substituting `edgeInv` in the edge polynomials gives the variables. -/
lemma aeval_edgeInv_edgePoly (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (k : Fin (n + 1)) : aeval (edgeInv θ) (edgePoly θ k.castSucc) = X k := by
  have h := (mul_comm _ _).trans (C_inverse_edgeHead_mul_C ht hu k)
  cases k using Fin.cases with
  | zero => simp [edgePoly_zero_eq, edgeInv_zero, algebraMap_eq, ← mul_assoc, h]
  | succ i =>
    rw [edgePoly_succ_castSucc_eq, map_add, map_mul, map_mul, aeval_X, aeval_X, algHom_C,
      algHom_C, algebraMap_eq, edgeInv_succ, ← mul_assoc, h, one_mul, add_sub_cancel]

variable {θ} in
/-- Substituting the edge polynomials in `edgeInv` gives the variables. -/
lemma aeval_edgePoly_edgeInv (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (k : Fin (n + 1)) : aeval (fun j : Fin (n + 1) => edgePoly θ j.castSucc) (edgeInv θ k) =
      X k := by
  have h := C_inverse_edgeHead_mul_C ht hu
  induction k using Fin.induction with
  | zero => simp [edgePoly_zero_eq, edgeInv_zero, algebraMap_eq, ← mul_assoc, h]
  | succ i ih =>
    rw [edgeInv_succ, map_mul, map_sub, map_mul, ih, aeval_X, algHom_C, algHom_C, algebraMap_eq,
      edgePoly_succ_castSucc_eq, add_sub_cancel_left, ← mul_assoc, h, one_mul]

/-- **The edge polynomials as variables.** If the parameters `t` and `u` are units, the first
`n + 1` edge polynomials are the images of the variables under an automorphism of the polynomial
ring. -/
noncomputable def edgeAlgEquiv (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    MvPolynomial (Fin (n + 1)) S ≃ₐ[S] MvPolynomial (Fin (n + 1)) S :=
  AlgEquiv.ofAlgHom (aeval fun k => edgePoly θ k.castSucc) (aeval (edgeInv θ))
    (algHom_ext fun k => by
      rw [AlgHom.comp_apply, aeval_X, aeval_edgePoly_edgeInv ht hu, AlgHom.id_apply])
    (algHom_ext fun k => by
      rw [AlgHom.comp_apply, aeval_X, aeval_edgeInv_edgePoly ht hu, AlgHom.id_apply])

@[simp] lemma edgeAlgEquiv_X (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (k : Fin (n + 1)) : edgeAlgEquiv θ ht hu (X k) = edgePoly θ k.castSucc := by
  rw [edgeAlgEquiv, AlgEquiv.ofAlgHom_apply, aeval_X]

end KLRW.SlOmega1
