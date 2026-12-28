/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.Koszul

/-! # The operators of the commutative model, and their Clifford relations

Let `E` be a finite linearly ordered set and `R` a commutative ring. This file defines the
operators on the functions `x : Finset E × ℕ → R` from which the differential and the homotopies of
the commutative model of `KLRW/SlOmega1/Model.lean` are built. All cancellations of signs take
place in their relations. The operators in the first variable are defined on the functions on
`Finset E × κ` for an arbitrary type `κ`.

## Main definitions

* `Model.contractEdge e`, `Model.wedgeEdge e`: the contraction and the exterior multiplication at
  one edge, in the first variable.
* `Model.shift`, `Model.unshift`: the shift of the second variable and its right inverse.
* `Model.koszulPart a`, `Model.wedgePart w`: the combinations of the contractions and of the
  exterior multiplications with the coefficients `a` and `w`. In the first variable `koszulPart a`
  is the Koszul differential `Finset.koszulDiff a` (`Model.koszulPart_apply_mk`).

## Main statements

* `Model.contractEdge_contractEdge_add`, `Model.wedgeEdge_wedgeEdge_add`,
  `Model.contractEdge_wedgeEdge_add`: the relations of a Clifford algebra.
* `Model.koszulPart_koszulPart`, `Model.wedgePart_wedgePart`, `Model.koszulPart_wedgePart_add`:
  the same relations for the combinations.
-/

@[expose] public section

namespace KLRW.SlOmega1.Model

open Finset (koszulDiff koszulDiff_apply koszulDiff_koszulDiff koszulSign koszulSign_mul_add
  koszulSign_mul_koszulSign koszulSign_mul_self)

variable {R : Type*} [CommRing R] {E : Type*} [LinearOrder E] {κ : Type*}

/-! ## The elementary operators

The differential and the homotopies are combinations of the contractions and the exterior
multiplications at the single edges, which satisfy the relations of a Clifford algebra, and of the
shifts of the second variable. -/

/-- The contraction at the edge `e`: `(ι_e x) (J, j) = ± x (J ∪ {e}, j)` if `e ∉ J`, and `0`
otherwise. -/
def contractEdge (e : E) : (Finset E × κ → R) →ₗ[R] (Finset E × κ → R) where
  toFun x p := if e ∉ p.1 then koszulSign e p.1 • x (insert e p.1, p.2) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

lemma contractEdge_apply (e : E) (x : Finset E × κ → R) (p : Finset E × κ) :
    contractEdge e x p = if e ∉ p.1 then koszulSign e p.1 • x (insert e p.1, p.2) else 0 :=
  rfl

/-- The exterior multiplication with `ε_e`: `(ε_e x) (J, j) = ± x (J ∖ {e}, j)` if `e ∈ J`, and
`0` otherwise. -/
def wedgeEdge (e : E) : (Finset E × κ → R) →ₗ[R] (Finset E × κ → R) where
  toFun x p := if e ∈ p.1 then koszulSign e (p.1.erase e) • x (p.1.erase e, p.2) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

lemma wedgeEdge_apply (e : E) (x : Finset E × κ → R) (p : Finset E × κ) :
    wedgeEdge e x p =
      if e ∈ p.1 then koszulSign e (p.1.erase e) • x (p.1.erase e, p.2) else 0 :=
  rfl

lemma contractEdge_self (e : E) (x : Finset E × κ → R) :
    contractEdge e (contractEdge e x) = 0 := by
  funext p
  simp [contractEdge_apply]

lemma wedgeEdge_self (e : E) (x : Finset E × κ → R) : wedgeEdge e (wedgeEdge e x) = 0 := by
  funext p
  simp [wedgeEdge_apply]

/-- The contractions at two edges anticommute. -/
lemma contractEdge_contractEdge_add (e k : E) (x : Finset E × κ → R) :
    contractEdge e (contractEdge k x) + contractEdge k (contractEdge e x) = 0 := by
  rcases eq_or_ne e k with rfl | hek
  · rw [contractEdge_self, add_zero]
  funext ⟨J, j⟩
  by_cases he : e ∈ J
  · simp [contractEdge_apply, he]
  by_cases hk : k ∈ J
  · simp [contractEdge_apply, hk]
  simp only [Pi.add_apply, contractEdge_apply, Finset.mem_insert, he, hk, hek, hek.symm, or_self,
    not_false_eq_true, ite_true, smul_smul]
  rw [Finset.insert_comm, koszulSign_mul_koszulSign he hk hek, neg_smul, add_neg_cancel,
    Pi.zero_apply]

/-- The exterior multiplications at two edges anticommute. -/
lemma wedgeEdge_wedgeEdge_add (e k : E) (x : Finset E × κ → R) :
    wedgeEdge e (wedgeEdge k x) + wedgeEdge k (wedgeEdge e x) = 0 := by
  rcases eq_or_ne e k with rfl | hek
  · rw [wedgeEdge_self, add_zero]
  funext ⟨J, j⟩
  by_cases he : e ∈ J
  swap
  · simp [wedgeEdge_apply, he]
  by_cases hk : k ∈ J
  swap
  · simp [wedgeEdge_apply, hk]
  obtain ⟨K, heK, rfl⟩ : ∃ K, e ∉ K ∧ insert e K = J := ⟨_, J.notMem_erase e, J.insert_erase he⟩
  obtain ⟨L, hkL, rfl⟩ : ∃ L, k ∉ L ∧ insert k L = K :=
    ⟨_, K.notMem_erase k, K.insert_erase (Finset.mem_of_mem_insert_of_ne hk hek.symm)⟩
  have heL : e ∉ L := fun h => heK (Finset.mem_insert_of_mem h)
  simp only [Pi.add_apply, wedgeEdge_apply, Finset.mem_insert, true_or, or_true, ite_true,
    Finset.erase_insert heK, Finset.erase_insert hkL, Finset.erase_insert_of_ne hek,
    Finset.erase_insert heL, smul_smul]
  rw [mul_comm, koszulSign_mul_koszulSign heL hkL hek, mul_comm (koszulSign e L), neg_smul,
    neg_add_cancel, Pi.zero_apply]

/-- The contraction and the exterior multiplication at the same edge: the first case of the
Clifford relation `contractEdge_wedgeEdge_add`. -/
lemma contractEdge_wedgeEdge_self (e : E) (x : Finset E × κ → R) :
    contractEdge e (wedgeEdge e x) + wedgeEdge e (contractEdge e x) = x := by
  funext ⟨J, j⟩
  by_cases he : e ∈ J <;>
    simp [contractEdge_apply, wedgeEdge_apply, he, smul_smul, koszulSign_mul_self, -zsmul_eq_mul]

/-- The contraction and the exterior multiplication at two different edges anticommute. -/
lemma contractEdge_wedgeEdge_of_ne {e k : E} (hek : e ≠ k) (x : Finset E × κ → R) :
    contractEdge e (wedgeEdge k x) + wedgeEdge k (contractEdge e x) = 0 := by
  funext ⟨J, j⟩
  by_cases he : e ∈ J
  · simp [contractEdge_apply, wedgeEdge_apply, he, hek]
  by_cases hk : k ∈ J
  swap
  · simp [contractEdge_apply, wedgeEdge_apply, hk, hek.symm]
  obtain ⟨K, hkK, rfl⟩ : ∃ K, k ∉ K ∧ insert k K = J := ⟨_, J.notMem_erase k, J.insert_erase hk⟩
  have heK : e ∉ K := fun h => he (Finset.mem_insert_of_mem h)
  simp only [Pi.add_apply, contractEdge_apply, wedgeEdge_apply, he, not_false_eq_true, ite_true,
    Finset.mem_insert, true_or, or_true, Finset.erase_insert hkK, Finset.erase_insert_of_ne hek,
    heK, smul_smul]
  rw [← add_smul, koszulSign_mul_add heK hkK hek, zero_smul, Pi.zero_apply]

/-- The Clifford relation between the contractions and the exterior multiplications. -/
lemma contractEdge_wedgeEdge_add (e k : E) (x : Finset E × κ → R) :
    contractEdge e (wedgeEdge k x) + wedgeEdge k (contractEdge e x) = if e = k then x else 0 := by
  split_ifs with h
  · rw [h, contractEdge_wedgeEdge_self]
  · exact contractEdge_wedgeEdge_of_ne h x

section Shift

omit [LinearOrder E]

/-- The shift of the second variable: `(S x) (J, j) = x (J, j + 1)`. -/
def shift : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) :=
  LinearMap.funLeft R R fun p => (p.1, p.2 + 1)

lemma shift_apply (x : Finset E × ℕ → R) (p : Finset E × ℕ) : shift x p = x (p.1, p.2 + 1) :=
  rfl

/-- The right inverse of the shift: `(U x) (J, j) = x (J, j - 1)` if `0 < j`, and `0`
otherwise. -/
def unshift : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun x p := if 0 < p.2 then x (p.1, p.2 - 1) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma unshift_apply (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    unshift x p = if 0 < p.2 then x (p.1, p.2 - 1) else 0 :=
  rfl

lemma shift_unshift (x : Finset E × ℕ → R) : shift (unshift x) = x := by
  funext p
  simp [shift_apply, unshift_apply]

lemma unshift_shift_apply (x : Finset E × ℕ → R) {p : Finset E × ℕ} (hp : p.2 ≠ 0) :
    unshift (shift x) p = x p := by
  rw [unshift_apply, ite_eq_left (Nat.pos_of_ne_zero hp), shift_apply,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)]

end Shift

lemma shift_contractEdge (e : E) (x : Finset E × ℕ → R) :
    shift (contractEdge e x) = contractEdge e (shift x) :=
  rfl

lemma shift_wedgeEdge (e : E) (x : Finset E × ℕ → R) :
    shift (wedgeEdge e x) = wedgeEdge e (shift x) :=
  rfl

lemma unshift_contractEdge (e : E) (x : Finset E × ℕ → R) :
    unshift (contractEdge e x) = contractEdge e (unshift x) := by
  funext p
  simp only [unshift_apply, contractEdge_apply]
  split_ifs <;> simp

lemma unshift_wedgeEdge (e : E) (x : Finset E × ℕ → R) :
    unshift (wedgeEdge e x) = wedgeEdge e (unshift x) := by
  funext p
  simp only [unshift_apply, wedgeEdge_apply]
  split_ifs <;> simp

/-! ## Combinations of the elementary operators -/

variable [Fintype E]

/-- The Koszul differential of `a` in the variable `J`: the sum of the contractions at the edges
`e` with the coefficients `a e`. -/
def koszulPart (a : E → R) : (Finset E × κ → R) →ₗ[R] (Finset E × κ → R) :=
  ∑ e, a e • contractEdge e

/-- The exterior multiplication with `∑ e, w e * ε_e` in the variable `J`. -/
def wedgePart (w : E → R) : (Finset E × κ → R) →ₗ[R] (Finset E × κ → R) :=
  ∑ e, w e • wedgeEdge e

lemma koszulPart_apply (a : E → R) (x : Finset E × κ → R) :
    koszulPart a x = ∑ e, a e • contractEdge e x := by
  simp [koszulPart, LinearMap.sum_apply]

/-- For a fixed value of the second variable, `koszulPart a` is the Koszul differential of the
family `a`. -/
lemma koszulPart_apply_mk (a : E → R) (x : Finset E × κ → R) (J : Finset E) (j : κ) :
    koszulPart a x (J, j) = koszulDiff a (fun K => x (K, j)) J := by
  rw [koszulPart_apply, Finset.sum_apply, koszulDiff_apply,
    ← Finset.sum_subset (Finset.subset_univ Jᶜ) fun e _ he => ?_]
  · refine Finset.sum_congr rfl fun e he => ?_
    simp [contractEdge_apply, Finset.mem_compl.1 he, mul_left_comm]
  · simp [contractEdge_apply, Finset.notMem_compl.1 he]

lemma wedgePart_apply (w : E → R) (x : Finset E × κ → R) :
    wedgePart w x = ∑ e, w e • wedgeEdge e x := by
  simp [wedgePart, LinearMap.sum_apply]

lemma shift_koszulPart (a : E → R) (x : Finset E × ℕ → R) :
    shift (koszulPart a x) = koszulPart a (shift x) := by
  simp only [koszulPart_apply, map_sum, map_smul, shift_contractEdge]

lemma shift_wedgePart (w : E → R) (x : Finset E × ℕ → R) :
    shift (wedgePart w x) = wedgePart w (shift x) := by
  simp only [wedgePart_apply, map_sum, map_smul, shift_wedgeEdge]

lemma unshift_koszulPart (a : E → R) (x : Finset E × ℕ → R) :
    unshift (koszulPart a x) = koszulPart a (unshift x) := by
  simp only [koszulPart_apply, map_sum, map_smul, unshift_contractEdge]

lemma unshift_wedgePart (w : E → R) (x : Finset E × ℕ → R) :
    unshift (wedgePart w x) = wedgePart w (unshift x) := by
  simp only [wedgePart_apply, map_sum, map_smul, unshift_wedgeEdge]

lemma koszulPart_contractEdge_add (a : E → R) (f : E) (x : Finset E × κ → R) :
    koszulPart a (contractEdge f x) + contractEdge f (koszulPart a x) = 0 := by
  simp only [koszulPart_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add,
    contractEdge_contractEdge_add, smul_zero, Finset.sum_const_zero]

lemma koszulPart_wedgeEdge_add (a : E → R) (g : E) (x : Finset E × κ → R) :
    koszulPart a (wedgeEdge g x) + wedgeEdge g (koszulPart a x) = a g • x := by
  simp [koszulPart_apply, ← Finset.sum_add_distrib, ← smul_add, contractEdge_wedgeEdge_add]

lemma wedgePart_contractEdge_add (w : E → R) (f : E) (x : Finset E × κ → R) :
    wedgePart w (contractEdge f x) + contractEdge f (wedgePart w x) = w f • x := by
  rw [add_comm]
  simp [wedgePart_apply, ← Finset.sum_add_distrib, ← smul_add, contractEdge_wedgeEdge_add]

lemma koszulPart_koszulPart (a : E → R) (x : Finset E × κ → R) :
    koszulPart a (koszulPart a x) = 0 := by
  funext ⟨J, j⟩
  simp only [koszulPart_apply_mk]
  exact congrFun (koszulDiff_koszulDiff a _) J

lemma wedgePart_wedgePart (w : E → R) (x : Finset E × κ → R) :
    wedgePart w (wedgePart w x) = 0 := by
  rw [wedgePart_apply, wedgePart_apply]
  exact LinearMap.sum_smul_sum_smul_eq_zero _ wedgeEdge_self wedgeEdge_wedgeEdge_add w x

lemma koszulPart_wedgePart_add (a w : E → R) (x : Finset E × κ → R) :
    koszulPart a (wedgePart w x) + wedgePart w (koszulPart a x) = (∑ e, w e * a e) • x := by
  simp only [wedgePart_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add,
    koszulPart_wedgeEdge_add, smul_smul, Finset.sum_smul]

end KLRW.SlOmega1.Model
