/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.Koszul

/-! # The commutative model of the resolution of the cup module for `sl_n` and `ω₁`

Let `E` be a finite linearly ordered set (the edges of a path), `R` a commutative ring and
`a`, `b`, `c : E → R`. This file studies a complex of free `R`-modules that describes, at every
object `Y`, the morphisms from `Y` into the resolution of the cup module of
`KLRW/SlOmega1/Complex.lean`. It is pure commutative algebra and does not mention KLRW algebras.

The elements are the functions `x` on the pairs `(J, j)` of a set `J` of edges and a number
`j`. The differential `Model.diff a b c` is the sum of the Koszul differential of `a` in the
variable `J` and of the exterior multiplication with `∑ e, c e * b e * ε_e`, which lowers `j`:

`(D x) (J, j) = ∑_{e ∉ J} ± a e * x (J ∪ {e}, j) + ∑_{e ∈ J} ± c e * b e * x (J ∖ {e}, j + 1)`.

It squares to zero if `∑ e, c e * (a e * b e) = 0` (`Model.diff_diff`).

## Main definitions

* `Model.diff a b c`: the differential.
* `Model.contractEdge e`, `Model.wedgeEdge e`: the contraction and the exterior multiplication at
  a single edge. They satisfy the Clifford relations, which contain all cancellations of signs.
* `Model.shift`, `Model.unshift`: the shift of the variable `j` and its right inverse.
* `Model.koszulPart a`, `Model.wedgePart w`: the Koszul differential of `a` and the exterior
  multiplication with `∑ e, w e * ε_e`. The differential is
  `koszulPart a x + wedgePart (c * b) (shift x)` (`Model.diff_eq_koszulPart_add_wedgePart`).
* `Model.homotopy f u`: the homotopy that inverts the component `c f * b f` of the exterior
  multiplication, for an edge `f` with `c f * b f * u = 1`.
* `Model.projection a b c f u`: `1 - D H - H D`. It is a chain map onto the functions that vanish
  outside the pairs `(J, 0)` with `f ∉ J`, where the differential is the Koszul differential of
  `a` on the edges other than `f`.
* `Model.wedgeHomotopy f g`: the exterior multiplication with `ε_g` on these functions. It is a
  contracting homotopy there if `a g = 1`.
* `Model.contraction a b c f u g`: the resulting contracting homotopy of the whole complex.
* `Model.IsTruncated m x`, `Model.IsConcentrated k x`, `Model.IsReduced f x`: `x` vanishes
  at the pairs with `m < |J| + j`, with `|J| + 2 j ≠ k`, and outside the pairs `(J, 0)` with
  `f ∉ J`.
* `Model.koszulRestrict emb`, `Model.koszulExtend emb f`: the passage between the functions on
  the sets of edges other than `f` and the functions on the pairs.

## Main statements

* `Model.diff_diff`: the differential squares to zero.
* `Model.isReduced_projection`: the projection takes values in the reduced functions.
* `Model.diff_contraction_add`: the contracting homotopy, if `a g = 1` for an edge `g ≠ f`.
* `Model.koszulRestrict_diff`, `Model.diff_koszulExtend`: on the reduced functions the
  differential is the Koszul differential of `a` on the edges other than `f`.
-/

@[expose] public section

namespace KLRW.SlOmega1.Model

open MvPolynomial (koszulSign koszulSign_mul_koszulSign)

variable {R : Type*} [CommRing R] {E : Type*} [LinearOrder E] [Fintype E]

/-! ## The differential -/

/-- The differential of the model: the Koszul differential of `a` in the set of edges, plus the
exterior multiplication with `∑ e, c e * b e * ε_e`, which takes the second variable from `j + 1`
to `j`. -/
def diff (a b c : E → R) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun x p := ∑ e ∈ p.1ᶜ, koszulSign e p.1 • (a e * x (insert e p.1, p.2)) +
    ∑ e ∈ p.1, koszulSign e (p.1.erase e) • (c e * b e * x (p.1.erase e, p.2 + 1))
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum,
      mul_smul_comm, mul_left_comm]

lemma diff_apply (a b c : E → R) (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    diff a b c x p = ∑ e ∈ p.1ᶜ, koszulSign e p.1 • (a e * x (insert e p.1, p.2)) +
      ∑ e ∈ p.1, koszulSign e (p.1.erase e) • (c e * b e * x (p.1.erase e, p.2 + 1)) :=
  rfl

/-! ## The elementary operators

The differential and the homotopies are combinations of the contractions and the exterior
multiplications at the single edges, which satisfy the relations of a Clifford algebra, and of the
shifts of the second variable. All cancellations of signs take place in these relations. -/

section Elementary

omit [Fintype E]

/-- The contraction at the edge `e`: `(ι_e x) (J, j) = ± x (J ∪ {e}, j)` if `e ∉ J`, and `0`
otherwise. -/
def contractEdge (e : E) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun x p := if e ∉ p.1 then koszulSign e p.1 • x (insert e p.1, p.2) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

lemma contractEdge_apply (e : E) (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    contractEdge e x p = if e ∉ p.1 then koszulSign e p.1 • x (insert e p.1, p.2) else 0 :=
  rfl

/-- The exterior multiplication with `ε_e`: `(ε_e x) (J, j) = ± x (J ∖ {e}, j)` if `e ∈ J`, and
`0` otherwise. -/
def wedgeEdge (e : E) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun x p := if e ∈ p.1 then koszulSign e (p.1.erase e) • x (p.1.erase e, p.2) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

lemma wedgeEdge_apply (e : E) (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    wedgeEdge e x p =
      if e ∈ p.1 then koszulSign e (p.1.erase e) • x (p.1.erase e, p.2) else 0 :=
  rfl

lemma koszulSign_mul_self (e : E) (J : Finset E) : koszulSign e J * koszulSign e J = 1 := by
  rw [koszulSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The signs of contracting `e` and multiplying with `ε_k` in either order are opposite. -/
lemma koszulSign_mul_add {e k : E} {K : Finset E} (he : e ∉ K) (hk : k ∉ K) (hek : e ≠ k) :
    koszulSign e (insert k K) * koszulSign k (insert e K) + koszulSign k K * koszulSign e K =
      0 := by
  rcases lt_or_gt_of_ne hek with h | h
  · rw [MvPolynomial.koszulSign_insert_of_gt h, MvPolynomial.koszulSign_insert_of_lt he h]
    ring
  · rw [MvPolynomial.koszulSign_insert_of_lt hk h, MvPolynomial.koszulSign_insert_of_gt h]
    ring

lemma contractEdge_self (e : E) (x : Finset E × ℕ → R) :
    contractEdge e (contractEdge e x) = 0 := by
  funext p
  simp [contractEdge_apply]

lemma wedgeEdge_self (e : E) (x : Finset E × ℕ → R) : wedgeEdge e (wedgeEdge e x) = 0 := by
  funext p
  simp [wedgeEdge_apply]

/-- The contractions at two edges anticommute. -/
lemma contractEdge_contractEdge_add (e k : E) (x : Finset E × ℕ → R) :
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
lemma wedgeEdge_wedgeEdge_add (e k : E) (x : Finset E × ℕ → R) :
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

lemma contractEdge_wedgeEdge_self (e : E) (x : Finset E × ℕ → R) :
    contractEdge e (wedgeEdge e x) + wedgeEdge e (contractEdge e x) = x := by
  funext ⟨J, j⟩
  by_cases he : e ∈ J
  · simp [contractEdge_apply, wedgeEdge_apply, he, smul_smul, koszulSign_mul_self,
      -zsmul_eq_mul]
  · simp [contractEdge_apply, wedgeEdge_apply, he, smul_smul, koszulSign_mul_self,
      -zsmul_eq_mul]

lemma contractEdge_wedgeEdge_of_ne {e k : E} (hek : e ≠ k) (x : Finset E × ℕ → R) :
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
lemma contractEdge_wedgeEdge_add (e k : E) (x : Finset E × ℕ → R) :
    contractEdge e (wedgeEdge k x) + wedgeEdge k (contractEdge e x) = if e = k then x else 0 := by
  split_ifs with h
  · rw [h, contractEdge_wedgeEdge_self]
  · exact contractEdge_wedgeEdge_of_ne h x

omit [LinearOrder E]

/-- The shift of the second variable: `(S x) (J, j) = x (J, j + 1)`. -/
def shift : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun x p := x (p.1, p.2 + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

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

variable [LinearOrder E]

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

end Elementary

/-! ## The two parts of the differential -/

/-- The Koszul differential of `a` in the variable `J`: the sum of the contractions at the edges
`e` with the coefficients `a e`. -/
def koszulPart (a : E → R) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) :=
  ∑ e, a e • contractEdge e

/-- The exterior multiplication with `∑ e, w e * ε_e` in the variable `J`. -/
def wedgePart (w : E → R) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) :=
  ∑ e, w e • wedgeEdge e

lemma koszulPart_apply (a : E → R) (x : Finset E × ℕ → R) :
    koszulPart a x = ∑ e, a e • contractEdge e x := by
  simp [koszulPart, LinearMap.sum_apply]

lemma wedgePart_apply (w : E → R) (x : Finset E × ℕ → R) :
    wedgePart w x = ∑ e, w e • wedgeEdge e x := by
  simp [wedgePart, LinearMap.sum_apply]

lemma diff_eq_koszulPart_add_wedgePart (a b c : E → R) (x : Finset E × ℕ → R) :
    diff a b c x = koszulPart a x + wedgePart (fun e => c e * b e) (shift x) := by
  funext p
  rw [diff_apply, koszulPart_apply, wedgePart_apply, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]
  congr 1
  · rw [← Finset.sum_subset (Finset.subset_univ p.1ᶜ) fun e _ he => ?_]
    · refine Finset.sum_congr rfl fun e he => ?_
      simp [contractEdge_apply, Finset.mem_compl.1 he, mul_left_comm]
    · simp [contractEdge_apply, Finset.notMem_compl.1 he]
  · rw [← Finset.sum_subset (Finset.subset_univ p.1) fun e _ he => ?_]
    · refine Finset.sum_congr rfl fun e he => ?_
      simp [wedgeEdge_apply, shift_apply, he, mul_left_comm]
    · simp [wedgeEdge_apply, he]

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

lemma koszulPart_contractEdge_add (a : E → R) (f : E) (x : Finset E × ℕ → R) :
    koszulPart a (contractEdge f x) + contractEdge f (koszulPart a x) = 0 := by
  simp only [koszulPart_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add,
    contractEdge_contractEdge_add, smul_zero, Finset.sum_const_zero]

lemma koszulPart_wedgeEdge_add (a : E → R) (g : E) (x : Finset E × ℕ → R) :
    koszulPart a (wedgeEdge g x) + wedgeEdge g (koszulPart a x) = a g • x := by
  simp [koszulPart_apply, ← Finset.sum_add_distrib, ← smul_add, contractEdge_wedgeEdge_add]

lemma wedgePart_contractEdge_add (w : E → R) (f : E) (x : Finset E × ℕ → R) :
    wedgePart w (contractEdge f x) + contractEdge f (wedgePart w x) = w f • x := by
  rw [add_comm]
  simp [wedgePart_apply, ← Finset.sum_add_distrib, ← smul_add, contractEdge_wedgeEdge_add]

/-- The square of a linear combination of anticommuting operators of square zero is zero. -/
lemma sum_smul_sum_smul_eq_zero {M : Type*} [AddCommGroup M] [Module R M] (T : E → M →ₗ[R] M)
    (hT : ∀ e x, T e (T e x) = 0) (hTT : ∀ e k x, T e (T k x) + T k (T e x) = 0) (a : E → R)
    (x : M) : ∑ e, a e • T e (∑ k, a k • T k x) = 0 := by
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun e he => (Finset.sum_erase _ ?_).symm).trans
    (Finset.sum_sum_erase_eq_zero_of_antisymm _ (fun e k => a e • a k • T e (T k x))
      fun e _ k _ _ => ?_)
  · rw [hT, smul_zero, smul_zero]
  · rw [eq_neg_iff_add_eq_zero, smul_comm, ← smul_add, ← smul_add, hTT, smul_zero, smul_zero]

lemma koszulPart_koszulPart (a : E → R) (x : Finset E × ℕ → R) :
    koszulPart a (koszulPart a x) = 0 := by
  rw [koszulPart_apply, koszulPart_apply]
  exact sum_smul_sum_smul_eq_zero _ contractEdge_self contractEdge_contractEdge_add a x

lemma wedgePart_wedgePart (w : E → R) (x : Finset E × ℕ → R) :
    wedgePart w (wedgePart w x) = 0 := by
  rw [wedgePart_apply, wedgePart_apply]
  exact sum_smul_sum_smul_eq_zero _ wedgeEdge_self wedgeEdge_wedgeEdge_add w x

lemma koszulPart_wedgePart_add (a w : E → R) (x : Finset E × ℕ → R) :
    koszulPart a (wedgePart w x) + wedgePart w (koszulPart a x) = (∑ e, w e * a e) • x := by
  simp only [wedgePart_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add,
    koszulPart_wedgeEdge_add, smul_smul, Finset.sum_smul]

/-- **The differential of the model squares to zero** if `∑ e, c e * (a e * b e) = 0`. -/
theorem diff_diff {a b c : E → R} (h : ∑ e, c e * (a e * b e) = 0) (x : Finset E × ℕ → R) :
    diff a b c (diff a b c x) = 0 := by
  have hw : ∑ e, c e * b e * a e = 0 := by
    rw [← h]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [diff_eq_koszulPart_add_wedgePart, map_add, shift_koszulPart, shift_wedgePart,
    koszulPart_koszulPart, wedgePart_wedgePart, zero_add, add_zero]
  rw [add_comm, koszulPart_wedgePart_add, hw, zero_smul]

/-! ## Truncated and concentrated functions -/

/-- The function `x` vanishes at the pairs `(J, j)` with `m < |J| + j`. -/
def IsTruncated (m : ℕ) (x : Finset E × ℕ → R) : Prop :=
  ∀ p : Finset E × ℕ, m < p.1.card + p.2 → x p = 0

/-- The function `x` vanishes at the pairs `(J, j)` with `|J| + 2 j ≠ k`: it has degree `k`. -/
def IsConcentrated (k : ℕ) (x : Finset E × ℕ → R) : Prop :=
  ∀ p : Finset E × ℕ, p.1.card + 2 * p.2 ≠ k → x p = 0

/-- The function `x` vanishes outside the pairs `(J, 0)` with `f ∉ J`. -/
def IsReduced (f : E) (x : Finset E × ℕ → R) : Prop :=
  ∀ p : Finset E × ℕ, ¬ (p.2 = 0 ∧ f ∉ p.1) → x p = 0

lemma isTruncated_diff (a b c : E → R) {m : ℕ} {x : Finset E × ℕ → R} (hx : IsTruncated m x) :
    IsTruncated m (diff a b c x) := by
  intro p hp
  rw [diff_apply, Finset.sum_eq_zero fun e he => ?_, Finset.sum_eq_zero fun e he => ?_, add_zero]
  · have := Finset.card_erase_add_one he
    rw [hx _ (by dsimp only; omega), mul_zero, smul_zero]
  · have := Finset.card_insert_of_notMem (Finset.mem_compl.1 he)
    rw [hx _ (by dsimp only; omega), mul_zero, smul_zero]

/-- The differential lowers the degree by one. -/
lemma diff_apply_eq_zero_of_isConcentrated (a b c : E → R) {k : ℕ} {x : Finset E × ℕ → R}
    (hx : IsConcentrated k x) {p : Finset E × ℕ} (hp : p.1.card + 2 * p.2 + 1 ≠ k) :
    diff a b c x p = 0 := by
  rw [diff_apply, Finset.sum_eq_zero fun e he => ?_, Finset.sum_eq_zero fun e he => ?_, add_zero]
  · have := Finset.card_erase_add_one he
    rw [hx _ (by dsimp only; omega), mul_zero, smul_zero]
  · have := Finset.card_insert_of_notMem (Finset.mem_compl.1 he)
    rw [hx _ (by dsimp only; omega), mul_zero, smul_zero]

/-- On the reduced functions only the Koszul part of the differential is not zero. -/
lemma diff_apply_of_isReduced (a b c : E → R) {f : E} {x : Finset E × ℕ → R}
    (hx : IsReduced f x) (p : Finset E × ℕ) :
    diff a b c x p = ∑ e ∈ p.1ᶜ, koszulSign e p.1 • (a e * x (insert e p.1, p.2)) := by
  rw [diff_apply, add_eq_left]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [hx _ fun h => Nat.succ_ne_zero _ h.1, mul_zero, smul_zero]

lemma diff_eq_koszulPart_of_isReduced (a b c : E → R) {f : E} {x : Finset E × ℕ → R}
    (hx : IsReduced f x) : diff a b c x = koszulPart a x := by
  have h : shift x = 0 := funext fun p => hx _ fun h => Nat.succ_ne_zero _ h.1
  rw [diff_eq_koszulPart_add_wedgePart, h, map_zero, add_zero]

lemma isReduced_diff (a b c : E → R) {f : E} {x : Finset E × ℕ → R} (hx : IsReduced f x) :
    IsReduced f (diff a b c x) := by
  intro p hp
  rw [diff_apply_of_isReduced a b c hx]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h : x (insert e p.1, p.2) = 0 :=
    hx _ fun h => hp ⟨h.1, fun hf => h.2 (Finset.mem_insert_of_mem hf)⟩
  rw [h, mul_zero, smul_zero]

/-! ## The first homotopy and the projection -/

/-- The homotopy that inverts the component at the edge `f` of the exterior multiplication:
`(H x) (J, j) = ± u * x (J ∪ {f}, j - 1)` if `f ∉ J` and `0 < j`, and `0` otherwise. -/
def homotopy (f : E) (u : R) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun x p :=
    if f ∉ p.1 ∧ 0 < p.2 then koszulSign f p.1 • (u * x (insert f p.1, p.2 - 1)) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add]
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

omit [Fintype E] in
lemma homotopy_apply (f : E) (u : R) (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    homotopy f u x p =
      if f ∉ p.1 ∧ 0 < p.2 then koszulSign f p.1 • (u * x (insert f p.1, p.2 - 1)) else 0 :=
  rfl

omit [Fintype E] in
lemma isTruncated_homotopy (f : E) (u : R) {m : ℕ} {x : Finset E × ℕ → R}
    (hx : IsTruncated m x) : IsTruncated m (homotopy f u x) := by
  intro p hp
  rw [homotopy_apply]
  split_ifs with h
  · have := Finset.card_insert_of_notMem h.1
    rw [hx _ (by dsimp only; omega), mul_zero, smul_zero]
  · rfl

omit [Fintype E] in
/-- The homotopy raises the degree by one. -/
lemma homotopy_apply_eq_zero_of_isConcentrated (f : E) (u : R) {k : ℕ}
    {x : Finset E × ℕ → R} (hx : IsConcentrated k x) {p : Finset E × ℕ}
    (hp : p.1.card + 2 * p.2 ≠ k + 1) : homotopy f u x p = 0 := by
  rw [homotopy_apply]
  split_ifs with h
  · have := Finset.card_insert_of_notMem h.1
    rw [hx _ (by dsimp only; omega), mul_zero, smul_zero]
  · rfl

/-- The projection `1 - D H - H D` of the model onto the reduced functions. -/
def projection (a b c : E → R) (f : E) (u : R) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) :=
  LinearMap.id - diff a b c ∘ₗ homotopy f u - homotopy f u ∘ₗ diff a b c

lemma projection_apply (a b c : E → R) (f : E) (u : R) (x : Finset E × ℕ → R) :
    projection a b c f u x =
      x - diff a b c (homotopy f u x) - homotopy f u (diff a b c x) :=
  rfl

omit [Fintype E] in
lemma homotopy_eq_contractEdge (f : E) (u : R) (x : Finset E × ℕ → R) :
    homotopy f u x = u • contractEdge f (unshift x) := by
  funext p
  simp only [homotopy_apply, Pi.smul_apply, contractEdge_apply, unshift_apply, ite_and]
  split_ifs <;> simp [mul_left_comm]

lemma diff_homotopy_add (a b c : E → R) (f : E) (u : R) (x : Finset E × ℕ → R) :
    diff a b c (homotopy f u x) + homotopy f u (diff a b c x) + projection a b c f u x = x := by
  rw [projection_apply]
  abel

/-- A formula for the projection in which only the values of `x` at the pairs `(J, 0)` occur. -/
lemma projection_eq_contractEdge {a b c : E → R} {f : E} {u : R} (hu : c f * b f * u = 1)
    (x : Finset E × ℕ → R) :
    projection a b c f u x =
      u • contractEdge f (wedgePart (fun e => c e * b e) (x - unshift (shift x))) := by
  have h₁ := koszulPart_contractEdge_add a f (unshift x)
  have h₂ := congrArg (u • ·) (wedgePart_contractEdge_add (fun e => c e * b e) f x)
  simp only [smul_smul, mul_comm u, hu, one_smul] at h₂
  simp only [projection_apply, homotopy_eq_contractEdge, diff_eq_koszulPart_add_wedgePart, map_add,
    map_sub, map_smul, shift_contractEdge, shift_unshift, unshift_koszulPart, unshift_wedgePart,
    eq_neg_of_add_eq_zero_left h₁]
  nth_rw 1 [← h₂]
  module

/-- **The projection takes values in the reduced functions**, if `u` is inverse to
`c f * b f`. -/
theorem isReduced_projection {a b c : E → R} {f : E} {u : R} (hu : c f * b f * u = 1)
    (x : Finset E × ℕ → R) : IsReduced f (projection a b c f u x) := by
  intro p hp
  rw [projection_eq_contractEdge hu, Pi.smul_apply, contractEdge_apply]
  split_ifs with hf
  · exact smul_zero u
  · have h (J : Finset E) : (x - unshift (shift x)) (J, p.2) = 0 :=
      sub_eq_zero.2 (unshift_shift_apply x (p := (J, p.2)) fun h => hp ⟨h, hf⟩).symm
    generalize x - unshift (shift x) = z at h
    simp [wedgePart_apply, wedgeEdge_apply, h]

/-- The projection is a chain map. -/
theorem projection_diff {a b c : E → R} (h : ∑ e, c e * (a e * b e) = 0) (f : E) (u : R)
    (x : Finset E × ℕ → R) :
    projection a b c f u (diff a b c x) = diff a b c (projection a b c f u x) := by
  simp only [projection_apply, map_sub, diff_diff h, map_zero, sub_zero]

lemma isTruncated_projection (a b c : E → R) (f : E) (u : R) {m : ℕ} {x : Finset E × ℕ → R}
    (hx : IsTruncated m x) : IsTruncated m (projection a b c f u x) := by
  intro p hp
  rw [projection_apply, Pi.sub_apply, Pi.sub_apply, hx p hp,
    isTruncated_diff a b c (isTruncated_homotopy f u hx) p hp,
    isTruncated_homotopy f u (isTruncated_diff a b c hx) p hp, sub_zero, sub_zero]

lemma homotopy_diff_apply_eq_zero_of_isConcentrated (a b c : E → R) (f : E) (u : R) {k : ℕ}
    {x : Finset E × ℕ → R} (hx : IsConcentrated k x) {p : Finset E × ℕ}
    (hp : p.1.card + 2 * p.2 ≠ k) : homotopy f u (diff a b c x) p = 0 := by
  cases k with
  | zero =>
    have h : diff a b c x = 0 :=
      funext fun q => diff_apply_eq_zero_of_isConcentrated a b c hx (Nat.succ_ne_zero _)
    rw [h, map_zero, Pi.zero_apply]
  | succ k =>
    exact homotopy_apply_eq_zero_of_isConcentrated f u (fun q hq =>
      diff_apply_eq_zero_of_isConcentrated a b c hx (by omega)) hp

/-- The projection preserves the degree. -/
lemma isConcentrated_projection (a b c : E → R) (f : E) (u : R) {k : ℕ}
    {x : Finset E × ℕ → R} (hx : IsConcentrated k x) :
    IsConcentrated k (projection a b c f u x) := by
  intro p hp
  have hH : IsConcentrated (k + 1) (homotopy f u x) := fun q hq =>
    homotopy_apply_eq_zero_of_isConcentrated f u hx hq
  rw [projection_apply, Pi.sub_apply, Pi.sub_apply, hx p hp,
    diff_apply_eq_zero_of_isConcentrated a b c hH (by omega),
    homotopy_diff_apply_eq_zero_of_isConcentrated a b c f u hx hp, sub_zero, sub_zero]

/-! ## The second homotopy and the contraction -/

/-- The exterior multiplication with `ε_g` on the reduced functions:
`(G x) (J, 0) = ± x (J ∖ {g}, 0)` if `g ∈ J` and `f ∉ J`, and `0` at all other pairs. -/
def wedgeHomotopy (f g : E) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun x p :=
    if p.2 = 0 ∧ g ∈ p.1 ∧ f ∉ p.1 then koszulSign g (p.1.erase g) • x (p.1.erase g, 0) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [mul_left_comm]

omit [Fintype E] in
lemma wedgeHomotopy_apply (f g : E) (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    wedgeHomotopy f g x p =
      if p.2 = 0 ∧ g ∈ p.1 ∧ f ∉ p.1 then koszulSign g (p.1.erase g) • x (p.1.erase g, 0)
      else 0 :=
  rfl

omit [LinearOrder E] in
/-- A reduced function is truncated: its sets of edges do not contain `f`. -/
lemma IsReduced.isTruncated {f : E} {x : Finset E × ℕ → R} (hx : IsReduced f x) {m : ℕ}
    (hm : Fintype.card E ≤ m + 1) : IsTruncated m x := by
  intro p hp
  refine hx p fun h => ?_
  have := Finset.card_lt_univ_of_notMem h.2
  omega

omit [Fintype E] in
lemma isReduced_wedgeHomotopy (f g : E) (x : Finset E × ℕ → R) :
    IsReduced f (wedgeHomotopy f g x) := fun _ hp =>
  ite_eq_right fun h => hp ⟨h.1, h.2.2⟩

omit [Fintype E] in
lemma wedgeHomotopy_eq_wedgeEdge {f g : E} (hgf : g ≠ f) {x : Finset E × ℕ → R}
    (hx : IsReduced f x) : wedgeHomotopy f g x = wedgeEdge g x := by
  funext ⟨J, j⟩
  rw [wedgeHomotopy_apply, wedgeEdge_apply]
  by_cases h : j = 0 ∧ f ∉ J
  · simp [h]
  · rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩, hx _ (by simpa [hgf.symm] using h), smul_zero,
      ite_self]

/-- A function in the image of the second homotopy is truncated: its sets of edges do not
contain `f`. -/
lemma isTruncated_wedgeHomotopy (f g : E) {m : ℕ} (hm : Fintype.card E ≤ m + 1)
    (x : Finset E × ℕ → R) : IsTruncated m (wedgeHomotopy f g x) :=
  (isReduced_wedgeHomotopy f g x).isTruncated hm

/-- On the reduced functions the exterior multiplication with `ε_g` is a contracting homotopy
if `a g = 1`. -/
theorem diff_wedgeHomotopy_add {a : E → R} (b c : E → R) {f g : E} (hg : a g = 1)
    (hgf : g ≠ f) {x : Finset E × ℕ → R} (hx : IsReduced f x) :
    diff a b c (wedgeHomotopy f g x) + wedgeHomotopy f g (diff a b c x) = x := by
  rw [diff_eq_koszulPart_of_isReduced a b c (isReduced_wedgeHomotopy f g x),
    wedgeHomotopy_eq_wedgeEdge hgf hx, wedgeHomotopy_eq_wedgeEdge hgf (isReduced_diff a b c hx),
    diff_eq_koszulPart_of_isReduced a b c hx, koszulPart_wedgeEdge_add, hg, one_smul]

/-- The contracting homotopy of the model, for an edge `f` with `c f * b f * u = 1` and an edge
`g ≠ f` with `a g = 1`. -/
def contraction (a b c : E → R) (f : E) (u : R) (g : E) :
    (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) :=
  homotopy f u + wedgeHomotopy f g ∘ₗ projection a b c f u

lemma contraction_apply (a b c : E → R) (f : E) (u : R) (g : E) (x : Finset E × ℕ → R) :
    contraction a b c f u g x =
      homotopy f u x + wedgeHomotopy f g (projection a b c f u x) :=
  rfl

/-- **The model is contractible** if `a g = 1` for an edge `g` other than an edge `f` at which
`c f * b f` is invertible. -/
theorem diff_contraction_add {a b c : E → R} (h : ∑ e, c e * (a e * b e) = 0) {f g : E} {u : R}
    (hu : c f * b f * u = 1) (hg : a g = 1) (hgf : g ≠ f) (x : Finset E × ℕ → R) :
    diff a b c (contraction a b c f u g x) + contraction a b c f u g (diff a b c x) = x := by
  rw [contraction_apply, contraction_apply, projection_diff h, map_add, add_add_add_comm,
    diff_wedgeHomotopy_add b c hg hgf (isReduced_projection hu x), diff_homotopy_add]

lemma isTruncated_contraction (a b c : E → R) (f : E) (u : R) (g : E) {m : ℕ}
    (hm : Fintype.card E ≤ m + 1) {x : Finset E × ℕ → R} (hx : IsTruncated m x) :
    IsTruncated m (contraction a b c f u g x) := by
  intro p hp
  rw [contraction_apply, Pi.add_apply, isTruncated_homotopy f u hx p hp,
    isTruncated_wedgeHomotopy f g hm _ p hp, add_zero]

/-! ## The reduced functions and the Koszul complex -/

section Koszul

variable {σ : Type*} [LinearOrder σ] [Fintype σ] (emb : σ ↪o E)

/-- The restriction of a function on the pairs to the sets of edges in the image of `emb`:
`J ↦ x (emb J, 0)`. -/
def koszulRestrict : (Finset E × ℕ → R) →ₗ[R] (Finset σ → R) where
  toFun x J := x (J.map emb.toEmbedding, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype E] [Fintype σ] in
lemma koszulRestrict_apply (x : Finset E × ℕ → R) (J : Finset σ) :
    koszulRestrict emb x J = x (J.map emb.toEmbedding, 0) :=
  rfl

/-- The extension of a function on the sets of the edges in the image of `emb` to the pairs, by
zero outside the pairs `(J, 0)` with `f ∉ J`. -/
def koszulExtend (f : E) : (Finset σ → R) →ₗ[R] (Finset E × ℕ → R) where
  toFun y p := if p.2 = 0 ∧ f ∉ p.1 then y (Finset.univ.filter fun k => emb k ∈ p.1) else 0
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype E] in
lemma koszulExtend_apply (f : E) (y : Finset σ → R) (p : Finset E × ℕ) :
    koszulExtend emb f y p =
      if p.2 = 0 ∧ f ∉ p.1 then y (Finset.univ.filter fun k => emb k ∈ p.1) else 0 :=
  rfl

variable {emb} {f : E}

omit [Fintype E] in
lemma isReduced_koszulExtend (f : E) (y : Finset σ → R) : IsReduced f (koszulExtend emb f y) :=
  fun _ hp => ite_eq_right hp

omit [Fintype E] [Fintype σ] in
lemma koszulSign_map (k : σ) (J : Finset σ) :
    koszulSign (emb k) (J.map emb.toEmbedding) = koszulSign k J := by
  simp [koszulSign, Finset.filter_map]

omit [Fintype E] in
lemma koszulRestrict_koszulExtend (hf : ∀ k, emb k ≠ f) (y : Finset σ → R) :
    koszulRestrict emb (koszulExtend emb f y) = y := by
  funext J
  simp [koszulRestrict_apply, koszulExtend_apply, hf]

omit [Fintype E] in
lemma map_filter_mem_eq (hemb : ∀ e, e ≠ f → e ∈ Set.range emb) {J : Finset E} (hJ : f ∉ J) :
    (Finset.univ.filter fun k => emb k ∈ J).map emb.toEmbedding = J := by
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk, h⟩ => h ▸ hk, fun he => ?_⟩
  obtain ⟨k, rfl⟩ := hemb e fun h => hJ (h ▸ he)
  exact ⟨k, he, rfl⟩

omit [Fintype E] in
/-- A reduced function is the extension of its restriction, if `emb` reaches all edges other
than `f`. -/
theorem koszulExtend_koszulRestrict (hemb : ∀ e, e ≠ f → e ∈ Set.range emb)
    {x : Finset E × ℕ → R} (hx : IsReduced f x) :
    koszulExtend emb f (koszulRestrict emb x) = x := by
  funext p
  rw [koszulExtend_apply]
  split_ifs with h
  · rw [koszulRestrict_apply, map_filter_mem_eq hemb h.2, ← h.1]
  · exact (hx p h).symm

/-- On the reduced functions the differential of the model is the Koszul differential of the
elements `a (emb k)`. -/
theorem koszulRestrict_diff (a b c : E → R) (hf : ∀ k, emb k ≠ f)
    (hemb : ∀ e, e ≠ f → e ∈ Set.range emb) {x : Finset E × ℕ → R} (hx : IsReduced f x)
    (J : Finset σ) :
    koszulRestrict emb (diff a b c x) J =
      ∑ k ∈ Jᶜ, koszulSign k J • (a (emb k) * koszulRestrict emb x (insert k J)) := by
  have hsub : Jᶜ.map emb.toEmbedding ⊆ (J.map emb.toEmbedding)ᶜ := fun e he => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 he
    simpa using hk
  rw [koszulRestrict_apply, diff_apply_of_isReduced a b c hx, ← Finset.sum_subset hsub,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [koszulRestrict_apply, Finset.map_insert]
    exact congrArg (· • _) (koszulSign_map k J)
  · intro e he he'
    obtain rfl : e = f := by_contra fun h => by
      obtain ⟨k, rfl⟩ := hemb e h
      simp_all
    rw [hx _ fun h => h.2 (Finset.mem_insert_self _ _), mul_zero, smul_zero]

/-- The differential of the model of an extension is the extension of the Koszul differential of
the elements `a (emb k)`. -/
theorem diff_koszulExtend (a b c : E → R) (hf : ∀ k, emb k ≠ f)
    (hemb : ∀ e, e ≠ f → e ∈ Set.range emb) (y : Finset σ → R) :
    diff a b c (koszulExtend emb f y) =
      koszulExtend emb f fun J => ∑ k ∈ Jᶜ, koszulSign k J • (a (emb k) * y (insert k J)) := by
  have hy := isReduced_koszulExtend (emb := emb) f y
  rw [← koszulExtend_koszulRestrict hemb (isReduced_diff a b c hy)]
  congr 1
  funext J
  rw [koszulRestrict_diff a b c hf hemb hy, koszulRestrict_koszulExtend hf]

/-- An extension is truncated: its sets of edges do not contain `f`. -/
lemma isTruncated_koszulExtend (f : E) {m : ℕ} (hm : Fintype.card E ≤ m + 1)
    (y : Finset σ → R) : IsTruncated m (koszulExtend emb f y) :=
  (isReduced_koszulExtend f y).isTruncated hm

omit [Fintype E] [Fintype σ] in
/-- The restriction of a function of degree `k` vanishes at the sets with another number of
elements. -/
lemma koszulRestrict_apply_eq_zero_of_isConcentrated {k : ℕ} {x : Finset E × ℕ → R}
    (hx : IsConcentrated k x) {J : Finset σ} (hJ : J.card ≠ k) :
    koszulRestrict emb x J = 0 :=
  hx _ (by simpa using hJ)

end Koszul

end KLRW.SlOmega1.Model
