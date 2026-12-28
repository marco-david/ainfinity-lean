/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.AntisymmetricSum
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # The Koszul complex of the variables of a polynomial ring

Let `S` be a commutative ring and `σ` a finite linearly ordered type. This file studies the Koszul
complex of the sequence of variables `(X i)_{i : σ}` of `MvPolynomial σ S`, in an elementary
"total" form: all exterior degrees are put together in the module
`Finset σ → MvPolynomial σ S`, where the component `x J` of `x` is the coefficient of
`e_J = e_{j₁} ∧ ⋯ ∧ e_{j_k}`, with `j₁ < ⋯ < j_k` the elements of `J`. The exterior degree of the
`J`-component is `J.card`.

The differential lowers the exterior degree by one,
$$d(e_I) = \sum_{i ∈ I} (-1)^{\#\{j ∈ I \mid j < i\}} X_i \, e_{I ∖ \{i\}}.$$
It is linear over the polynomial ring. We give an explicit contracting homotopy, linear over `S`
only: on `e_J ⊗ X^a` with `a ≠ 0`, let `i` be the smallest variable occurring in `X^a`; if `i` is
smaller than every element of `J`, the contraction sends `e_J ⊗ X^a` to `e_{J ∪ {i}} ⊗ X^a / X_i`,
and otherwise to `0`. It sends the constants `e_J ⊗ 1` to `0`.

## Main definitions

* `Finset.koszulSign i J`: the sign `(-1) ^ #{j ∈ J | j < i}` of inserting `e_i` into
  `e_J`.
* `MvPolynomial.koszulD`: the Koszul differential.
* `MvPolynomial.koszulContraction`: the contracting homotopy.
* `MvPolynomial.koszulMap`: the semilinear map of Koszul complexes induced by a ring
  homomorphism of the coefficients.

## Main statements

* `MvPolynomial.koszulD_koszulD`: `d ∘ d = 0`.
* `MvPolynomial.koszulD_koszulContraction_add`: the homotopy identity `d h + h d = 1 - ε`, where
  `ε` is the projection onto the constants in exterior degree `0`.
* `MvPolynomial.exists_koszulD_eq`, `MvPolynomial.exists_koszulD_eq_of_card`: a cycle of the
  Koszul complex without component in exterior degree `0` is a boundary.
* `MvPolynomial.koszulD_koszulMap`: the map of the coefficients commutes with the differentials.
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

end Finset

namespace MvPolynomial

section Complex

variable {σ : Type*} [LinearOrder σ] {S : Type*} [CommRing S]

/-! ### Monomials -/

omit [LinearOrder σ] in
lemma X_mul_monomial (i : σ) (b : σ →₀ ℕ) (c : S) :
    X i * monomial b c = monomial (b + Finsupp.single i 1) c := by
  rw [X, monomial_mul_monomial, one_mul, add_comm]

omit [LinearOrder σ] in
lemma mem_support_add_single {a : σ →₀ ℕ} {k l : σ} :
    k ∈ (a + Finsupp.single l 1).support ↔ k ∈ a.support ∨ k = l := by
  classical
  rcases eq_or_ne k l with rfl | h
  · simp
  · simp [h]

variable [Fintype σ]

/-! ### The differential -/

/-- The Koszul differential of the variables of `MvPolynomial σ S`, on all exterior degrees at
once: `d (e_I) = ∑_{i ∈ I} ± X_i e_{I ∖ {i}}` (see `koszulD_single`). In components,
`(d x)_J = ∑_{i ∉ J} Finset.koszulSign i J • X_i x_{J ∪ {i}}`. -/
noncomputable def koszulD :
    (Finset σ → MvPolynomial σ S) →ₗ[MvPolynomial σ S] (Finset σ → MvPolynomial σ S) where
  toFun x J := ∑ i ∈ Jᶜ, Finset.koszulSign i J • (X i * x (insert i J))
  map_add' x y := by
    funext J
    simp only [Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' p x := by
    funext J
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_smul_comm,
      mul_left_comm]

lemma koszulD_apply (x : Finset σ → MvPolynomial σ S) (J : Finset σ) :
    koszulD x J = ∑ i ∈ Jᶜ, Finset.koszulSign i J • (X i * x (insert i J)) :=
  rfl

/-- The Koszul differential on a single exterior basis vector:
`d (f e_I) = ∑_{i ∈ I} ± X_i f e_{I ∖ {i}}`. -/
theorem koszulD_single (I : Finset σ) (f : MvPolynomial σ S) :
    koszulD (Pi.single I f) =
      ∑ i ∈ I, Finset.koszulSign i (I.erase i) • Pi.single (I.erase i) (X i * f) := by
  funext J
  rw [koszulD_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, mul_ite, mul_zero, smul_ite, smul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun i hi => ?_
  · ext i
    simp only [Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨hi, rfl⟩
      exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert hi).symm⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨Finset.notMem_erase _ _, Finset.insert_erase hi⟩
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hi
    rfl

/-- The Koszul differential squares to zero. -/
theorem koszulD_koszulD (x : Finset σ → MvPolynomial σ S) : koszulD (koszulD x) = 0 := by
  funext J
  simp only [koszulD_apply, Finset.mul_sum, Finset.smul_sum, Finset.compl_insert, Pi.zero_apply]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_).trans
    (Finset.sum_sum_erase_eq_zero_of_antisymm _
      (fun i k => (Finset.koszulSign i J * Finset.koszulSign k (insert i J)) •
        (X i * X k * x (insert k (insert i J)))) fun i hi k hk hik => ?_)
  · rw [mul_smul_comm, smul_smul, mul_assoc]
  · rw [Finset.mem_compl] at hi hk
    rw [Finset.insert_comm, Finset.koszulSign_mul_koszulSign hi hk hik, neg_smul, mul_comm (X k)]

/-! ### The contraction -/

/-- The value of the Koszul contraction on the basis element `e_J ⊗ X^a` of
`Finset σ → MvPolynomial σ S` over `S`: if `a ≠ 0` and the smallest variable `i` occurring in
`X^a` is smaller than every element of `J`, it is `e_{J ∪ {i}} ⊗ X^a / X_i`; otherwise it is
`0`. -/
noncomputable def koszulContractionBasis (J : Finset σ) (a : σ →₀ ℕ) :
    Finset σ → MvPolynomial σ S :=
  if h : a.support.Nonempty then
    if ∀ j ∈ J, a.support.min' h < j then
      Pi.single (insert (a.support.min' h) J)
        (monomial (a - Finsupp.single (a.support.min' h) 1) 1)
    else 0
  else 0

/-- The contracting homotopy of the Koszul complex: the `S`-linear map sending `e_J ⊗ X^a` to
`koszulContractionBasis J a`. It is not linear over the polynomial ring. -/
noncomputable def koszulContraction :
    (Finset σ → MvPolynomial σ S) →ₗ[S] (Finset σ → MvPolynomial σ S) :=
  ∑ J : Finset σ,
    (basisMonomials σ S).constr S (koszulContractionBasis J) ∘ₗ LinearMap.proj J

lemma koszulContraction_single (J : Finset σ) (p : MvPolynomial σ S) :
    koszulContraction (Pi.single J p) =
      (basisMonomials σ S).constr S (koszulContractionBasis J) p := by
  simp only [koszulContraction, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single J (fun K _ hK => by rw [Pi.single_eq_of_ne hK, map_zero]) (by simp),
    Pi.single_eq_same]

lemma koszulContraction_single_monomial (J : Finset σ) (a : σ →₀ ℕ) (c : S) :
    koszulContraction (Pi.single J (monomial a c)) = c • koszulContractionBasis J a := by
  have h : monomial a c = c • basisMonomials σ S a := by simp [smul_monomial]
  rw [koszulContraction_single, h, map_smul, Module.Basis.constr_basis]

lemma koszulContraction_single_monomial_of_min {i : σ} {J : Finset σ} {a : σ →₀ ℕ}
    (hi : i ∈ a.support) (hmin : ∀ k ∈ a.support, i ≤ k) (hJ : ∀ j ∈ J, i < j) (c : S) :
    koszulContraction (Pi.single J (monomial a c)) =
      Pi.single (insert i J) (monomial (a - Finsupp.single i 1) c) := by
  have hm : a.support.min' ⟨i, hi⟩ = i :=
    le_antisymm (Finset.min'_le _ _ hi) (Finset.le_min' _ _ _ hmin)
  rw [koszulContraction_single_monomial, koszulContractionBasis, dite_eq_left ⟨i, hi⟩, hm,
    ite_eq_left hJ, ← Pi.single_smul', smul_monomial, smul_eq_mul, mul_one]

lemma koszulContraction_single_monomial_eq_zero {J : Finset σ} {a : σ →₀ ℕ}
    (h : ∀ k ∈ a.support, ∃ j ∈ J, j ≤ k) (c : S) :
    koszulContraction (Pi.single J (monomial a c)) = 0 := by
  rw [koszulContraction_single_monomial, koszulContractionBasis]
  split_ifs with h₁ h₂
  · obtain ⟨j, hj, hjk⟩ := h _ (Finset.min'_mem _ h₁)
    exact absurd (h₂ j hj) (not_lt.2 hjk)
  all_goals exact smul_zero c

lemma koszulContraction_single_apply_eq_zero {J K : Finset σ} (p : MvPolynomial σ S)
    (hK : K.card ≠ J.card + 1) : koszulContraction (Pi.single J p) K = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [koszulContraction_single_monomial, Pi.smul_apply, koszulContractionBasis]
    split_ifs with h₁ h₂
    · rw [Pi.single_eq_of_ne, smul_zero]
      rintro rfl
      exact hK (Finset.card_insert_of_notMem fun hm => lt_irrefl _ (h₂ _ hm))
    all_goals exact smul_zero c
  | add p q hp hq => rw [Pi.single_add, map_add, Pi.add_apply, hp, hq, add_zero]

/-! ### The homotopy identity -/

/-- To prove a property of all `x : Finset σ → MvPolynomial σ S` that is stable under addition,
it suffices to prove it for `Pi.single J (monomial a c)`. -/
@[elab_as_elim]
theorem induction_on_single_monomial {P : (Finset σ → MvPolynomial σ S) → Prop}
    (x : Finset σ → MvPolynomial σ S)
    (single_monomial : ∀ J a c, P (Pi.single J (monomial a c)))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  rw [← Finset.univ_sum_single x]
  refine Finset.sum_induction _ P add (by simpa using single_monomial ∅ 0 0) fun J _ => ?_
  generalize x J = p
  induction p using MvPolynomial.induction_on' with
  | monomial a c => exact single_monomial J a c
  | add p q hp hq =>
    rw [Pi.single_add]
    exact add _ _ hp hq

/-- The homotopy identity on `e_J ⊗ X^a` when the smallest variable `i` of `X^a` is smaller than
every element of `J`. -/
theorem koszulD_koszulContraction_add_single_monomial_of_min {i : σ} {J : Finset σ}
    {a : σ →₀ ℕ} (hi : i ∈ a.support) (hmin : ∀ k ∈ a.support, i ≤ k) (hJ : ∀ j ∈ J, i < j)
    (c : S) :
    koszulD (koszulContraction (Pi.single J (monomial a c))) +
      koszulContraction (koszulD (Pi.single J (monomial a c))) = Pi.single J (monomial a c) := by
  have hiJ : i ∉ J := fun h => lt_irrefl _ (hJ i h)
  have hle : Finsupp.single i 1 ≤ a :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  rw [koszulContraction_single_monomial_of_min hi hmin hJ, koszulD_single, koszulD_single,
    Finset.sum_insert hiJ, Finset.erase_insert hiJ, Finset.koszulSign_eq_one hJ, one_smul,
    X_mul_monomial, tsub_add_cancel_of_le hle, map_sum, add_assoc, add_eq_left,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hil : i < l := hJ l hl
  rw [Finset.erase_insert_of_ne hil.ne,
    Finset.koszulSign_insert_of_lt (fun h => hiJ (Finset.mem_of_mem_erase h)) hil, map_zsmul,
    X_mul_monomial, X_mul_monomial, koszulContraction_single_monomial_of_min
      (mem_support_add_single.2 (Or.inl hi))
      (fun k hk => (mem_support_add_single.1 hk).elim (hmin k) fun h => h ▸ hil.le)
      (fun j hj => hJ j (Finset.mem_of_mem_erase hj)),
    tsub_add_eq_add_tsub hle, neg_smul, neg_add_cancel]

/-- The homotopy identity on `e_J ⊗ X^a` when the smallest element `j₀` of `J` is at most every
variable occurring in `X^a`. -/
theorem koszulD_koszulContraction_add_single_monomial_of_le {j₀ : σ} {J : Finset σ}
    {a : σ →₀ ℕ} (hj₀ : j₀ ∈ J) (hmin : ∀ j ∈ J, j₀ ≤ j) (ha : ∀ k ∈ a.support, j₀ ≤ k)
    (c : S) :
    koszulD (koszulContraction (Pi.single J (monomial a c))) +
      koszulContraction (koszulD (Pi.single J (monomial a c))) = Pi.single J (monomial a c) := by
  have hsupp : ∀ l ∈ J, ∀ k ∈ (a + Finsupp.single l 1).support, j₀ ≤ k := fun l hl k hk =>
    (mem_support_add_single.1 hk).elim (ha k) fun h => h ▸ hmin l hl
  have hlt : ∀ j ∈ J.erase j₀, j₀ < j := fun j hj =>
    lt_of_le_of_ne (hmin j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
  rw [koszulContraction_single_monomial_eq_zero (fun k hk => ⟨j₀, hj₀, ha k hk⟩), map_zero,
    zero_add, koszulD_single, map_sum,
    Finset.sum_eq_single j₀ (fun l hl hne => ?_) (fun h => absurd hj₀ h), map_zsmul,
    X_mul_monomial, koszulContraction_single_monomial_of_min
      (mem_support_add_single.2 (Or.inr rfl)) (hsupp j₀ hj₀) hlt,
    Finset.insert_erase hj₀, add_tsub_cancel_right, Finset.koszulSign_eq_one hlt, one_smul]
  rw [map_zsmul, X_mul_monomial, koszulContraction_single_monomial_eq_zero
    (fun k hk => ⟨j₀, Finset.mem_erase.2 ⟨hne.symm, hj₀⟩, hsupp l hl k hk⟩), smul_zero]

omit [Fintype σ] in
lemma single_monomial_sub_single_constantCoeff {J : Finset σ} {a : σ →₀ ℕ} (c : S)
    (h : a ≠ 0 ∨ J.Nonempty) :
    (Pi.single J (monomial a c) : Finset σ → MvPolynomial σ S) -
        Pi.single (∅ : Finset σ) (C (constantCoeff
          ((Pi.single J (monomial a c) : Finset σ → MvPolynomial σ S) ∅))) =
      Pi.single J (monomial a c) := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [Pi.single_eq_same, constantCoeff_monomial, ite_eq_right (by simpa using h), map_zero,
      Pi.single_zero, sub_zero]
  · rw [Pi.single_eq_of_ne hJ.ne_empty.symm, map_zero, map_zero, Pi.single_zero, sub_zero]

/-- The homotopy identity `d h + h d = 1 - ε` on `e_J ⊗ X^a`. -/
theorem koszulD_koszulContraction_add_single_monomial (J : Finset σ) (a : σ →₀ ℕ) (c : S) :
    koszulD (koszulContraction (Pi.single J (monomial a c))) +
        koszulContraction (koszulD (Pi.single J (monomial a c))) =
      (Pi.single J (monomial a c) : Finset σ → MvPolynomial σ S) -
        Pi.single (∅ : Finset σ) (C (constantCoeff
          ((Pi.single J (monomial a c) : Finset σ → MvPolynomial σ S) ∅))) := by
  by_cases h : ∀ k ∈ a.support, ∃ j ∈ J, j ≤ k
  · rcases J.eq_empty_or_nonempty with rfl | hJ
    · obtain rfl : a = 0 := Finsupp.support_eq_empty.1
        (Finset.eq_empty_of_forall_notMem fun k hk => by simpa using h k hk)
      rw [koszulContraction_single_monomial_eq_zero h, map_zero, koszulD_single,
        Finset.sum_empty, map_zero, add_zero, Pi.single_eq_same, constantCoeff_monomial,
        ite_eq_left rfl, C_apply, sub_self]
    · rw [single_monomial_sub_single_constantCoeff c (Or.inr hJ)]
      refine koszulD_koszulContraction_add_single_monomial_of_le (J.min'_mem hJ)
        (fun j hj => J.min'_le j hj) (fun k hk => ?_) c
      obtain ⟨j, hj, hjk⟩ := h k hk
      exact (J.min'_le j hj).trans hjk
  · push Not at h
    obtain ⟨k, hk, hkJ⟩ := h
    rw [single_monomial_sub_single_constantCoeff c
      (Or.inl (Finsupp.support_nonempty_iff.1 ⟨k, hk⟩))]
    exact koszulD_koszulContraction_add_single_monomial_of_min (a.support.min'_mem ⟨k, hk⟩)
      (fun l hl => a.support.min'_le l hl)
      (fun j hj => (a.support.min'_le k hk).trans_lt (hkJ j hj)) c

/-- The homotopy identity `d h + h d = 1 - ε`, where `ε` is the projection onto the constants in
exterior degree `0`. -/
theorem koszulD_koszulContraction_add (x : Finset σ → MvPolynomial σ S) :
    koszulD (koszulContraction x) + koszulContraction (koszulD x) =
      x - Pi.single (∅ : Finset σ) (C (constantCoeff (x ∅))) := by
  induction x using induction_on_single_monomial with
  | single_monomial J a c => exact koszulD_koszulContraction_add_single_monomial J a c
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, Pi.single_add]
    rw [add_add_add_comm, hx, hy]
    abel

/-! ### Exactness -/

lemma koszulD_apply_eq_zero_of_card {k : ℕ} {x : Finset σ → MvPolynomial σ S}
    (hx : ∀ J, J.card ≠ k + 1 → x J = 0) {J : Finset σ} (hJ : J.card ≠ k) :
    koszulD x J = 0 := by
  rw [koszulD_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hx _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)]; omega), mul_zero,
    smul_zero]

lemma koszulContraction_apply_eq_zero_of_card {k : ℕ} {x : Finset σ → MvPolynomial σ S}
    (hx : ∀ J, J.card ≠ k → x J = 0) {J : Finset σ} (hJ : J.card ≠ k + 1) :
    koszulContraction x J = 0 := by
  rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun J' _ => ?_
  by_cases hJ' : J'.card = k
  · exact koszulContraction_single_apply_eq_zero _ (by omega)
  · rw [hx J' hJ', Pi.single_zero, map_zero, Pi.zero_apply]

/-- On a cycle without component in exterior degree `0`, the contraction gives a preimage under
the differential. -/
theorem koszulD_koszulContraction_of_koszulD_eq_zero {x : Finset σ → MvPolynomial σ S}
    (hx : koszulD x = 0) (h0 : x ∅ = 0) : koszulD (koszulContraction x) = x := by
  have h := koszulD_koszulContraction_add x
  rwa [hx, map_zero, add_zero, h0, map_zero, map_zero, Pi.single_zero, sub_zero] at h

/-- A cycle of the Koszul complex without component in exterior degree `0` is a boundary. -/
theorem exists_koszulD_eq (x : Finset σ → MvPolynomial σ S) (hx : koszulD x = 0)
    (h0 : x ∅ = 0) : ∃ y, koszulD y = x :=
  ⟨koszulContraction x, koszulD_koszulContraction_of_koszulD_eq_zero hx h0⟩

/-- Exactness of the Koszul complex in exterior degree `k + 1 ≥ 1`: a cycle of degree `k + 1` is
the boundary of an element of degree `k + 2`. -/
theorem exists_koszulD_eq_of_card {k : ℕ} (x : Finset σ → MvPolynomial σ S)
    (hx : koszulD x = 0) (hk : ∀ J, J.card ≠ k + 1 → x J = 0) :
    ∃ y, koszulD y = x ∧ ∀ J, J.card ≠ k + 2 → y J = 0 :=
  ⟨koszulContraction x, koszulD_koszulContraction_of_koszulD_eq_zero hx
    (hk ∅ (by rw [Finset.card_empty]; omega)),
    fun _ hJ => koszulContraction_apply_eq_zero_of_card hk hJ⟩

end Complex

/-! ### Change of the coefficients -/

section ChangeOfCoefficients

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- The map of the Koszul complexes of the variables `σ` induced by a ring homomorphism `f` of
the coefficients: `MvPolynomial.map f` in each component. It is semilinear over `f`. -/
noncomputable def koszulMap :
    (Finset σ → MvPolynomial σ R) →ₛₗ[f] (Finset σ → MvPolynomial σ S) where
  toFun x J := map f (x J)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c x := funext fun J => by
    simp only [Pi.smul_apply, smul_eq_C_mul, map_mul, map_C]

lemma koszulMap_apply (x : Finset σ → MvPolynomial σ R) (J : Finset σ) :
    koszulMap f x J = map f (x J) := rfl

/-- The map of the coefficients carries the monomials to the monomials. -/
lemma koszulMap_basis [DecidableEq σ] [Fintype σ] (i : Σ _ : Finset σ, σ →₀ ℕ) :
    koszulMap f (Pi.basis (fun _ : Finset σ => basisMonomials σ R) i) =
      Pi.basis (fun _ : Finset σ => basisMonomials σ S) i := by
  funext J
  rw [koszulMap_apply, Pi.basis_apply, Pi.basis_apply, Pi.single_apply, Pi.single_apply]
  split_ifs
  · rw [coe_basisMonomials, coe_basisMonomials, map_monomial, map_one]
  · rw [map_zero]

/-- The map of the coefficients commutes with the Koszul differentials. -/
lemma koszulD_koszulMap [LinearOrder σ] [Fintype σ] (x : Finset σ → MvPolynomial σ R) :
    koszulD (koszulMap f x) = koszulMap f (koszulD x) := by
  funext J
  simp only [koszulD_apply, koszulMap_apply, map_sum, map_zsmul, map_mul, map_X]

end ChangeOfCoefficients

end MvPolynomial
