/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.SlOmega1.Model.Operators

/-! # The differential of the commutative model, and its contraction

This file defines the differential `Model.diff a b c` of the commutative model of
`KLRW/SlOmega1/Model.lean` and proves that it squares to zero. For a homotopy `H` built from an
inverse `u` of `c f * b f`, the chain map `1 - D H - H D` takes values in the reduced functions,
those that vanish outside the pairs `(J, 0)` with `f ∉ J`. If moreover `a g = 1` for an edge
`g ≠ f`, the reduced functions are contractible by a second homotopy, and so is the model.

## Main definitions

* `Model.diff a b c`: the differential.
* `Model.IsTruncated m x`, `Model.IsConcentrated k x`, `Model.IsReduced f x`: `x` vanishes
  at the pairs with `m < |J| + j`, with `|J| + 2 j ≠ k`, and outside the pairs `(J, 0)` with
  `f ∉ J`.
* `Model.homotopy f u`, `Model.projection a b c f u`: the first homotopy `H` and the map
  `1 - D H - H D`.
* `Model.wedgeHomotopy f g`, `Model.contraction a b c f u g`: the second homotopy and the
  contracting homotopy of the model.

## Main statements

* `Model.diff_diff`: the differential squares to zero.
* `Model.isReduced_projection`: the projection takes values in the reduced functions.
* `Model.diff_contraction_add`: the contracting homotopy.
-/

@[expose] public section

namespace KLRW.SlOmega1.Model

open MvPolynomial (koszulSign)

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

/-- The value of the differential at `p` is zero if all values of `x` that occur in it are. -/
lemma diff_apply_eq_zero (a b c : E → R) {x : Finset E × ℕ → R} {p : Finset E × ℕ}
    (h₁ : ∀ e ∉ p.1, x (insert e p.1, p.2) = 0)
    (h₂ : ∀ e ∈ p.1, x (p.1.erase e, p.2 + 1) = 0) : diff a b c x p = 0 := by
  rw [diff_apply, Finset.sum_eq_zero fun e he => ?_, Finset.sum_eq_zero fun e he => ?_, add_zero]
  · rw [h₂ e he, mul_zero, smul_zero]
  · rw [h₁ e (Finset.mem_compl.1 he), mul_zero, smul_zero]

lemma isTruncated_diff (a b c : E → R) {m : ℕ} {x : Finset E × ℕ → R} (hx : IsTruncated m x) :
    IsTruncated m (diff a b c x) := by
  intro p hp
  refine diff_apply_eq_zero a b c (fun e he => hx _ ?_) fun e he => hx _ ?_
  · rw [Finset.card_insert_of_notMem he]
    omega
  · have := Finset.card_erase_add_one he
    dsimp only
    omega

/-- The differential lowers the degree by one. -/
lemma diff_apply_eq_zero_of_isConcentrated (a b c : E → R) {k : ℕ} {x : Finset E × ℕ → R}
    (hx : IsConcentrated k x) {p : Finset E × ℕ} (hp : p.1.card + 2 * p.2 + 1 ≠ k) :
    diff a b c x p = 0 := by
  refine diff_apply_eq_zero a b c (fun e he => hx _ ?_) fun e he => hx _ ?_
  · rw [Finset.card_insert_of_notMem he]
    omega
  · have := Finset.card_erase_add_one he
    dsimp only
    omega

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

section Homotopy

omit [Fintype E]

/-- The homotopy that inverts the component at the edge `f` of the exterior multiplication:
`(H x) (J, j) = ± u * x (J ∪ {f}, j - 1)` if `f ∉ J` and `0 < j`, and `0` otherwise. -/
def homotopy (f : E) (u : R) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) :=
  u • contractEdge f ∘ₗ unshift

lemma homotopy_eq_contractEdge (f : E) (u : R) (x : Finset E × ℕ → R) :
    homotopy f u x = u • contractEdge f (unshift x) :=
  rfl

lemma homotopy_apply (f : E) (u : R) (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    homotopy f u x p =
      if f ∉ p.1 ∧ 0 < p.2 then koszulSign f p.1 • (u * x (insert f p.1, p.2 - 1)) else 0 := by
  simp only [homotopy_eq_contractEdge, Pi.smul_apply, contractEdge_apply, unshift_apply, ite_and]
  split_ifs <;> simp [mul_left_comm]

/-- The value of the homotopy at `p` is zero if the value of `x` that occurs in it is. -/
lemma homotopy_apply_eq_zero (f : E) (u : R) {x : Finset E × ℕ → R} {p : Finset E × ℕ}
    (h : f ∉ p.1 → 0 < p.2 → x (insert f p.1, p.2 - 1) = 0) : homotopy f u x p = 0 := by
  rw [homotopy_apply]
  split_ifs with hf
  · rw [h hf.1 hf.2, mul_zero, smul_zero]
  · rfl

lemma isTruncated_homotopy (f : E) (u : R) {m : ℕ} {x : Finset E × ℕ → R}
    (hx : IsTruncated m x) : IsTruncated m (homotopy f u x) := by
  intro p hp
  refine homotopy_apply_eq_zero f u fun hf hj => hx _ ?_
  rw [Finset.card_insert_of_notMem hf]
  omega

/-- The homotopy raises the degree by one. -/
lemma homotopy_apply_eq_zero_of_isConcentrated (f : E) (u : R) {k : ℕ}
    {x : Finset E × ℕ → R} (hx : IsConcentrated k x) {p : Finset E × ℕ}
    (hp : p.1.card + 2 * p.2 ≠ k + 1) : homotopy f u x p = 0 := by
  refine homotopy_apply_eq_zero f u fun hf hj => hx _ ?_
  rw [Finset.card_insert_of_notMem hf]
  omega

end Homotopy

/-- The map `1 - D H - H D` of the model, for the homotopy `H = homotopy f u`. If
`c f * b f * u = 1`, its values are reduced functions (`isReduced_projection`). -/
def projection (a b c : E → R) (f : E) (u : R) : (Finset E × ℕ → R) →ₗ[R] (Finset E × ℕ → R) :=
  LinearMap.id - diff a b c ∘ₗ homotopy f u - homotopy f u ∘ₗ diff a b c

lemma projection_apply (a b c : E → R) (f : E) (u : R) (x : Finset E × ℕ → R) :
    projection a b c f u x =
      x - diff a b c (homotopy f u x) - homotopy f u (diff a b c x) :=
  rfl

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

section WedgeHomotopy

omit [Fintype E]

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

lemma wedgeHomotopy_apply (f g : E) (x : Finset E × ℕ → R) (p : Finset E × ℕ) :
    wedgeHomotopy f g x p =
      if p.2 = 0 ∧ g ∈ p.1 ∧ f ∉ p.1 then koszulSign g (p.1.erase g) • x (p.1.erase g, 0)
      else 0 :=
  rfl

lemma isReduced_wedgeHomotopy (f g : E) (x : Finset E × ℕ → R) :
    IsReduced f (wedgeHomotopy f g x) := fun _ hp =>
  ite_eq_right fun h => hp ⟨h.1, h.2.2⟩

lemma wedgeHomotopy_eq_wedgeEdge {f g : E} (hgf : g ≠ f) {x : Finset E × ℕ → R}
    (hx : IsReduced f x) : wedgeHomotopy f g x = wedgeEdge g x := by
  funext ⟨J, j⟩
  rw [wedgeHomotopy_apply, wedgeEdge_apply]
  by_cases h : j = 0 ∧ f ∉ J
  · simp [h]
  · rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩, hx _ (by simpa [hgf.symm] using h), smul_zero,
      ite_self]

end WedgeHomotopy

omit [LinearOrder E] in
/-- A reduced function is truncated at `m` if `|E| ≤ m + 1`, because its sets of edges do not
contain `f`. -/
lemma IsReduced.isTruncated {f : E} {x : Finset E × ℕ → R} (hx : IsReduced f x) {m : ℕ}
    (hm : Fintype.card E ≤ m + 1) : IsTruncated m x := by
  intro p hp
  refine hx p fun h => ?_
  have := Finset.card_lt_univ_of_notMem h.2
  omega

/-- The values of the second homotopy are truncated at `m` if `|E| ≤ m + 1`. -/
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

end KLRW.SlOmega1.Model
