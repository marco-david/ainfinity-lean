/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.SlOmega1.Model.Contraction
public import Mathlib.RingTheory.Ideal.Span

/-! # Exactness of the commutative model forces invertible coefficients

Let `Model.diff a b c` be the differential of the commutative model of `KLRW/SlOmega1/Model.lean`,
on the functions on the pairs `(J, j)` of a set `J` of edges and a number `j`. Let `E` be the set of
all edges. The differential of the indicator function of the pair `(E, 0)` vanishes at the pairs
with `|E| ≤ |J| + j`, so it is a cycle of the truncated complex. This file proves that it is a
boundary of the truncated complex only if the products `c e * b e` generate the unit ideal, provided
that `a g = 1` for some edge `g`.

## Main definitions

* `Model.topIndicator`: the indicator function of the pair `(E, 0)`.

## Main statements

* `Model.diff_wedgeEdge_add`: if `a g = 1`, the exterior multiplication with `ε_g` contracts the
  complex of all functions, without the truncation.
* `Model.isTruncated_diff_topIndicator`: the differential of the indicator function is truncated.
* `Model.span_range_mul_eq_top`: if it is the differential of a truncated function, the products
  `c e * b e` generate the unit ideal.
-/

@[expose] public section

namespace KLRW.SlOmega1.Model

variable {R : Type*} [CommRing R] {E : Type*} [LinearOrder E] [Fintype E]

/-- If `a g = 1`, the exterior multiplication with `ε_g` is a contracting homotopy of the model on
all functions. It does not preserve the truncated functions. -/
lemma diff_wedgeEdge_add {a : E → R} (b c : E → R) {g : E} (hg : a g = 1)
    (x : Finset E × ℕ → R) :
    diff a b c (wedgeEdge g x) + wedgeEdge g (diff a b c x) = x := by
  have h : wedgePart (fun e => c e * b e) (wedgeEdge g (shift x)) +
      wedgeEdge g (wedgePart (fun e => c e * b e) (shift x)) = 0 := by
    simp only [wedgePart_apply, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add,
      wedgeEdge_wedgeEdge_add, smul_zero, Finset.sum_const_zero]
  rw [diff_eq_koszulPart_add_wedgePart, diff_eq_koszulPart_add_wedgePart, shift_wedgeEdge, map_add,
    add_add_add_comm, h, koszulPart_wedgeEdge_add, hg, one_smul, add_zero]

omit [Fintype E] in
/-- The exterior multiplication with an edge, applied to a function of degree `0`, is truncated. -/
lemma isTruncated_wedgeEdge_of_isConcentrated_zero {x : Finset E × ℕ → R}
    (hx : IsConcentrated 0 x) (g : E) {m : ℕ} (hm : 0 < m) : IsTruncated m (wedgeEdge g x) := by
  intro p hp
  rw [wedgeEdge_apply]
  split_ifs with hg
  · have := Finset.card_erase_add_one hg
    rw [hx _ (by dsimp only; omega), smul_zero]
  · rfl

/-- The value of the differential at a single edge, for a function that vanishes at the pairs with
`2 ≤ |J| + j`: only the value at the pair `(∅, 1)` contributes. -/
lemma diff_apply_singleton (a b c : E → R) {x : Finset E × ℕ → R} (hx : IsTruncated 1 x) (e : E) :
    diff a b c x ({e}, 0) = c e * b e * x (∅, 1) := by
  rw [diff_apply, Finset.sum_eq_zero fun e' he' => ?_, zero_add, Finset.sum_singleton,
    Finset.erase_singleton, Finset.koszulSign_eq_one (by simp), one_smul]
  have h := Finset.card_insert_of_notMem (Finset.mem_compl.1 he')
  rw [hx _ (by simp [h]), mul_zero, smul_zero]

variable (R E) in
/-- The indicator function of the pair of the set of all edges and the number `0`. -/
def topIndicator : Finset E × ℕ → R := Pi.single (Finset.univ, 0) 1

/-- The differential of the indicator function vanishes at the pairs with `|E| ≤ |J| + j`. -/
lemma isTruncated_diff_topIndicator (a b c : E → R) {m : ℕ} (hm : Fintype.card E = m + 1) :
    IsTruncated m (diff a b c (topIndicator R E)) := by
  intro p hp
  refine diff_apply_eq_zero a b c (fun e he => Pi.single_eq_of_ne (fun h => ?_) _)
    fun e _ => Pi.single_eq_of_ne (fun h => Nat.succ_ne_zero _ (congrArg Prod.snd h)) _
  have h₁ := congrArg (Finset.card ∘ Prod.fst) h
  have h₂ : p.2 = 0 := congrArg Prod.snd h
  simp only [Function.comp_apply, Finset.card_insert_of_notMem he, Finset.card_univ] at h₁
  omega

/-- The indicator function has degree `|E|`. -/
lemma isConcentrated_topIndicator : IsConcentrated (Fintype.card E) (topIndicator R E) :=
  fun p hp => Pi.single_eq_of_ne (fun h => hp (by simp [h])) _

/-- The values of the model at the pair of all edges and the number `0` are combinations of the
products `c e * b e`. -/
lemma diff_apply_univ_mem_span (a b c : E → R) (x : Finset E × ℕ → R) :
    diff a b c x (Finset.univ, 0) ∈ Ideal.span (Set.range fun e => c e * b e) := by
  rw [diff_apply, Finset.compl_univ, Finset.sum_empty, zero_add]
  exact sum_mem fun e _ => zsmul_mem
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self e))) _

/-- **Exactness forces units.** Let `a g = 1` for an edge `g`. If the differential of the indicator
function of `(E, 0)` is the differential of a function that vanishes at the pairs with
`|E| ≤ |J| + j`, then the products `c e * b e` generate the unit ideal. -/
theorem span_range_mul_eq_top {a b c : E → R} {g : E} (hg : a g = 1) {m : ℕ}
    (hm : Fintype.card E = m + 1) {x : Finset E × ℕ → R} (hx : IsTruncated m x)
    (h : diff a b c x = diff a b c (topIndicator R E)) :
    Ideal.span (Set.range fun e => c e * b e) = ⊤ := by
  have key := congrFun (diff_wedgeEdge_add b c hg (topIndicator R E - x)) (Finset.univ, 0)
  rw [map_sub (diff a b c), h, sub_self, map_zero, add_zero, Pi.sub_apply,
    hx _ (by simp [hm]), sub_zero, topIndicator, Pi.single_eq_same] at key
  exact (Ideal.eq_top_iff_one _).2 (key ▸ diff_apply_univ_mem_span a b c _)

end KLRW.SlOmega1.Model
