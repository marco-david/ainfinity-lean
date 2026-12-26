/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Bases of homogeneous elements of a graded module

Let `M` be a module over a ring `R` with a decomposition `ℳ` into submodules, and let `b` be a
basis of `M` whose elements `b i` are homogeneous, of degree `deg i`. An element of degree `n` is a
combination of the basis elements of degree `n`
(`Module.Basis.repr_eq_zero_of_mem_of_ne`).
-/

public section

open DirectSum

/-- For a basis of homogeneous elements, an element of degree `n` has zero coordinates at the basis
elements of other degrees. -/
lemma Module.Basis.repr_eq_zero_of_mem_of_ne {ι G R M : Type*} [DecidableEq G] [Semiring R]
    [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (ℳ : G → Submodule R M)
    [Decomposition ℳ] {deg : ι → G} (hb : ∀ i, b i ∈ ℳ (deg i)) {n : G} {x : M} (hx : x ∈ ℳ n)
    {i : ι} (hi : deg i ≠ n) : b.repr x i = 0 := by
  have h : b.coord i ∘ₗ (ℳ n).subtype ∘ₗ component R G (fun j => ℳ j) n ∘ₗ
      (decomposeLinearEquiv ℳ).toLinearMap = 0 := by
    refine b.ext fun j => ?_
    change b.repr (decompose ℳ (b j) n) i = 0
    by_cases hj : deg j = n
    · rw [decompose_of_mem_same _ (hj ▸ hb j), repr_self]
      exact Finsupp.single_eq_of_ne fun h => hi (h ▸ hj)
    · rw [decompose_of_mem_ne _ (hb j) hj, map_zero, Finsupp.zero_apply]
  have hxi : b.repr (decompose ℳ x n) i = 0 := LinearMap.congr_fun h x
  rwa [decompose_of_mem_same _ hx] at hxi
