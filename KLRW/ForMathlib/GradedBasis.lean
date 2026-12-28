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

For homogeneous elements that only span, an element of degree `n` of the span is a combination of
those of degree `n` (`Submodule.mem_span_of_mem_graded`). By
`Module.Basis.coe_mem_span_range` this applies to a basis of a submodule of `M`.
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

/-- An element of a submodule is in the span of the elements of a basis of the submodule. -/
lemma Module.Basis.coe_mem_span_range {κ R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {N : Submodule R M} (b : Module.Basis κ R N) (x : N) :
    (x : M) ∈ Submodule.span R (Set.range fun i => (b i : M)) := by
  have h := Submodule.mem_map_of_mem (f := N.subtype) (b.mem_span x)
  rwa [Submodule.map_span, ← Set.range_comp] at h

/-- An element of degree `d` that is a combination of homogeneous elements `v i` of degrees `e i`
is a combination of those of degree `d`. -/
theorem Submodule.mem_span_of_mem_graded {ι κ R M : Type*} [DecidableEq ι] [Semiring R]
    [AddCommMonoid M] [Module R M] (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ] {v : κ → M}
    {e : κ → ι} (hv : ∀ i, v i ∈ ℳ (e i)) {x : M} {d : ι} (hx : x ∈ ℳ d)
    (h : x ∈ Submodule.span R (Set.range v)) : x ∈ Submodule.span R (v '' {i | e i = d}) := by
  rw [← DirectSum.decompose_of_mem_same ℳ hx]
  clear hx
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    by_cases hi : e i = d
    · rw [DirectSum.decompose_of_mem_same ℳ (hi ▸ hv i)]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne ℳ (hv i) hi]
      exact zero_mem _
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul c y _ hy => simpa [DirectSum.decompose_smul, DirectSum.smul_apply] using
      Submodule.smul_mem _ c hy

@[deprecated (since := "2026-12-28")]
alias KLRW.Certificate.mem_span_of_mem_graded := Submodule.mem_span_of_mem_graded
