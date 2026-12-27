/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.LinearAlgebra.Span.Basic

/-! # Linear maps and the span of a family

A linear map that maps the elements of a family into a submodule maps their span into it
(`LinearMap.apply_mem_of_mem_span_image`). This does not mention anything specific to KLRW algebras
and is a candidate for Mathlib.
-/

public section

/-- A linear map that maps every element of a family into a submodule maps the span of the
family into it. -/
lemma LinearMap.apply_mem_of_mem_span_image {R M N ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N} {p : Submodule R N} {b : ι → M}
    {s : Set ι} (h : ∀ i ∈ s, f (b i) ∈ p) {z : M} (hz : z ∈ Submodule.span R (b '' s)) :
    f z ∈ p :=
  (Submodule.map_span_le f _ p).2 (by rintro _ ⟨i, hi, rfl⟩; exact h i hi) ⟨z, hz, rfl⟩
