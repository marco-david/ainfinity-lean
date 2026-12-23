/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.RingTheory.Ideal.Span

/-! # Left ideals and right multiplication

Let `T` be a set of generators of a left ideal of a ring and `J` another left ideal. The right
multiplication with an element `x` maps the first ideal into `J` if it maps the elements of `T` into
`J`. The lemmas do not mention anything specific to KLRW algebras and are candidates for Mathlib.

* `KLRW.mul_mem_of_mem_span`: the statement for the elements of the ideal.
* `KLRW.mul_mem_of_sub_mem_span`: the statement for two elements that agree up to the ideal.
-/

@[expose] public section

namespace KLRW

/-- If the generators of a left ideal are mapped into the left ideal `J` by the right
multiplication with `x`, then so are all its elements. -/
lemma mul_mem_of_mem_span {A : Type*} [Ring A] {T : Set A} {J : Ideal A} {x y : A}
    (h : ∀ t ∈ T, t * x ∈ J) (hy : y ∈ Ideal.span T) : y * x ∈ J :=
  (Submodule.map_span_le (LinearMap.toSpanSingleton A A x) T J).mpr h
    (Submodule.mem_map_of_mem hy)

/-- If `x` and `y` agree up to a left ideal whose generators are mapped into the left ideal `J` by
the right multiplication with `f`, and `y * f` is in `J`, then so is `x * f`. -/
lemma mul_mem_of_sub_mem_span {A : Type*} [Ring A] {T : Set A} {J : Ideal A} {x y f : A}
    (hxy : x - y ∈ Ideal.span T) (hT : ∀ t ∈ T, t * f ∈ J) (hy : y * f ∈ J) : x * f ∈ J := by
  have h := add_mem (mul_mem_of_mem_span hT hxy) hy
  rwa [← add_mul, sub_add_cancel] at h

end KLRW
