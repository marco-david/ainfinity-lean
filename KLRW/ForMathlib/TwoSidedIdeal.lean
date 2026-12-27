/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-! # The image of a two-sided ideal under a ring homomorphism

A ring homomorphism maps the two-sided ideal spanned by a set into the two-sided ideal spanned by
the image of the set (`TwoSidedIdeal.apply_mem_span_image_of_mem_span`). This does not mention
anything specific to KLRW algebras and is a candidate for Mathlib.
-/

public section

/-- A ring homomorphism maps the two-sided ideal spanned by a set into the two-sided ideal
spanned by the image of the set. -/
lemma TwoSidedIdeal.apply_mem_span_image_of_mem_span {R S F : Type*} [NonUnitalNonAssocRing R]
    [NonUnitalNonAssocRing S] [FunLike F R S] [NonUnitalRingHomClass F R S] (f : F) {s : Set R}
    {x : R} (hx : x ∈ span s) : f x ∈ span (f '' s) :=
  (mem_comap f).1 (span_le.2
    (fun _ hy => (mem_comap f).2 (subset_span (Set.mem_image_of_mem f hy))) hx)
