/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Data.Fin.Tuple.Sort

/-! # Sorting by an injective function

A general lemma on `Tuple.sort`. It does not mention anything specific to KLRW algebras and is a
candidate for Mathlib.
-/

@[expose] public section

namespace Tuple

/-- Sorting by an injective function `f` puts the indices in the order of their values. -/
lemma sort_symm_lt_sort_symm_iff {m : ℕ} {α : Type*} [LinearOrder α] {f : Fin m → α}
    (hf : Function.Injective f) {k l : Fin m} :
    (sort f).symm k < (sort f).symm l ↔ f k < f l := by
  have h : StrictMono (f ∘ sort f) :=
    (monotone_sort f).strictMono_of_injective (hf.comp (sort f).injective)
  simpa using (h.lt_iff_lt (a := (sort f).symm k) (b := (sort f).symm l)).symm

end Tuple
