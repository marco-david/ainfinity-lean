/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Data.Finset.SymmDiff

/-! # General lemmas on finite sets

The symmetric difference of a finite set and the set with one element removed or added. These
lemmas do not mention anything specific to KLRW algebras and are candidates for Mathlib.
-/

@[expose] public section

namespace Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {e : α}

lemma symmDiff_erase_self (he : e ∈ s) : symmDiff s (s.erase e) = {e} := by
  ext f
  by_cases hf : f = e <;> simp [mem_symmDiff, hf, he]

lemma symmDiff_insert_self (he : e ∉ s) : symmDiff s (insert e s) = {e} := by
  ext f
  by_cases hf : f = e <;> simp [mem_symmDiff, hf, he]

end Finset
