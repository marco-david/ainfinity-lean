/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWObjects

/-! # The number of strands with a given label

All objects of a KLRW structure have the same black strands.

## Main statements

* `KLRW.KLRWObject.card_filter_strandSeq_eq_black`: the number of black strands of an object with a
  given label is the one of the structure.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

/-- The number of black strands labeled `i` of an object is `P.blackStrands i`. -/
lemma KLRWObject.card_filter_strandSeq_eq_black (M : KLRWObject P) (i : V) :
    (Finset.univ.filter fun p => M.strandSeq p = .black i).card = P.blackStrands i := by
  rw [← M.content_eq, content, BasisSpan.sum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases M.strandSeq p <;> simp [simpleRoot, Pi.single_apply, eq_comm]

end KLRW
