/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Interpretation

/-! # The list of all states of a KLRW structure

The objects of a KLRW structure are the arrangements of its strands in which the red strands
keep their order. `allStates P st` lists them as raw states, starting from one of them: it is the
list of the rearrangements of `st` that are valid. A statement about all objects, such as the
exactness of a complex at every object, can then be checked state by state.

## Main statements

* `KLRW.Straightening.mem_allStates`: every valid raw state is in the list.
* `KLRW.KLRWObject.toList_mem_allStates`: the strands of every object are in the list.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-- All valid raw states of the KLRW structure `P`, computed from the raw state `st`: the
rearrangements of `st` that are valid, without repetitions. If `st` is valid, these are all
valid states. -/
def allStates (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) :
    List (List (StrandData V numRed)) :=
  (st.permutations.filter (RawState.IsValid P)).dedup

omit [Fintype V] in
/-- The number of occurrences of a red strand is the number of occurrences of its index among
the indices of the red strands. -/
lemma count_red_eq_count_filterMap_redIndex? (st : List (StrandData V numRed))
    (m : Fin numRed) : st.count (.red m) = (st.filterMap redIndex?).count m.val := by
  induction st with
  | nil => rfl
  | cons d st ih =>
    cases d with
    | black i => simpa [redIndex?, List.filterMap_cons] using ih
    | red m' => simp [List.count_cons, ih, redIndex?, Fin.ext_iff]

/-- Two valid raw states are rearrangements of each other. -/
lemma perm_of_isValid {P : KLRWStructure Γ numRed} {st st' : List (StrandData V numRed)}
    (h : RawState.IsValid P st = true) (h' : RawState.IsValid P st' = true) : st'.Perm st := by
  simp only [RawState.IsValid, Bool.and_eq_true, decide_eq_true_eq] at h h'
  refine List.perm_iff_count.mpr fun d => ?_
  cases d with
  | black i => rw [h.1 i, h'.1 i]
  | red m =>
    rw [count_red_eq_count_filterMap_redIndex?, count_red_eq_count_filterMap_redIndex?, h.2, h'.2]

/-- Every valid raw state is in the list of all states. -/
theorem mem_allStates {P : KLRWStructure Γ numRed} {st st' : List (StrandData V numRed)}
    (h : RawState.IsValid P st = true) (h' : RawState.IsValid P st' = true) :
    st' ∈ allStates P st := by
  rw [allStates, List.mem_dedup, List.mem_filter, List.mem_permutations]
  exact ⟨perm_of_isValid h h', h'⟩

end KLRW.Straightening

namespace KLRW

open Straightening

variable {V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ numRed}

/-- The strands of every object are in the list of all states. -/
theorem KLRWObject.toList_mem_allStates (Y : KLRWObject P) {st : List (StrandData V numRed)}
    (h : RawState.IsValid P st = true) : Y.toList ∈ allStates P st :=
  mem_allStates h Y.isValid_toList

end KLRW
