/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.RawObject
public import Std.Data.HashSet

/-! # The list of all states of a KLRW structure

The objects of a KLRW structure are the arrangements of its strands in which the red strands
keep their order. `allStates P st` lists them as raw states, starting from one of them: it is the
list of the rearrangements of `st` that are valid. A statement about all objects, such as the
exactness of a complex at every object, can then be checked state by state.

`coversAllStates P st ss` tests whether a list `ss` of raw states contains all of them. It looks
the states up in a table (`Std.HashSet`), but it runs through all `n!` rearrangements of the `n`
strands of `st`.

## Main statements

* `KLRW.Straightening.mem_allStates_iff`, `KLRW.Straightening.nodup_allStates`: if `st` is valid,
  the list contains exactly the valid raw states; it has no repetitions.
* `KLRW.KLRWObject.toList_mem_allStates`: the strands of every object are in the list.
* `KLRW.KLRWObject.toList_mem_of_coversAllStates`: the strands of every object are in a list
  that passes `coversAllStates`.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-- All valid raw states of the KLRW structure `P`, computed from the raw state `st`: the
rearrangements of `st` that are valid, without repetitions. If `st` is valid, these are all
valid states. -/
def allStates (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) :
    List (List (StrandData V numRed)) :=
  (st.permutations.filter (RawState.isValid P)).dedup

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
    (h : RawState.isValid P st = true) (h' : RawState.isValid P st' = true) : st'.Perm st := by
  simp only [RawState.isValid, Bool.and_eq_true, decide_eq_true_eq] at h h'
  refine List.perm_iff_count.mpr fun d => ?_
  cases d with
  | black i => rw [h.1 i, h'.1 i]
  | red m =>
    rw [count_red_eq_count_filterMap_redIndex?, count_red_eq_count_filterMap_redIndex?, h.2, h'.2]

/-- Every valid raw state is in the list of all states. -/
theorem mem_allStates {P : KLRWStructure Γ numRed} {st st' : List (StrandData V numRed)}
    (h : RawState.isValid P st = true) (h' : RawState.isValid P st' = true) :
    st' ∈ allStates P st := by
  rw [allStates, List.mem_dedup, List.mem_filter, List.mem_permutations]
  exact ⟨perm_of_isValid h h', h'⟩

/-- If `st` is valid, `allStates P st` lists exactly the valid raw states. -/
lemma mem_allStates_iff {P : KLRWStructure Γ numRed} {st st' : List (StrandData V numRed)}
    (h : RawState.isValid P st = true) : st' ∈ allStates P st ↔ RawState.isValid P st' = true :=
  ⟨fun h' => (List.mem_filter.1 (List.mem_dedup.1 h')).2, mem_allStates h⟩

/-- The list of all states has no repetitions. -/
lemma nodup_allStates (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) :
    (allStates P st).Nodup :=
  List.nodup_dedup _

/-- A hash of a strand, for tables of raw states (`Std.HashSet`). -/
instance [Hashable V] : Hashable (StrandData V numRed) where
  hash
    | .black i => mixHash 1 (hash i)
    | .red m => mixHash 2 (hash m)

/-- Whether every valid rearrangement of the raw state `st` is in the list `ss`. If `st` is
valid, this says that `ss` contains all valid raw states of `P` (`mem_of_coversAllStates`). It is
marked `@[nospecialize]` so that a case file that evaluates it with `native_decide` runs the code
compiled with this library. -/
@[nospecialize]
def coversAllStates [Hashable V] (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed))
    (ss : List (List (StrandData V numRed))) : Bool :=
  let tbl := Std.HashSet.ofList ss
  st.permutations.all fun s => !RawState.isValid P s || tbl.contains s

/-- Every valid raw state is in a list that passes `coversAllStates`. -/
theorem mem_of_coversAllStates [Hashable V] {P : KLRWStructure Γ numRed}
    {st st' : List (StrandData V numRed)} {ss : List (List (StrandData V numRed))}
    (h : RawState.isValid P st = true) (h' : RawState.isValid P st' = true)
    (hc : coversAllStates P st ss = true) : st' ∈ ss := by
  have hs := List.all_eq_true.1 hc st' (List.mem_permutations.2 (perm_of_isValid h h'))
  rwa [h', Bool.not_true, Bool.false_or, Std.HashSet.contains_ofList, List.contains_iff_mem]
    at hs

end KLRW.Straightening

namespace KLRW

open Straightening

variable {V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ numRed}

/-- The strands of every object are in the list of all states. -/
theorem KLRWObject.toList_mem_allStates (Y : KLRWObject P) {st : List (StrandData V numRed)}
    (h : RawState.isValid P st = true) : Y.toList ∈ allStates P st :=
  mem_allStates h Y.isValid_toList

/-- The strands of every object are in a list of raw states that passes `coversAllStates`. -/
theorem KLRWObject.toList_mem_of_coversAllStates [Hashable V] (Y : KLRWObject P)
    {st : List (StrandData V numRed)} {ss : List (List (StrandData V numRed))}
    (h : RawState.isValid P st = true) (hc : coversAllStates P st ss = true) : Y.toList ∈ ss :=
  mem_of_coversAllStates h Y.isValid_toList hc

end KLRW
