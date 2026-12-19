/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Termination

/-! # Straightening raw elements of the KLRW algebra

`normalize` rewrites a raw element towards a normal form with the local rules of
`KLRW.Straightening.LocalRule`, and `RawElt.isZero` tests whether all coefficients vanish.

## Planner

The planner `plan` (`KLRW.Straightening.Planner`) decides which rules to apply where. Normal form
(in time order, the first generator applied first): all dots first, sorted by position, then a
reduced crossing word; dots on red strands and crossings of two red strands are removed.

## Normalization

`normalize x` processes a work list of terms. A term with coefficient `0` is dropped; a term in
normal form is added to the result, collecting like terms; otherwise the steps of the plan are
applied one after the other to the main term (`applySteps`), and the resulting terms (main term
first, then the corrections) go back to the work list. If a step fails, the term is added to the
result unchanged. This keeps the value of the element, and makes `RawElt.isZero` fail unless the
coefficients vanish anyway. No step fails on a word with a target
(`applySteps_plan_ne_none`, `KLRW/Straightening/Progress.lean`).

## Termination

There is no fuel. Every plan makes the words smaller in the well-founded order `StraightenLT`
(`straightenLT_of_mem_applySteps_plan`, `KLRW.Straightening.Termination`): fewer crossings, or as
many and a smaller word in time order. So the multiset of the words of the work list decreases
in the multiset order `Relation.CutExpand StraightenLT`, which is well-founded
(`WellFounded.cutExpand`), and `normalizeLoop` is defined by well-founded recursion on it. The
compiled code is the plain loop; the kernel does not evaluate it, so checks that straighten are
evaluated with `native_decide`.

## Soundness

`KLRW/Straightening/Soundness.lean` proves that normalization preserves the value of a raw element
in `KLRWAlg θ P` (`interp_normalize`), whatever the planner does, and hence that an element which
straightens to zero is zero (`interp_eq_zero_of_isZero_normalize`).

## Completeness

`KLRW/Straightening/Completeness.lean` proves that the output of normalization of a raw element
from `X` to `Y` is its expansion in a basis of the morphisms from `X` to `Y`
(`repr_interp_eq_of_mem_normalize`), and hence that the zero test is complete: such an element
is zero if and only if all coefficients of its normalization vanish (`isZero_normalize_iff`).
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## Adding a term -/

section AddTerm

variable [DecidableEq V] {S : Type*} [Add S]

/-- Add the term `t` to the raw element `x`, merging it with the term of `x` with the same word if
there is one. -/
def addTerm (t : S × RawWord V numRed) : RawElt S V numRed → RawElt S V numRed
  | [] => [t]
  | u :: x => if u.2 = t.2 then (u.1 + t.1, u.2) :: x else u :: addTerm t x

lemma mem_addTerm {t u : S × RawWord V numRed} :
    ∀ {x : RawElt S V numRed}, u ∈ addTerm t x → u ∈ x ∨ u.2 = t.2
  | [], h => .inr (by simp_all [addTerm])
  | v :: x, h => by
    simp only [addTerm] at h
    split_ifs at h with hv
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inr hv
      · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .inl List.mem_cons_self
      · exact (mem_addTerm h).imp (List.mem_cons_of_mem _) id

lemma pairwise_addTerm (t : S × RawWord V numRed) :
    ∀ {x : RawElt S V numRed}, x.Pairwise (·.2 ≠ ·.2) → (addTerm t x).Pairwise (·.2 ≠ ·.2)
  | [], _ => List.pairwise_singleton _ _
  | v :: x, h => by
    rw [List.pairwise_cons] at h
    simp only [addTerm]
    split_ifs with hv
    · exact List.pairwise_cons.2 h
    · refine List.pairwise_cons.2 ⟨fun u hu => ?_, pairwise_addTerm t h.2⟩
      rcases mem_addTerm hu with hu | hu
      · exact h.1 u hu
      · rwa [hu]

end AddTerm

/-! ## Normalization -/

/-- Replacing a term of a work list by terms with smaller words makes the multiset of its words
smaller in the order `Relation.CutExpand StraightenLT`, which is well-founded. -/
lemma cutExpand_map_append {S : Type*} {t : S × RawWord V numRed} {x work : RawElt S V numRed}
    (h : ∀ u ∈ x, StraightenLT u.2.gens t.2.gens) :
    Relation.CutExpand StraightenLT ((x ++ work).map fun u => u.2.gens : Multiset _)
      ((t :: work).map fun u => u.2.gens : Multiset _) := by
  refine ⟨(x.map fun u => u.2.gens : Multiset _), t.2.gens, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 ha)
    exact h u hu
  · simp only [List.map_append, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add]
    abel

section Normalize

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] [DecidableEq S]

/-- The normalization loop: `work` is the list of terms still to process, `done` the (collected)
terms in normal form. It terminates because every plan makes the words smaller
(`straightenLT_of_mem_applySteps_plan`): the multiset of the words of the work list decreases in
the order `Relation.CutExpand StraightenLT`, which is well-founded. -/
def normalizeLoop (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (work done : RawElt S V numRed) : RawElt S V numRed :=
  match work with
  | [] => done
  | t :: work =>
    if t.1 = 0 then normalizeLoop θ P work done
    else
      match _hp : plan (Γ := Γ) t.2 with
      | none => normalizeLoop θ P work (addTerm t done)
      | some steps =>
        match _hs : applySteps θ P steps t with
        | some x => normalizeLoop θ P (x ++ work) done
        | none => normalizeLoop θ P work (addTerm t done)
termination_by (WellFounded.cutExpand (hr := wellFounded_straightenLT)).wrap
  (work.map fun u => u.2.gens : Multiset (List RawGen))
decreasing_by
  all_goals simp only [WellFounded.val_wrap]
  · exact cutExpand_map_append (x := []) (by simp)
  · exact cutExpand_map_append (x := []) (by simp)
  · exact cutExpand_map_append (straightenLT_of_mem_applySteps_plan θ P _hp _hs)
  · exact cutExpand_map_append (x := []) (by simp)

/-- Straighten the raw element `x`. -/
def normalize (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (x : RawElt S V numRed) :
    RawElt S V numRed :=
  normalizeLoop θ P x []

end Normalize

/-- Whether all coefficients of the raw element `x` vanish (so that `x` is zero). -/
def RawElt.isZero {S : Type*} [Zero S] [DecidableEq S] (x : RawElt S V numRed) : Bool :=
  x.all fun t => t.1 = 0

end KLRW.Straightening
