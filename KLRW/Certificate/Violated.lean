/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Soundness
public import KLRW.ViolatedIdempotents

/-! # Raw tests for violated states and the ideal of the violated idempotent

A state is *violated* if its leftmost or its rightmost strand is black
(`KLRW/ViolatedIdempotents.lean`), and the violated idempotent `f` is the sum of the idempotents
of the violated objects. This file gives Boolean tests on raw data, which the certificate checks
evaluate, together with their soundness:

* whether a raw state is violated;
* whether a raw word passes through a violated state, so that it lies in the two-sided ideal
  `A f A`;
* whether a raw element lies in `A f A`: all its words pass through a violated state, or it
  straightens to the same element as a given raw element all of whose words do.

## Main definitions

* `KLRW.Certificate.isViolatedRaw`: the test whether a raw state is violated.
* `KLRW.Certificate.passesViolated`, `KLRW.Certificate.isViolatedElt`: tests that a raw word,
  or a raw element, is in the two-sided ideal `A f A`.

## Main statements

* `KLRW.Certificate.isViolatedRaw_toList`: the test `isViolatedRaw` decides `IsViolated`.
* `KLRW.Certificate.interp_mem_span_violatedIdem_of_isViolatedElt`: a raw element that passes
  `isViolatedElt` is in `A f A`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ}

/-! ## Violated states -/

/-- Whether the raw state is violated: its leftmost or its rightmost strand is black. -/
def isViolatedRaw (st : List (StrandData V numRed)) : Bool :=
  decide (0 < st.length) && (!isRedAt st 0 || !isRedAt st (st.length - 1))

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

lemma strandColor_ne_red_iff (c : StrandColor) : ¬ c = .red ↔ c = .black := by
  cases c <;> simp

/-- The raw test `isViolatedRaw` decides whether an object is violated. -/
theorem isViolatedRaw_toList {P : KLRWStructure Γ numRed} (Y : KLRWObject P) :
    isViolatedRaw Y.toList = true ↔ IsViolated Y := by
  by_cases h : 0 < P.numStrands
  · have hl : IsLeftViolated Y ↔ (Y.strandSeq ⟨0, h⟩).color = .black := exists_prop_of_true h
    have hr : IsRightViolated Y ↔
        (Y.strandSeq ⟨P.numStrands - 1, by omega⟩).color = .black := exists_prop_of_true h
    rw [IsViolated, hl, hr, or_comm]
    simp [isViolatedRaw, h, isRedAt_toList Y 0 h,
      isRedAt_toList Y (P.numStrands - 1) (by omega), strandColor_ne_red_iff]
  · simp [isViolatedRaw, IsViolated, IsLeftViolated, IsRightViolated, h]

variable [CommRing S] [DecidableRel Γ.Adj] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {fuel : ℕ}

/-! ## Elements of the two-sided ideal of the violated idempotent -/

section ViolatedIdeal

/-- Whether a raw word passes through a violated state: the state reached after some of its
first generators (none, or all of them, included) is violated. -/
def passesViolated (w : RawWord V numRed) : Bool :=
  w.gens.tails.any fun g => isViolatedRaw (endState w.src g)

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- Raw generators `g' ++ g`, run from `M`, are in the two-sided ideal `A f A` of the violated
idempotent if the state reached from `M` after `g` is violated. -/
lemma interpGens_append_mem_span_violatedIdem {M : KLRWObject P} {g g' : List RawGen}
    (hv : isViolatedRaw (endState M.toList g) = true) :
    interpGens θ M (g' ++ g) ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  cases hops : toOps? P g with
  | none =>
    rw [interpGens_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inr hops))]
    exact zero_mem _
  | some ops =>
    rw [endState_toList M hops, isViolatedRaw_toList] at hv
    rw [interpGens_append θ hops, ← (violatedIdem_mul_of_mem
      (interpGens_mem_klrwHom θ hops)).trans (ite_eq_left hv), ← mul_assoc]
    exact TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A raw word that passes through a violated state is in the two-sided ideal `A f A` of the
violated idempotent. -/
theorem interp_mem_span_violatedIdem_of_passesViolated {w : RawWord V numRed}
    (h : passesViolated w = true) :
    w.interp θ P ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  by_cases hex : ∃ M : KLRWObject P, M.toList = w.src
  · obtain ⟨M, hM⟩ := hex
    obtain ⟨g, hg, hv⟩ := List.any_eq_true.1 h
    obtain ⟨g', hg'⟩ := (List.mem_tails _ _).1 hg
    rw [RawWord.interp_of_src_eq θ hM.symm, ← hg']
    exact interpGens_append_mem_span_violatedIdem (by rwa [hM])
  · rw [RawWord.interp_of_forall_ne θ fun M hM => hex ⟨M, hM⟩]
    exact zero_mem _

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A raw element all of whose words pass through a violated state is in the two-sided ideal
`A f A` of the violated idempotent. -/
theorem interp_mem_span_violatedIdem_of_all_passesViolated {x : RawElt S V numRed}
    (h : (x.all fun t => passesViolated t.2) = true) :
    RawElt.interp θ P x ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  induction x with
  | nil => exact zero_mem _
  | cons t x ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [RawElt.interp_cons, Algebra.smul_def]
    exact add_mem (TwoSidedIdeal.mul_mem_left _ _ _
      (interp_mem_span_violatedIdem_of_passesViolated h.1)) (ih h.2)

variable (θ P fuel) in
/-- A test that a raw element is in the two-sided ideal `A f A` of the violated idempotent: all
its words pass through a violated state, or it straightens to the same element as one of the
given raw elements `facs`, all of whose words pass through a violated state. -/
def isViolatedElt (facs : List (RawElt S V numRed)) (x : RawElt S V numRed) : Bool :=
  (x.all fun t => passesViolated t.2) || facs.any fun y =>
    (y.all fun t => passesViolated t.2) && (normalize θ P fuel (x.sub y)).isZero

/-- A raw element that passes `isViolatedElt` is in the two-sided ideal `A f A` of the violated
idempotent. -/
theorem interp_mem_span_violatedIdem_of_isViolatedElt {facs : List (RawElt S V numRed)}
    {x : RawElt S V numRed} (h : isViolatedElt θ P fuel facs x = true) :
    RawElt.interp θ P x ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  rw [isViolatedElt, Bool.or_eq_true, List.any_eq_true] at h
  obtain h | ⟨y, -, hy⟩ := h
  · exact interp_mem_span_violatedIdem_of_all_passesViolated h
  · rw [Bool.and_eq_true] at hy
    have hxy := interp_eq_zero_of_isZero_normalize θ hy.2
    rw [RawElt.interp_sub, sub_eq_zero] at hxy
    exact hxy ▸ interp_mem_span_violatedIdem_of_all_passesViolated hy.1

end ViolatedIdeal

end KLRW.Certificate
