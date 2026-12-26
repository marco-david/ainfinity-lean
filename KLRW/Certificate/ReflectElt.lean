/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip
public import KLRW.Straightening.Interpretation

/-! # The reflection of raw words and raw elements

The reflection of diagrams in a horizontal line (`KLRW.KLRWAlg.flip`) reverses a word and starts it
at its end. This file computes it on raw words and raw elements.

## Main definitions

* `reflectWord`, `reflectElt`: the reflection of raw words and raw elements.

## Main statements

* `interp_reflectWord`, `interp_reflectElt`: this reflection is the one of the algebra.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ}

/-! ## The reflection of raw elements -/

section Reflection

omit [DecidableEq V] in
/-- Generators and then the same generators in the reversed order lead back to the first state.
The case of a word of crossings is `KLRW.Straightening.endState_reverse_endState`. -/
lemma endState_endState_reverse (st : List (StrandData V numRed)) (gens : List RawGen) :
    endState (endState st gens) gens.reverse = st := by
  induction gens with
  | nil => rfl
  | cons g gens ih =>
    have hg (s : List (StrandData V numRed)) : g.apply (g.apply s) = s := by
      cases g
      exacts [rfl, RawGen.apply_cross_apply_cross _ s]
    rw [List.reverse_cons, endState_append, endState_cons, endState_cons, endState_nil, hg, ih]

/-- The reflection of a raw word in a horizontal line: it starts at the end of `w`, with the
generators in the reversed order. -/
def reflectWord (w : RawWord V numRed) : RawWord V numRed :=
  ⟨endState w.src w.gens, w.gens.reverse⟩

/-- The reflection of a raw element in a horizontal line, word by word. -/
def reflectElt {S : Type*} (x : RawElt S V numRed) : RawElt S V numRed :=
  x.map fun t => (t.1, reflectWord t.2)

variable [Fintype V] {P : KLRWStructure Γ numRed}

omit [DecidableEq V] in
/-- The moves of the reversed generators are the reversed moves. -/
lemma toOps?_reverse (gens : List RawGen) :
    toOps? P gens.reverse = (toOps? P gens).map List.reverse := by
  induction gens with
  | nil => rfl
  | cons g gens ih =>
    rw [List.reverse_cons, toOps?_append, ih, toOps?_cons, toOps?_cons, toOps?_nil]
    cases g.toOp? P <;> cases toOps? P gens <;> simp

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-- **The reflection of raw words** is the reflection of the algebra. -/
theorem interp_reflectWord (w : RawWord V numRed) :
    (reflectWord w).interp θ P = (KLRWAlg.flip θ (w.interp θ P)).unop := by
  cases h : toOps? P w.gens with
  | none =>
    rw [RawWord.interp_of_toOps?_eq_none θ h, map_zero, MulOpposite.unop_zero,
      RawWord.interp_of_toOps?_eq_none θ (by rw [reflectWord, toOps?_reverse, h, Option.map_none])]
  | some ops =>
    have hr : toOps? P w.gens.reverse = some ops.reverse := by
      rw [toOps?_reverse, h, Option.map_some]
    by_cases hM : ∃ M : KLRWObject P, M.toList = w.src
    · obtain ⟨M, hM⟩ := hM
      rw [RawWord.interp_of_src_eq θ hM.symm, interpGens_of_toOps?_eq_some θ h,
        KLRWAlg.flip_wordMorph, MulOpposite.unop_op, reflectWord, ← hM, endState_toList M h,
        RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ hr]
    · rw [RawWord.interp_of_forall_ne θ fun M h => hM ⟨M, h⟩, map_zero, MulOpposite.unop_zero]
      refine RawWord.interp_of_forall_ne θ fun N hN => hM ⟨_, (endState_toList N hr).symm.trans ?_⟩
      rw [hN, reflectWord, endState_endState_reverse]

/-- **The reflection of raw elements** is the reflection of the algebra. -/
theorem interp_reflectElt (x : RawElt S V numRed) :
    RawElt.interp θ P (reflectElt x) = (KLRWAlg.flip θ (RawElt.interp θ P x)).unop := by
  induction x with
  | nil => simp [reflectElt]
  | cons t x ih =>
    rw [RawElt.interp_cons, map_add, map_smul, MulOpposite.unop_add, MulOpposite.unop_smul, ← ih,
      ← interp_reflectWord]
    rfl

end Reflection

end KLRW.Certificate
