/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Normalize
public import KLRW.Straightening.RuleSoundness

/-! # Soundness of straightening

This file proves that the straightening engine of `KLRW.Straightening.Normalize` is sound for the
interpretation `RawElt.interp θ P` of raw elements in the KLRW algebra `KLRWAlg θ P`
(`KLRW.Straightening.Interpretation`).

## Main statements

* `applyAt_sound`: one rewriting step does not change the value of a raw word. There is no side
  condition: words with an invalid source or an out-of-range generator are `0` on both sides.
* `applySteps_sound`, `interp_addTerm`, `interp_normalizeLoop`, `interp_normalize`: the
  normalization loop does not change the value of a raw element.
* `interp_eq_zero_of_isZero_normalize`: **soundness of straightening**. If `x` straightens to an
  element with vanishing coefficients, then `x` is zero in the KLRW algebra.

Every local rule is an instance of a defining relation (`LocalRule.exists_wordRule` in
`KLRW/Straightening/RuleSoundness.lean`). The planner (`plan`) needs no proof: every step it
proposes goes through `applyAt`, which checks the side conditions of the rule.
-/

@[expose] public section

namespace KLRW.Straightening

open KLRWObject

variable {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed}

variable [DecidableEq V] {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## Values of raw elements -/

/-- Adding a term to a raw element adds its value. -/
theorem interp_addTerm (t : S × RawWord V numRed) (x : RawElt S V numRed) :
    RawElt.interp θ P (addTerm t x) = t.1 • t.2.interp θ P + RawElt.interp θ P x := by
  induction x with
  | nil => simp [addTerm]
  | cons u x ih =>
    simp only [addTerm]
    split_ifs with hu
    · rw [RawElt.interp_cons, RawElt.interp_cons, add_smul, hu]
      abel
    · rw [RawElt.interp_cons, RawElt.interp_cons, ih]
      abel

section IsZero

variable [DecidableEq S]

/-- A raw element all of whose coefficients vanish is zero. -/
theorem RawElt.interp_eq_zero_of_isZero {x : RawElt S V numRed} (h : RawElt.isZero x = true) :
    RawElt.interp θ P x = 0 := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    simp only [RawElt.isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [RawElt.interp_cons, h.1, zero_smul, zero_add, ih h.2]

end IsZero

/-- A combination of raw words that all start at the same invalid state is zero. -/
lemma interp_map_of_isValid_eq_false {src : List (StrandData V numRed)}
    (h : RawState.isValid P src = false) (f : List RawGen → List RawGen)
    (x : List (S × List RawGen)) : RawElt.interp θ P (x.map fun t => (t.1, ⟨src, f t.2⟩)) = 0 := by
  refine RawElt.interp_eq_zero θ fun t ht => RawWord.interp_of_isValid_eq_false θ ?_
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
  exact h

/-! ## Soundness of a rewriting step -/

variable [DecidableRel Γ.Adj]

/-- **Soundness of one rewriting step on raw words.** If `post` runs from `src` to `st`, `sub` runs
from `st`, and the rule `rule` rewrites `sub` at `st` into `rhs`, then replacing `sub` by `rhs` in
the raw word `pre ++ sub ++ post` started at `src` does not change its value. -/
theorem interp_map_rhs {rule : LocalRule} {src st tgt : List (StrandData V numRed)}
    {pre sub post : List RawGen} {rhs : List (S × List RawGen)}
    (hpost : runGens src post = some st) (hsub : runGens st sub = some tgt)
    (h : rule.rhs θ P st sub = some rhs) :
    RawElt.interp θ P (rhs.map fun t => (t.1, ⟨src, pre ++ t.2 ++ post⟩)) =
      (⟨src, pre ++ sub ++ post⟩ : RawWord V numRed).interp θ P := by
  rcases exists_toList_eq_or_isValid_eq_false (P := P) src with ⟨M, rfl⟩ | hv
  · obtain ⟨opost, hopost, rfl⟩ := (runGens_toList_eq_some_iff M post st).1 hpost
    obtain ⟨osub, hosub, -⟩ := (runGens_toList_eq_some_iff _ sub tgt).1 hsub
    obtain ⟨y, hy, hxy⟩ := LocalRule.exists_wordRule θ _ rule hosub h
    cases hpre : toOps? P pre with
    | none =>
      rw [RawElt.interp_map_append_append_of_toOps?_eq_none θ _ (.inl hpre),
        RawWord.interp_of_toOps?_eq_none θ (by simp [toOps?_append_eq_none_iff, hpre])]
    | some opre => exact KLRW.WordRule.interp_context θ hpre hosub hopost hy hxy
  · rw [interp_map_of_isValid_eq_false θ hv (fun g => pre ++ g ++ post),
      RawWord.interp_of_isValid_eq_false θ hv]

/-- **Soundness of `applyAt`.** Applying a local rule inside a raw word does not change its
value. There is no side condition on `w`: if its source is not an object, or one of its
generators is out of range, both sides are `0`. -/
theorem applyAt_sound {rule : LocalRule} {pos len : ℕ} {w : RawWord V numRed}
    {x : RawElt S V numRed} (h : applyAt θ P rule pos len w = some x) :
    RawElt.interp θ P x = w.interp θ P := by
  obtain ⟨st, tgt, rhs, hpost, hsub, hrhs, -, rfl⟩ := exists_of_applyAt_eq_some θ P h
  refine (interp_map_rhs θ hpost hsub hrhs).trans ?_
  rw [List.take_append_take_drop_append_drop]

/-! ## Soundness of normalization -/

/-- **Soundness of `applySteps`.** Applying a list of steps to the term `t` gives a raw element with
the value of `t`. -/
theorem applySteps_sound {steps : List (ℕ × ℕ × LocalRule)} {t : S × RawWord V numRed}
    {x : RawElt S V numRed} (h : applySteps θ P steps t = some x) :
    RawElt.interp θ P x = t.1 • t.2.interp θ P := by
  induction steps generalizing t x with
  | nil =>
    cases h
    simp
  | cons s steps ih =>
    simp only [applySteps] at h
    split at h
    · simp at h
    · rename_i hs
      cases h
      rw [← applyAt_sound θ hs, RawElt.interp_nil, smul_zero]
    · rename_i u corr hs
      obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [RawElt.interp_append, ih hx', RawElt.interp_smul, ← applyAt_sound θ hs,
        RawElt.interp_cons, smul_add, mul_smul]

variable [DecidableEq S]

/-- **Soundness of the normalization loop.** The result has the value of the work list and the
done list together. -/
theorem interp_normalizeLoop (work done : RawElt S V numRed) :
    RawElt.interp θ P (normalizeLoop θ P work done) =
      RawElt.interp θ P work + RawElt.interp θ P done := by
  fun_induction normalizeLoop θ P work done with
  | case1 => simp
  | case2 _ _ _ ht ih => rw [ih, RawElt.interp_cons, ht, zero_smul, zero_add]
  | case3 _ _ _ _ _ ih | case5 _ _ _ _ _ _ _ ih =>
    rw [ih, interp_addTerm, RawElt.interp_cons]
    abel
  | case4 _ _ _ _ _ _ _ hx ih =>
    rw [ih, RawElt.interp_append, applySteps_sound θ hx, RawElt.interp_cons, add_assoc]

/-- **Soundness of normalization.** Straightening does not change the value of a raw element. -/
theorem interp_normalize (x : RawElt S V numRed) :
    RawElt.interp θ P (normalize θ P x) = RawElt.interp θ P x := by
  rw [normalize, interp_normalizeLoop, RawElt.interp_nil, add_zero]

/-- **Soundness of straightening.** If the raw element `x` straightens to an element all of
whose coefficients vanish, then `x` is zero in the KLRW algebra. -/
theorem interp_eq_zero_of_isZero_normalize {x : RawElt S V numRed}
    (h : RawElt.isZero (normalize θ P x) = true) : RawElt.interp θ P x = 0 := by
  rw [← interp_normalize θ x]
  exact RawElt.interp_eq_zero_of_isZero θ h

end KLRW.Straightening
