/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.InsertionRelations

/-! # Soundness of straightening by inserting generators

Inserting a generator (`KLRW/Straightening/Insertion.lean`) does not change the value in the KLRW
algebra.

## Main statements

* `value_insertGen`: the result of `insertGen` has the value of the word `g :: w`, for every word
  `w` and every state. That the result is in normal form is not proved.
* `value_insertWord`: `insertWord` multiplies the value by the elements of the generators.

## Proof

By the recursion of `boundedInsertGen` (`insertMeasure`). Every branch applies one relation at the
end of a word (`KLRW/Straightening/InsertionRelations.lean`) and then inserts generators into words
with a smaller measure, which keeps the value by induction.
-/

public section

namespace KLRW.Straightening

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]

/-- The composite of raw elements from `X` to `Y` and from `Y` to `Z` goes from `X` to `Z`. -/
lemma RawElt.isFromTo_comp {X Y Z : List (StrandData V numRed)} {x y : RawElt S V numRed}
    (hx : RawElt.isFromTo X Y x = true) (hy : RawElt.isFromTo Y Z y = true) :
    RawElt.isFromTo X Z (x.comp y) = true := by
  simp only [RawElt.isFromTo, RawElt.comp, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_flatMap, List.mem_filterMap] at hx hy ⊢
  rintro _ ⟨t, ht, u, hu, h⟩
  split_ifs at h
  cases h
  refine ⟨(hx t ht).1, ?_⟩
  have h₁ : runGens t.2.src t.2.gens = some Y := (hx t ht).2
  have h₂ : runGens u.2.src u.2.gens = some Z := (hy u hu).2
  rw [RawWord.target?, runGens_append, h₁, Option.bind_some, ← (hy u hu).1, h₂]

/-! ## Soundness -/

/-- A word whose run reaches the next crossing starts with it. -/
lemma eq_cons_of_runReaches {h : ℕ} {w : List RawGen} (hr : runReaches (h + 1) h w = true) :
    w = .cross (h + 1) :: w.tail := by
  rcases w with _ | ⟨_ | j, w⟩ <;> simp_all [runReaches]

section Soundness

variable [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] (θ : KLRWParams S Γ)
variable (P : KLRWStructure Γ numRed) (src : List (StrandData V numRed))

/-- The step of `boundedInsertGen` for a dot after a crossing. -/
lemma value_boundedInsertGen_dot_cross (p h : ℕ) (w : List RawGen)
    (hd : ∀ q u, numCrossings u ≤ numCrossings w →
      (boundedInsertGen (.ofParams θ P) src.toArray (.dot q) u).1.value θ P src =
        gensValue θ P src (.dot q :: u))
    (hc : ∀ u, numCrossings u ≤ numCrossings w →
      (boundedInsertGen (.ofParams θ P) src.toArray (.cross h) u).1.value θ P src =
        gensValue θ P src (.cross h :: u)) :
    (boundedInsertGen (.ofParams θ P) src.toArray (.dot p) (.cross h :: w)).1.value θ P src =
      gensValue θ P src (.dot p :: .cross h :: w) := by
  rw [boundedInsertGen]
  split_ifs with h₁ h₂
  · subst h₁
    rw [gensValue_dot_cross θ p.le_succ fun st => exists_rule_dot_left θ P st p]
    refine (InsertsDot.value_addCorrections (fun q u hu => hd q u hu) _ _ _ _ _).trans ?_
    exact congrArg (· + _)
      (BoundedResult.value_bind_eq_gensValue_cons (fun u hu => hc u hu) (hd _ w le_rfl))
  · subst h₂
    rw [gensValue_dot_cross θ le_rfl fun st => exists_rule_dot_right θ P st h]
    refine (InsertsDot.value_addCorrections (fun q u hu => hd q u hu) _ _ _ _ _).trans ?_
    exact congrArg (· + _)
      (BoundedResult.value_bind_eq_gensValue_cons (fun u hu => hc u hu) (hd _ w le_rfl))
  · rw [gensValue_dot_cross_of_ne θ h₁ h₂]
    exact BoundedResult.value_bind_eq_gensValue_cons (fun u hu => hc u hu) (hd p w le_rfl)

/-- The step of `boundedInsertGen` for a crossing after an equal crossing. -/
lemma value_boundedInsertGen_cross_self (h : ℕ) (w : List RawGen)
    (hd : ∀ q u, numCrossings u ≤ numCrossings w →
      (boundedInsertGen (.ofParams θ P) src.toArray (.dot q) u).1.value θ P src =
        gensValue θ P src (.dot q :: u)) :
    (boundedInsertGen (.ofParams θ P) src.toArray (.cross h) (.cross h :: w)).1.value θ P src =
      gensValue θ P src (.cross h :: .cross h :: w) := by
  rw [boundedInsertGen, ite_eq_left rfl]
  split
  · next c hts =>
    rw [gensValue_bigon θ hts]
    split_ifs with hc <;>
      simp [BoundedResult.word, BoundedResult.comb, InsertResult.value, DotComb.toGenComb, hc]
  · next ts _ hts =>
    rw [gensValue_bigon θ hts]
    exact (InsertsDot.value_addProducts (fun q u hu => hd q u hu) _ _ _ _ _).trans (by simp)
  · exact InsertResult.value_word θ P src _

/-- The step of `boundedInsertGen` for a crossing after another crossing. -/
lemma value_boundedInsertGen_cross_cross {k h : ℕ} (h₁ : k ≠ h) (w : List RawGen)
    (hd : ∀ q u, numCrossings u ≤ numCrossings w →
      (boundedInsertGen (.ofParams θ P) src.toArray (.dot q) u).1.value θ P src =
        gensValue θ P src (.dot q :: u))
    (hk : (boundedInsertGen (.ofParams θ P) src.toArray (.cross k) w).1.value θ P src =
      gensValue θ P src (.cross k :: w))
    (hh : ∀ u, runReaches k h w = true → numCrossings u ≤ numCrossings w + 1 →
      (boundedInsertGen (.ofParams θ P) src.toArray (.cross h) u).1.value θ P src =
        gensValue θ P src (.cross h :: u)) :
    (boundedInsertGen (.ofParams θ P) src.toArray (.cross k) (.cross h :: w)).1.value θ P src =
      gensValue θ P src (.cross k :: .cross h :: w) := by
  rw [boundedInsertGen, ite_eq_right h₁]
  split_ifs with h₂ h₃ h₄
  · rw [BoundedResult.value_cons, hk, ← gensValue_cons, gensValue_cross_cross θ (.inl h₂)]
  · subst h₄
    have hw := numCrossings_tail_of_runReaches h₃
    refine Eq.trans ?_ (congrArg (fun v => gensValue θ P src (.cross (h + 1) :: .cross h :: v))
      (eq_cons_of_runReaches h₃).symm)
    refine (InsertsDot.value_addCorrections (fun q u hu => hd q u (by omega)) _ _ _ _ _).trans ?_
    rw [gensValue_braid, BoundedResult.value_cons, BoundedResult.value_cons, hh _ h₃ (by omega),
      ← gensValue_cons, ← gensValue_cons]
  · have hlt : h + 1 < k := Nat.lt_of_le_of_ne (lt_of_runReaches h₃) h₄
    rw [gensValue_cross_cross θ (.inr hlt)]
    exact BoundedResult.value_bind_eq_gensValue_cons (fun u hu => hh u h₃ (by simpa using hu)) hk
  · exact InsertResult.value_word θ P src _

/-- **Soundness of `boundedInsertGen`.** Inserting a generator does not change the value of a
word. -/
theorem value_boundedInsertGen : ∀ (g : RawGen) (w : List RawGen),
    (boundedInsertGen (.ofParams θ P) src.toArray g w).1.value θ P src =
      gensValue θ P src (g :: w)
  | g, [] => by rw [boundedInsertGen]; exact InsertResult.value_word θ P src _
  | .cross k, .dot q :: w => by rw [boundedInsertGen]; exact InsertResult.value_word θ P src _
  | .dot p, .dot q :: w => by
    rw [boundedInsertGen]
    split_ifs
    · exact InsertResult.value_word θ P src _
    · rw [BoundedResult.value_cons, value_boundedInsertGen (.dot p) w, ← gensValue_cons,
        gensValue_dot_dot]
  | .dot p, .cross h :: w => value_boundedInsertGen_dot_cross θ P src p h w
      (fun q u hu => value_boundedInsertGen (.dot q) u)
      fun u hu => value_boundedInsertGen (.cross h) u
  | .cross k, .cross h :: w =>
    if h₁ : k = h then
      h₁ ▸ value_boundedInsertGen_cross_self θ P src k w
        fun q u hu => value_boundedInsertGen (.dot q) u
    else value_boundedInsertGen_cross_cross θ P src h₁ w
      (fun q u hu => value_boundedInsertGen (.dot q) u) (value_boundedInsertGen (.cross k) w)
      fun u hr hu =>
        have hlt := lt_of_runReaches hr
        value_boundedInsertGen (.cross h) u
termination_by g w => insertMeasure g w
decreasing_by
  all_goals
    simp only [insertMeasure, Prod.lex_def, numCrossings_dot_cons, numCrossings_cross_cons,
      List.length_cons, true_and]
    omega

/-- **Soundness of `insertGen`.** Inserting a generator does not change the value of a word. -/
theorem value_insertGen (g : RawGen) (w : List RawGen) :
    (insertGen (.ofParams θ P) src.toArray g w).value θ P src = gensValue θ P src (g :: w) :=
  value_boundedInsertGen θ P src g w

/-- **Soundness of `insertWord`.** Inserting a word multiplies the value by the elements of its
generators. -/
theorem value_insertWord (gens : List RawGen) (r : InsertResult S) :
    (insertWord (.ofParams θ P) src.toArray gens r).value θ P src =
      gensProd θ P gens * r.value θ P src := by
  induction gens with
  | nil => simp [insertWord, gensProd]
  | cons g gens ih =>
    refine (InsertResult.value_bind (fun w _ => (value_insertGen θ P src g w).trans
      (gensValue_cons θ P src g w)) _ _).trans ?_
    exact (congrArg _ ih).trans (by simp [gensProd, mul_assoc])

end Soundness

end KLRW.Straightening
