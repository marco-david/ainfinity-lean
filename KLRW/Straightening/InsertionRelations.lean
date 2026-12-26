/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.InsertionValue
public import KLRW.Straightening.Soundness

/-! # The relations of the KLRW algebra at the end of a word

The insertion algorithm (`KLRW/Straightening/Insertion.lean`) applies the relations to the last
generators of a word, with the constants `InsertRules` and the strands that `strandAfter` finds.
This file proves these relations for the values `gensValue` of the words.

## Main definitions

* `WordRunsTo src w N`: the word `w` runs from `src` to the object `N`, and `sourcePos` finds the
  strands of `N`.

## Main statements

* `gensValue_eq_zero_or_wordRunsTo`: a word that is not zero runs to an object.
* `gensValue_append_eq_of_rule`: a local rule of `KLRW/Straightening/LocalRule.lean` can be applied
  at the end of a word.
* `gensValue_dot_dot`, `gensValue_cross_cross`, `gensValue_dot_cross_of_ne`, `gensValue_dot_cross`,
  `gensValue_bigon`, `gensValue_braid`: the relations that the algorithm uses.
-/

public section

namespace KLRW.Straightening

open KLRWObject

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]

/-! ## The rules at the strands of a state -/

section Rules

variable [DecidableRel Γ.Adj] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
variable (st : List (StrandData V numRed)) (h : ℕ)

/-- A dot on the left strand of a crossing: the correction terms are given by
`InsertRules.dotTerms`. -/
lemma exists_rule_dot_left : ∃ rule : LocalRule, rule.rhs θ P st [.dot h, .cross h] =
    some ((1, [.cross h, .dot (h + 1)]) ::
      (InsertRules.dotTerms (InsertRules.ofParams θ P).dotLeft st[h]? st[h + 1]?).toGenComb) := by
  cases hb : sameBlackAt st h with
  | none =>
    refine ⟨.dotSlideLeft, ?_⟩
    rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
      simp_all [LocalRule.rhs, sameBlackAt, atCross, InsertRules.dotTerms, DotComb.toGenComb]
  | some i =>
    obtain ⟨h₁, h₂⟩ := getElem?_of_sameBlackAt hb
    exact ⟨.dotCrossLeft, by
      simp [LocalRule.rhs, hb, h₁, h₂, InsertRules.dotTerms, InsertRules.ofParams,
        DotComb.toGenComb]⟩

/-- A dot on the right strand of a crossing: the correction terms are given by
`InsertRules.dotTerms`. -/
lemma exists_rule_dot_right : ∃ rule : LocalRule, rule.rhs θ P st [.dot (h + 1), .cross h] =
    some ((1, [.cross h, .dot h]) ::
      (InsertRules.dotTerms (InsertRules.ofParams θ P).dotRight st[h]? st[h + 1]?).toGenComb) := by
  cases hb : sameBlackAt st h with
  | none =>
    refine ⟨.dotSlideRight, ?_⟩
    rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
      simp_all [LocalRule.rhs, sameBlackAt, atCross, InsertRules.dotTerms, DotComb.toGenComb]
  | some i =>
    obtain ⟨h₁, h₂⟩ := getElem?_of_sameBlackAt hb
    exact ⟨.dotCrossRight, by
      simp [LocalRule.rhs, hb, h₁, h₂, InsertRules.dotTerms, InsertRules.ofParams,
        DotComb.toGenComb]⟩

/-- A bigon: the right side is given by `InsertRules.bigonTerms`. -/
lemma exists_rule_bigon {ts : DotComb S}
    (hts : (InsertRules.ofParams θ P).bigonTerms h st[h]? st[h + 1]? = some ts) :
    ∃ rule : LocalRule, rule.rhs θ P st [.cross h, .cross h] = some ts.toGenComb := by
  rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
    simp only [h₁, h₂, InsertRules.bigonTerms, InsertRules.ofParams, reduceCtorEq,
      Option.some.injEq, decide_eq_true_eq] at hts
  · split_ifs at hts with hij ha ha' <;> cases hts
    · exact ⟨.bigonSame, by
        simp [LocalRule.rhs, sameBlackAt, atCross, h₁, h₂, hij, DotComb.toGenComb]⟩
    · exact ⟨.bigonAdjacent, by simp [LocalRule.rhs, atCross, h₁, h₂, ha, DotComb.toGenComb]⟩
    · exact absurd ha.symm ha'
    · exact ⟨.bigonFar, by simp [LocalRule.rhs, atCross, h₁, h₂, ha, hij, DotComb.toGenComb]⟩
  · exact ⟨.bigonRedRight, by simp [LocalRule.rhs, atCross, h₁, h₂, ← hts, DotComb.toGenComb]⟩
  · exact ⟨.bigonRedLeft, by simp [LocalRule.rhs, atCross, h₁, h₂, ← hts, DotComb.toGenComb]⟩

/-- If the braid relation has no correction, then `InsertRules.braidTerms` is empty. -/
lemma InsertRules.braidTerms_eq_nil (hc : braidHasCorrection (Γ := Γ) st h = false) :
    (InsertRules.ofParams θ P).braidTerms h st[h]? st[h + 1]? st[h + 2]? = [] := by
  rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
    rcases h₃ : st[h + 2]? with _ | ⟨i' | m''⟩ <;> try rfl
  all_goals simp only [braidHasCorrection, atBraid, h₁, h₂, h₃, decide_eq_false_iff_not] at hc
  · exact ite_eq_right fun hi => hc ⟨hi.1.symm, of_decide_eq_true hi.2⟩
  · exact ite_eq_right fun hi => hc hi.symm

/-- A braid: the correction terms are given by `InsertRules.braidTerms`. -/
lemma exists_rule_braid : ∃ rule : LocalRule,
    rule.rhs θ P st [.cross (h + 1), .cross h, .cross (h + 1)] =
      some ((1, [.cross h, .cross (h + 1), .cross h]) ::
        ((InsertRules.ofParams θ P).braidTerms h st[h]? st[h + 1]? st[h + 2]?).toGenComb) := by
  by_cases hc : braidHasCorrection (Γ := Γ) st h = true
  · rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
      rcases h₃ : st[h + 2]? with _ | ⟨i' | m''⟩ <;>
      simp only [braidHasCorrection, atBraid, h₁, h₂, h₃, decide_eq_true_eq, Bool.false_eq_true]
        at hc
    · obtain ⟨rfl, ha⟩ := hc
      exact ⟨.braidAdjacent, by simp [LocalRule.rhs, atBraid, h₁, h₂, h₃,
        InsertRules.braidTerms, InsertRules.ofParams, DotComb.toGenComb, ha]⟩
    · subst hc
      exact ⟨.braidRed, by simp [LocalRule.rhs, atBraid, h₁, h₂, h₃,
        InsertRules.braidTerms, InsertRules.ofParams, DotComb.toGenComb]⟩
  · refine ⟨.braid, ?_⟩
    rw [InsertRules.braidTerms_eq_nil θ P st h (Bool.eq_false_of_not_eq_true hc)]
    simp [LocalRule.rhs, hc, DotComb.toGenComb]

omit [DecidableRel Γ.Adj] [CommRing S] in
/-- There is no correction for a dot if the crossing is out of range. -/
lemma InsertRules.dotTerms_none (c : V → S) (a : Option (StrandData V numRed)) :
    InsertRules.dotTerms c a none = [] := by
  rcases a with _ | ⟨i | m⟩ <;> rfl

omit [CommRing S] in
/-- There is no correction of a braid relation if the braid is out of range. -/
lemma InsertRules.braidTerms_none (R : InsertRules S V numRed)
    (a b : Option (StrandData V numRed)) :
    R.braidTerms h a b none = [] := by
  rcases a with _ | ⟨i | m⟩ <;> rcases b with _ | ⟨j | m'⟩ <;> rfl

end Rules

/-! ## Generators in range -/

section Range

variable [Fintype V] {P : KLRWStructure Γ numRed}
omit [DecidableEq V]

/-- A pair of generators names moves if and only if both generators are in range. -/
lemma toOps?_pair_eq_none_iff {g g' : RawGen} :
    toOps? P [g, g'] = none ↔ g.toOp? P = none ∨ g'.toOp? P = none := by
  cases h : g.toOp? P <;> cases h' : g'.toOp? P <;> simp [h, h']

/-- A crossing is out of range if the second strand does not exist. -/
lemma toOp?_cross_eq_none_iff {k : ℕ} :
    (RawGen.cross k).toOp? P = none ↔ P.numStrands ≤ k + 1 := by
  simp only [RawGen.toOp?]
  split_ifs with h
  · exact iff_of_false not_false (by omega)
  · exact iff_of_true rfl (by omega)

/-- If a dot at a position `p ≤ h + 1` or the crossing `h` is out of range, then the crossing
is. -/
lemma toOp?_cross_eq_none_of_dot {p h : ℕ} (hp : p ≤ h + 1)
    (hs : toOps? P [.dot p, .cross h] = none) : (RawGen.cross h).toOp? P = none := by
  refine (toOps?_pair_eq_none_iff.1 hs).elim (fun h' => toOp?_cross_eq_none_iff.2 ?_) id
  simp only [RawGen.toOp?] at h'
  split_ifs at h'
  omega

/-- If a braid is out of range, then its upper crossing is. -/
lemma toOp?_cross_eq_none_of_braid {h : ℕ}
    (hs : toOps? P [.cross (h + 1), .cross h, .cross (h + 1)] = none) :
    (RawGen.cross (h + 1)).toOp? P = none := by
  by_contra h₂
  have h₁ : (RawGen.cross h).toOp? P ≠ none := fun h₁ =>
    h₂ (toOp?_cross_eq_none_iff.2 (by rw [toOp?_cross_eq_none_iff] at h₁; omega))
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h₁
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h₂
  simp [ha, hb] at hs

end Range

/-! ## The strands after a word -/

section Relations

variable [Fintype V] {P : KLRWStructure Γ numRed} {src : List (StrandData V numRed)}

omit [DecidableEq V] in
variable (src) in
/-- The word `w` runs from `src` to the object `N`, and `sourcePos` finds the strands of `N`. The
second condition can fail after a crossing of two red strands; then the value is zero. -/
structure WordRunsTo (w : List RawGen) (N : KLRWObject P) : Prop where
  /-- The word runs to `N`. -/
  run : runGens src w = some N.toList
  /-- The strands of `N` are found at the source. -/
  strand : ∀ p, N.toList[p]? = src[sourcePos w p]?

namespace WordRunsTo

variable {w : List RawGen} {N : KLRWObject P} (hN : WordRunsTo src w N)
include hN

lemma strandAfter_eq (p : ℕ) : strandAfter src.toArray w p = N.toList[p]? := by
  rw [strandAfter, List.getElem?_toArray, hN.strand]

lemma endState_eq : endState src w = N.toList :=
  (endState_eq_of_runGens_eq_some hN.run).1

end WordRunsTo

variable (θ : KLRWParams S Γ) [DecidableRel Γ.Adj]

/-- A word followed by a crossing in range is zero or runs to an object, if the word does. -/
lemma WordRunsTo.cross {w : List RawGen} {N : KLRWObject P} (hN : WordRunsTo src w N)
    (l : Fin (P.numStrands - 1)) : gensValue θ P src (.cross l.val :: w) = 0 ∨
      ∃ N' : KLRWObject P, WordRunsTo src (.cross l.val :: w) N' := by
  have hg := RawGen.toOp?_cross_val l
  have hrun : runGens N.toList [.cross l.val] = some ((StrandGenOp.cross l).apply N).toList :=
    (runGens_toList_eq_some_iff N _ _).2 ⟨[.cross l], by simp [hg], rfl⟩
  by_cases hr : (isRedAt N.toList l && isRedAt N.toList (l + 1)) = true
  · have := interp_map_rhs θ (P := P) (rule := .crossTwoRed) (pre := []) hN.run hrun
      (rhs := []) (by simp only [LocalRule.rhs, hr, ↓reduceIte])
    exact .inl (by simpa [gensValue] using this.symm)
  · refine .inr ⟨(StrandGenOp.cross l).apply N, ?_, fun p => ?_⟩
    · rw [← List.singleton_append, runGens_append, hN.run]
      exact hrun
    rw [← apply_toList N hg, RawGen.apply, ite_eq_right hr,
      getElem?_swapAdj _ _ _ (by rw [length_toList]; omega), sourcePos, ← hN.strand]
    split_ifs <;> rfl

/-- A word that is not zero runs to an object, where `sourcePos` finds the strands. -/
lemma gensValue_eq_zero_or_wordRunsTo : ∀ w : List RawGen,
    gensValue θ P src w = 0 ∨ ∃ N : KLRWObject P, WordRunsTo src w N
  | [] => by
    rcases exists_toList_eq_or_isValid_eq_false (P := P) src with ⟨M, rfl⟩ | hv
    · exact .inr ⟨M, rfl, fun _ => rfl⟩
    · exact .inl (RawWord.interp_of_isValid_eq_false θ hv)
  | g :: w => by
    rcases gensValue_eq_zero_or_wordRunsTo w with h | ⟨N, hN⟩
    · exact .inl (gensValue_append_eq_zero θ P [g] h)
    cases hg : g.toOp? P with
    | none => exact .inl (RawWord.interp_of_toOps?_eq_none θ (by simp [hg]))
    | some op =>
      rcases g with q | k
      · obtain ⟨q, rfl, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 hg
        refine .inr ⟨N, ?_, hN.strand⟩
        rw [runGens_cons_eq_some_iff]
        exact ⟨_, hN.run, by simp [RawGen.inRange], rfl⟩
      · obtain ⟨l, rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 hg
        exact hN.cross θ l

/-! ## The relations at the end of a word -/

/-- **A relation at the end of a word.** If at every object `N` where `w` ends a local rule
rewrites `sub` into `rhs`, then `sub ++ w` has the value of the products of `rhs` with `w`. The
second condition is about words `sub` that are out of range. -/
lemma gensValue_append_eq_of_rule {w sub : List RawGen} {rhs : GenComb S}
    (h : ∀ N : KLRWObject P, WordRunsTo src w N →
      ∃ rule : LocalRule, rule.rhs θ P N.toList sub = some rhs)
    (h0 : ∀ N : KLRWObject P, WordRunsTo src w N → toOps? P sub = none →
      ∀ t ∈ rhs, toOps? P t.2 = none) :
    gensValue θ P src (sub ++ w) = GenComb.value θ P src (rhs.map fun t => (t.1, t.2 ++ w)) := by
  rcases gensValue_eq_zero_or_wordRunsTo θ (P := P) (src := src) w with hw | ⟨N, hN⟩
  · rw [GenComb.value_map_append_eq_zero fun t _ => gensValue_append_eq_zero θ P _ hw,
      gensValue_append_eq_zero θ P _ hw]
  cases hs : toOps? P sub with
  | none =>
    rw [gensValue_append_eq_zero_of_toOps?_eq_none θ P src hs, GenComb.value_map_append_eq_zero
      fun t ht => gensValue_append_eq_zero_of_toOps?_eq_none θ P src (h0 N hN hs t ht) w]
  | some ops =>
    obtain ⟨rule, hr⟩ := h N hN
    have hrun := (runGens_toList_eq_some_iff N _ _).2 ⟨ops, hs, rfl⟩
    have := interp_map_rhs θ (pre := []) hN.run hrun hr
    simpa [GenComb.value, gensValue, RawElt.interp, Function.comp_def] using this.symm

/-- `gensValue_append_eq_of_rule` for a rule that replaces `sub` by `sub'` plus corrections
`ts`. -/
lemma gensValue_append_eq_add_of_rule {w sub sub' : List RawGen} {ts : GenComb S}
    (h : ∀ N : KLRWObject P, WordRunsTo src w N →
      ∃ rule : LocalRule, rule.rhs θ P N.toList sub = some ((1, sub') :: ts))
    (h0 : ∀ N : KLRWObject P, WordRunsTo src w N → toOps? P sub = none →
      toOps? P sub' = none ∧ ts = []) :
    gensValue θ P src (sub ++ w) = gensValue θ P src (sub' ++ w) +
      GenComb.value θ P src (ts.map fun t => (t.1, t.2 ++ w)) := by
  rw [gensValue_append_eq_of_rule θ h fun N hN hs t ht => ?_, List.map_cons, GenComb.value_cons,
    one_smul]
  obtain ⟨hs', rfl⟩ := h0 N hN hs
  rwa [List.mem_singleton.1 ht]

/-- If a local rule replaces the generator `g` after the word `w` by zero, then `g :: w` has the
value zero. This applies to a dot on a red strand and to a crossing of two red strands. -/
lemma gensValue_eq_zero_of_rule {w : List RawGen} {g : RawGen} {rule : LocalRule}
    (h : rule.rhs θ P (endState src w) [g] = some []) : gensValue θ P src (g :: w) = 0 := by
  have := gensValue_append_eq_of_rule θ (P := P) (src := src) (w := w) (sub := [g]) (rhs := [])
    (fun N hN => ⟨rule, hN.endState_eq ▸ h⟩) (by simp)
  simpa using this

/-- A relation that replaces a pair of generators by the same generators in the other order. -/
lemma gensValue_swap {w : List RawGen} {a b : RawGen}
    (h : ∀ st : List (StrandData V numRed),
      ∃ rule : LocalRule, rule.rhs θ P st [a, b] = some [(1, [b, a])]) :
    gensValue θ P src (a :: b :: w) = gensValue θ P src (b :: a :: w) := by
  refine (gensValue_append_eq_add_of_rule θ (sub := [a, b]) (sub' := [b, a]) (ts := [])
    (fun N _ => h N.toList) fun N _ hs => ⟨?_, rfl⟩).trans (by simp)
  rwa [toOps?_pair_eq_none_iff, or_comm, ← toOps?_pair_eq_none_iff]

lemma gensValue_dot_dot (p q : ℕ) (w : List RawGen) :
    gensValue θ P src (.dot p :: .dot q :: w) = gensValue θ P src (.dot q :: .dot p :: w) :=
  gensValue_swap θ fun _ => ⟨.dotDotComm, rfl⟩

lemma gensValue_cross_cross {k h : ℕ} (hk : k + 1 < h ∨ h + 1 < k) (w : List RawGen) :
    gensValue θ P src (.cross k :: .cross h :: w) =
      gensValue θ P src (.cross h :: .cross k :: w) :=
  gensValue_swap θ fun _ => ⟨.crossCrossComm, ite_eq_left hk.symm⟩

lemma gensValue_dot_cross_of_ne {p h : ℕ} (hp : p ≠ h) (hp' : p ≠ h + 1) (w : List RawGen) :
    gensValue θ P src (.dot p :: .cross h :: w) = gensValue θ P src (.cross h :: .dot p :: w) :=
  gensValue_swap θ fun _ => ⟨.crossDotFarComm, ite_eq_left ⟨hp, hp'⟩⟩

/-- A dot `p` on a strand of the crossing `h` becomes the dot `q` before the crossing, with the
correction `InsertRules.dotTerms c`, if a local rule says so at every state. -/
lemma gensValue_dot_cross {p q h : ℕ} {c : V → S} (hp : p ≤ h + 1)
    (hr : ∀ st : List (StrandData V numRed), ∃ rule : LocalRule,
      rule.rhs θ P st [.dot p, .cross h] = some ((1, [.cross h, .dot q]) ::
        (InsertRules.dotTerms c st[h]? st[h + 1]?).toGenComb)) (w : List RawGen) :
    gensValue θ P src (.dot p :: .cross h :: w) = gensValue θ P src (.cross h :: .dot q :: w) +
      GenComb.value θ P src ((InsertRules.dotTerms c (strandAfter src.toArray w h)
        (strandAfter src.toArray w (h + 1))).toGenComb.map fun t => (t.1, t.2 ++ w)) := by
  refine gensValue_append_eq_add_of_rule θ (sub := [.dot p, .cross h])
    (sub' := [.cross h, .dot q])
    (fun N hN => by simpa only [hN.strandAfter_eq] using hr N.toList) fun N hN hs => ?_
  have hh := toOp?_cross_eq_none_of_dot hp hs
  rw [hN.strandAfter_eq, hN.strandAfter_eq, getElem?_toList_of_le N (toOp?_cross_eq_none_iff.1 hh),
    InsertRules.dotTerms_none]
  exact ⟨toOps?_pair_eq_none_iff.2 (.inl hh), rfl⟩

/-- The bigon relation, as `InsertRules.bigonTerms` states it. -/
lemma gensValue_bigon {h : ℕ} {w : List RawGen} {ts : DotComb S}
    (hts : (InsertRules.ofParams θ P).bigonTerms h (strandAfter src.toArray w h)
      (strandAfter src.toArray w (h + 1)) = some ts) :
    gensValue θ P src (.cross h :: .cross h :: w) =
      GenComb.value θ P src (ts.toGenComb.map fun t => (t.1, t.2 ++ w)) := by
  refine gensValue_append_eq_of_rule θ (sub := [.cross h, .cross h]) (fun N hN => ?_)
    fun N hN hs => ?_ <;> rw [hN.strandAfter_eq, hN.strandAfter_eq] at hts
  · exact exists_rule_bigon θ P N.toList h hts
  · rw [toOps?_pair_eq_none_iff, or_self, toOp?_cross_eq_none_iff] at hs
    rw [getElem?_toList_of_le N hs] at hts
    rcases N.toList[h]? with _ | ⟨i | m⟩ <;> simp [InsertRules.bigonTerms] at hts

/-- The braid relation, as `InsertRules.braidTerms` states it. -/
lemma gensValue_braid (h : ℕ) (w : List RawGen) :
    gensValue θ P src (.cross (h + 1) :: .cross h :: .cross (h + 1) :: w) =
      gensValue θ P src (.cross h :: .cross (h + 1) :: .cross h :: w) +
      GenComb.value θ P src (((InsertRules.ofParams θ P).braidTerms h
        (strandAfter src.toArray w h) (strandAfter src.toArray w (h + 1))
          (strandAfter src.toArray w (h + 2))).toGenComb.map fun t => (t.1, t.2 ++ w)) := by
  refine gensValue_append_eq_add_of_rule θ (sub := [.cross (h + 1), .cross h, .cross (h + 1)])
    (sub' := [.cross h, .cross (h + 1), .cross h])
    (fun N hN => by simpa only [hN.strandAfter_eq] using exists_rule_braid θ P N.toList h)
    fun N hN hs => ?_
  have hh := toOp?_cross_eq_none_of_braid hs
  rw [hN.strandAfter_eq, hN.strandAfter_eq, hN.strandAfter_eq,
    getElem?_toList_of_le N (toOp?_cross_eq_none_iff.1 hh), InsertRules.braidTerms_none]
  cases h' : (RawGen.cross h).toOp? P <;> simp [hh, h', DotComb.toGenComb]

end Relations

end KLRW.Straightening
