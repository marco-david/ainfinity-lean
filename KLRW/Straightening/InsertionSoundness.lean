/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Insertion
public import KLRW.Straightening.StepTable

/-! # Soundness of straightening by inserting generators

Inserting a generator (`KLRW/Straightening/Insertion.lean`) does not change the value in the KLRW
algebra.

## Main definitions

* `gensValue θ P src w`: the value of the generators `w`, applied at the state `src`.
* `GenComb.value`, `InsertResult.value`: the values of the data of the algorithm.
* `WordRunsTo src w N`: the word `w` runs from `src` to the object `N`, and `sourcePos` finds the
  strands of `N`.

## Main statements

* `value_insertGen`: `insertGen` straightens `g :: w` without changing the value. There is no
  condition on `w`, on the state, or on the bound for the depth.
* `value_insertWord`: `insertWord` multiplies the value by the elements of the generators.

## Proof

The value of `g :: w` is the product of the element `interpGen θ P g` with the value of `w`. So it
is enough to treat relations at the end of a word (`gensValue_append_eq_of_rule`), and these are the
local rules of `KLRW/Straightening/LocalRule.lean`. They depend on the strands after `w`, which
`strandAfter` finds unless the value of `w` is zero (`gensValue_eq_zero_or_wordRunsTo`).
-/

public section

namespace KLRW.Straightening

open KLRWObject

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

/-! ## Values -/

section Values

variable [Fintype V] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
variable (src : List (StrandData V numRed))

/-- The value in the KLRW algebra of the generators `w`, applied at the state `src`. -/
noncomputable def gensValue (w : List RawGen) : KLRWAlg θ P :=
  (⟨src, w⟩ : RawWord V numRed).interp θ P

/-- The value of a combination of words from the state `src`. -/
noncomputable def GenComb.value (x : GenComb S) : KLRWAlg θ P :=
  (x.map fun t => t.1 • gensValue θ P src t.2).sum

/-- The value of a result, for words from the state `src`. -/
noncomputable def InsertResult.value : InsertResult S → KLRWAlg θ P
  | .word w => gensValue θ P src w
  | .comb x => GenComb.value θ P src x

/-- The product of the elements of the generators `gens`. -/
noncomputable def gensProd (gens : List RawGen) : KLRWAlg θ P :=
  (gens.map (interpGen θ P)).prod

lemma interp_eq_gensValue (w : RawWord V numRed) :
    w.interp θ P = gensValue θ P w.src w.gens := by
  rw [gensValue]

/-- The value of a word followed by a generator. -/
lemma gensValue_cons (g : RawGen) (w : List RawGen) :
    gensValue θ P src (g :: w) = interpGen θ P g * gensValue θ P src w :=
  (interpGen_mul_interp θ g ⟨src, w⟩).symm

/-- The value of the word `w` followed by the word `gens`. -/
lemma gensValue_append (gens w : List RawGen) :
    gensValue θ P src (gens ++ w) = gensProd θ P gens * gensValue θ P src w := by
  induction gens with
  | nil => simp [gensProd]
  | cons g gens ih => rw [List.cons_append, gensValue_cons, ih]; simp [gensProd, mul_assoc]

variable {src} in
/-- A word after a word with the value zero has the value zero. -/
lemma gensValue_append_eq_zero (gens : List RawGen) {w : List RawGen}
    (h : gensValue θ P src w = 0) : gensValue θ P src (gens ++ w) = 0 := by
  rw [gensValue_append, h, mul_zero]

namespace GenComb

@[simp] lemma value_nil : value θ P src [] = 0 := by simp [value]

@[simp] lemma value_cons (t : S × List RawGen) (x : GenComb S) :
    value θ P src (t :: x) = t.1 • gensValue θ P src t.2 + value θ P src x := by
  simp [value]

lemma value_addTerm (c : S) (w : List RawGen) (x : GenComb S) :
    value θ P src (addTerm c w x) = c • gensValue θ P src w + value θ P src x := by
  induction x with
  | nil => simp [addTerm]
  | cons u x ih =>
    simp only [addTerm]
    split_ifs with h
    · rw [value_cons, value_cons, add_smul, h]; abel
    · rw [value_cons, value_cons, ih]; abel

lemma value_addSMul (c : S) (x acc : GenComb S) :
    value θ P src (addSMul c x acc) = c • value θ P src x + value θ P src acc := by
  induction x generalizing acc with
  | nil => simp [addSMul]
  | cons u x ih =>
    rw [addSMul, List.foldl_cons, ← addSMul, ih, value_addTerm, value_cons, smul_add, mul_smul]
    abel

variable {θ P src} in
/-- A combination of words with vanishing values has the value zero. -/
lemma value_eq_zero {x : GenComb S} (h : ∀ t ∈ x, t.1 • gensValue θ P src t.2 = 0) :
    value θ P src x = 0 := by
  rw [value, List.map_congr_left h, List.sum_map_zero]

end GenComb

namespace InsertResult

lemma value_word (w : List RawGen) :
    (word w : InsertResult S).value θ P src = gensValue θ P src w := by
  rw [value]

lemma value_comb (x : GenComb S) : (comb x).value θ P src = GenComb.value θ P src x := by
  rw [value]

lemma value_addTo (c : S) (acc : GenComb S) (r : InsertResult S) :
    GenComb.value θ P src (r.addTo c acc) = c • r.value θ P src + GenComb.value θ P src acc := by
  cases r with
  | word w => exact GenComb.value_addTerm θ P src c w acc
  | comb x => exact GenComb.value_addSMul θ P src c x acc

/-- `InsertResult.cons` multiplies the value by the element of the generator. -/
lemma value_cons (g : RawGen) (r : InsertResult S) :
    (r.cons g).value θ P src = interpGen θ P g * r.value θ P src := by
  cases r with
  | word w => exact gensValue_cons θ P src g w
  | comb x =>
    simp only [cons, value]
    induction x with
    | nil => simp
    | cons t x ih =>
      simp only [List.map_cons, GenComb.value_cons, gensValue_cons, ih, mul_add, mul_smul_comm]

variable [DecidableEq S]

variable {θ P src} in
/-- If `f` multiplies the values of words by `A`, then `InsertResult.bind f` multiplies the value
by `A`. -/
lemma value_bind {f : List RawGen → InsertResult S} {A : KLRWAlg θ P}
    (hf : ∀ w, (f w).value θ P src = A * gensValue θ P src w) (r : InsertResult S) :
    (r.bind f).value θ P src = A * r.value θ P src := by
  cases r with
  | word w => exact hf w
  | comb x =>
    simp only [bind, value]
    suffices h : ∀ acc : GenComb S, GenComb.value θ P src (x.foldl (fun acc t =>
        if t.1 = 0 then acc else (f t.2).addTo t.1 acc) acc) =
          A * GenComb.value θ P src x + GenComb.value θ P src acc by simpa using h []
    induction x with
    | nil => simp
    | cons t x ih =>
      intro acc
      rw [List.foldl_cons, ih, GenComb.value_cons, mul_add, mul_smul_comm]
      split_ifs with h0
      · rw [h0, zero_smul, zero_add]
      · rw [value_addTo, hf]; abel

end InsertResult

end Values

/-! ## Functions that insert a generator -/

section Inserts

variable [Fintype V] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {src : List (StrandData V numRed)}

variable (θ P src) in
/-- The function `f` inserts generators: `f g w` has the value of `g :: w`. -/
def InsertsGen (f : RawGen → List RawGen → InsertResult S) : Prop :=
  ∀ g w, (f g w).value θ P src = gensValue θ P src (g :: w)

namespace InsertsGen

variable [DecidableEq S] {f : RawGen → List RawGen → InsertResult S} (hf : InsertsGen θ P src f)
include hf

lemma value_bind (g : RawGen) (r : InsertResult S) :
    (r.bind (f g)).value θ P src = interpGen θ P g * r.value θ P src :=
  InsertResult.value_bind (fun w => (hf g w).trans (gensValue_cons θ P src g w)) r

lemma value_foldr (gens : List RawGen) (r : InsertResult S) :
    (gens.foldr (fun g r => r.bind (f g)) r).value θ P src =
      gensProd θ P gens * r.value θ P src := by
  induction gens with
  | nil => simp [gensProd]
  | cons g gens ih => rw [List.foldr_cons, hf.value_bind, ih]; simp [gensProd, mul_assoc]

lemma value_addProducts (ts : GenComb S) (w : List RawGen) (acc : GenComb S) :
    GenComb.value θ P src (addProducts f ts w acc) =
      GenComb.value θ P src (ts.map fun t => (t.1, t.2 ++ w)) + GenComb.value θ P src acc := by
  induction ts generalizing acc with
  | nil => simp [addProducts]
  | cons t ts ih =>
    rw [addProducts, List.foldl_cons, ← addProducts, ih, InsertResult.value_addTo, hf.value_foldr,
      List.map_cons, GenComb.value_cons, gensValue_append, InsertResult.value_word]
    abel

lemma value_addCorrections (ts : GenComb S) (w : List RawGen) (main : InsertResult S) :
    (addCorrections f ts w main).value θ P src =
      main.value θ P src + GenComb.value θ P src (ts.map fun t => (t.1, t.2 ++ w)) := by
  cases ts with
  | nil => simp [addCorrections]
  | cons t ts =>
    rw [addCorrections, InsertResult.value_comb, hf.value_addProducts, InsertResult.value_addTo,
      one_smul, GenComb.value_nil, add_zero, add_comm]
    simp

end InsertsGen

end Inserts

/-! ## The rules at the strands of a state -/

section Rules

variable [DecidableRel Γ.Adj] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
variable (st : List (StrandData V numRed)) (h : ℕ)

/-- A dot on the left strand of a crossing: the right side is given by `InsertRules.dotTerms`. -/
lemma exists_rule_dot_left : ∃ rule : LocalRule, rule.rhs θ P st [.dot h, .cross h] =
    some ((1, [.cross h, .dot (h + 1)]) ::
      InsertRules.dotTerms (InsertRules.ofParams θ P).dotLeft st[h]? st[h + 1]?) := by
  cases hb : sameBlackAt st h with
  | none =>
    refine ⟨.dotSlideLeft, ?_⟩
    rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
      simp_all [LocalRule.rhs, sameBlackAt, atCross, InsertRules.dotTerms]
  | some i =>
    obtain ⟨h₁, h₂⟩ := getElem?_of_sameBlackAt hb
    exact ⟨.dotCrossLeft, by
      simp [LocalRule.rhs, hb, h₁, h₂, InsertRules.dotTerms, InsertRules.ofParams]⟩

/-- A dot on the right strand of a crossing: the right side is given by `InsertRules.dotTerms`. -/
lemma exists_rule_dot_right : ∃ rule : LocalRule, rule.rhs θ P st [.dot (h + 1), .cross h] =
    some ((1, [.cross h, .dot h]) ::
      InsertRules.dotTerms (InsertRules.ofParams θ P).dotRight st[h]? st[h + 1]?) := by
  cases hb : sameBlackAt st h with
  | none =>
    refine ⟨.dotSlideRight, ?_⟩
    rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
      simp_all [LocalRule.rhs, sameBlackAt, atCross, InsertRules.dotTerms]
  | some i =>
    obtain ⟨h₁, h₂⟩ := getElem?_of_sameBlackAt hb
    exact ⟨.dotCrossRight, by
      simp [LocalRule.rhs, hb, h₁, h₂, InsertRules.dotTerms, InsertRules.ofParams]⟩

/-- A bigon: the right side is given by `InsertRules.bigonTerms`. -/
lemma exists_rule_bigon {ts : GenComb S}
    (hts : (InsertRules.ofParams θ P).bigonTerms h st[h]? st[h + 1]? = some ts) :
    ∃ rule : LocalRule, rule.rhs θ P st [.cross h, .cross h] = some ts := by
  rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
    simp only [h₁, h₂, InsertRules.bigonTerms, InsertRules.ofParams, reduceCtorEq,
      Option.some.injEq, decide_eq_true_eq] at hts
  · split_ifs at hts with hij ha ha' <;> cases hts
    · exact ⟨.bigonSame, by simp [LocalRule.rhs, sameBlackAt, atCross, h₁, h₂, hij]⟩
    · exact ⟨.bigonAdjacent, by simp [LocalRule.rhs, atCross, h₁, h₂, ha]⟩
    · exact absurd ha.symm ha'
    · exact ⟨.bigonFar, by simp [LocalRule.rhs, atCross, h₁, h₂, ha, hij]⟩
  · exact ⟨.bigonRedRight, by simp [LocalRule.rhs, atCross, h₁, h₂, ← hts]⟩
  · exact ⟨.bigonRedLeft, by simp [LocalRule.rhs, atCross, h₁, h₂, ← hts]⟩

/-- A braid: the correction terms are given by `InsertRules.braidTerms`. -/
lemma exists_rule_braid : ∃ rule : LocalRule,
    rule.rhs θ P st [.cross (h + 1), .cross h, .cross (h + 1)] =
      some ((1, [.cross h, .cross (h + 1), .cross h]) ::
        (InsertRules.ofParams θ P).braidTerms h st[h]? st[h + 1]? st[h + 2]?) := by
  by_cases hc : braidHasCorrection (Γ := Γ) st h = true
  · rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
      rcases h₃ : st[h + 2]? with _ | ⟨i' | m''⟩ <;>
      simp only [braidHasCorrection, atBraid, h₁, h₂, h₃, decide_eq_true_eq, Bool.false_eq_true]
        at hc
    · obtain ⟨rfl, ha⟩ := hc
      exact ⟨.braidAdjacent, by simp [LocalRule.rhs, atBraid, h₁, h₂, h₃,
        InsertRules.braidTerms, InsertRules.ofParams, ha]⟩
    · subst hc
      exact ⟨.braidRed, by simp [LocalRule.rhs, atBraid, h₁, h₂, h₃,
        InsertRules.braidTerms, InsertRules.ofParams]⟩
  · refine ⟨.braid, ?_⟩
    simp only [LocalRule.rhs, hc]
    rcases h₁ : st[h]? with _ | ⟨i | m⟩ <;> rcases h₂ : st[h + 1]? with _ | ⟨j | m'⟩ <;>
      rcases h₃ : st[h + 2]? with _ | ⟨i' | m''⟩ <;>
      simp_all [braidHasCorrection, atBraid, InsertRules.braidTerms, InsertRules.ofParams] <;>
      rintro rfl <;> simp_all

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
  split_ifs <;> simp <;> omega

/-- If a dot next to a crossing, or the crossing, is out of range, then the crossing is. -/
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
/-- The word `w` runs from `src` to the object `N`, and `sourcePos` finds the strands of `N`. -/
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
  have hz (hv : ∀ t ∈ rhs, gensValue θ P src (t.2 ++ w) = 0) :
      GenComb.value θ P src (rhs.map fun t => (t.1, t.2 ++ w)) = 0 :=
    GenComb.value_eq_zero (List.forall_mem_map.2 fun t ht => by rw [hv t ht, smul_zero])
  rcases gensValue_eq_zero_or_wordRunsTo θ (P := P) (src := src) w with hw | ⟨N, hN⟩
  · rw [hz fun t _ => gensValue_append_eq_zero θ P _ hw, gensValue_append_eq_zero θ P _ hw]
  have hn (gens : List RawGen) (hg : toOps? P gens = none) : gensValue θ P src (gens ++ w) = 0 :=
    RawWord.interp_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inl hg))
  cases hs : toOps? P sub with
  | none => rw [hz fun t ht => hn _ (h0 N hN hs t ht), hn _ hs]
  | some ops =>
    obtain ⟨rule, hr⟩ := h N hN
    have hrun := (runGens_toList_eq_some_iff N _ _).2 ⟨ops, hs, rfl⟩
    have := interp_map_rhs θ (pre := []) hN.run hrun hr
    simpa [GenComb.value, gensValue, RawElt.interp, Function.comp_def] using this.symm

/-- A relation that replaces a pair of generators by the same generators in the other order. -/
lemma gensValue_swap {w : List RawGen} {a b : RawGen}
    (h : ∀ st : List (StrandData V numRed),
      ∃ rule : LocalRule, rule.rhs θ P st [a, b] = some [(1, [b, a])]) :
    gensValue θ P src (a :: b :: w) = gensValue θ P src (b :: a :: w) := by
  have := gensValue_append_eq_of_rule θ (P := P) (src := src) (w := w) (fun N _ => h N.toList)
    fun N _ hs t ht => by
      rw [List.mem_singleton.1 ht, toOps?_pair_eq_none_iff, or_comm]
      exact toOps?_pair_eq_none_iff.1 hs
  simpa using this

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
        InsertRules.dotTerms c st[h]? st[h + 1]?)) (w : List RawGen) :
    gensValue θ P src (.dot p :: .cross h :: w) = gensValue θ P src (.cross h :: .dot q :: w) +
      GenComb.value θ P src ((InsertRules.dotTerms c (strandAfter src.toArray w h)
        (strandAfter src.toArray w (h + 1))).map fun t => (t.1, t.2 ++ w)) := by
  have := gensValue_append_eq_of_rule θ (P := P) (src := src) (w := w) (sub := [.dot p, .cross h])
    (rhs := (1, [.cross h, .dot q]) :: InsertRules.dotTerms c (strandAfter src.toArray w h)
      (strandAfter src.toArray w (h + 1)))
    (fun N hN => by simpa only [hN.strandAfter_eq] using hr N.toList) fun N hN hs t ht => ?_
  · simpa using this
  have hh := toOp?_cross_eq_none_of_dot hp hs
  rw [hN.strandAfter_eq, hN.strandAfter_eq, getElem?_toList_of_le N (toOp?_cross_eq_none_iff.1 hh),
    InsertRules.dotTerms_none, List.mem_singleton] at ht
  exact ht ▸ toOps?_pair_eq_none_iff.2 (.inl hh)

/-- The bigon relation, as `InsertRules.bigonTerms` states it. -/
lemma gensValue_bigon {h : ℕ} {w : List RawGen} {ts : GenComb S}
    (hts : (InsertRules.ofParams θ P).bigonTerms h (strandAfter src.toArray w h)
      (strandAfter src.toArray w (h + 1)) = some ts) :
    gensValue θ P src (.cross h :: .cross h :: w) =
      GenComb.value θ P src (ts.map fun t => (t.1, t.2 ++ w)) := by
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
          (strandAfter src.toArray w (h + 2))).map fun t => (t.1, t.2 ++ w)) := by
  have := gensValue_append_eq_of_rule θ (P := P) (src := src) (w := w)
    (sub := [.cross (h + 1), .cross h, .cross (h + 1)])
    (rhs := (1, [.cross h, .cross (h + 1), .cross h]) ::
      (InsertRules.ofParams θ P).braidTerms h (strandAfter src.toArray w h)
        (strandAfter src.toArray w (h + 1)) (strandAfter src.toArray w (h + 2)))
    (fun N hN => by simpa only [hN.strandAfter_eq] using exists_rule_braid θ P N.toList h)
    fun N hN hs t ht => ?_
  · simpa using this
  have hh := toOp?_cross_eq_none_of_braid hs
  rw [hN.strandAfter_eq, hN.strandAfter_eq, hN.strandAfter_eq,
    getElem?_toList_of_le N (toOp?_cross_eq_none_iff.1 hh), InsertRules.braidTerms_none,
    List.mem_singleton] at ht
  subst ht
  cases h' : (RawGen.cross h).toOp? P <;> simp [hh, h']

end Relations

/-! ## Soundness -/

/-- If the crossing `k` lies in the run of `h`, it is above `h`. -/
lemma lt_of_runReaches {k : ℕ} : ∀ {h : ℕ} {w : List RawGen}, runReaches k h w = true → h < k
  | h, .cross j :: w, hr => by
    simp only [runReaches, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨rfl, rfl | hr⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_of_succ_lt (lt_of_runReaches hr)
  | _, [], hr => by simp [runReaches] at hr
  | _, .dot _ :: _, hr => by simp [runReaches] at hr

/-- A word whose run reaches the next crossing starts with it. -/
lemma eq_cons_of_runReaches {h : ℕ} {w : List RawGen} (hr : runReaches (h + 1) h w = true) :
    w = .cross (h + 1) :: w.tail := by
  rcases w with _ | ⟨_ | j, w⟩ <;> simp_all [runReaches]

section Soundness

variable [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] (θ : KLRWParams S Γ)
variable (P : KLRWStructure Γ numRed) (src : List (StrandData V numRed))

variable {θ P src} in
/-- The step of `insertGen` for a dot after a crossing. -/
lemma value_insertGen_dot_cross {n : ℕ}
    (ih : InsertsGen θ P src (insertGen (.ofParams θ P) src.toArray n)) (p h : ℕ)
    (w : List RawGen) : (insertGen (.ofParams θ P) src.toArray (n + 1) (.dot p)
      (.cross h :: w)).value θ P src = gensValue θ P src (.dot p :: .cross h :: w) := by
  simp only [insertGen]
  split_ifs with h₁ h₂
  · subst h₁
    rw [ih.value_addCorrections, ih.value_bind, ih, ← gensValue_cons,
      gensValue_dot_cross θ p.le_succ fun st => exists_rule_dot_left θ P st p]
  · subst h₂
    rw [ih.value_addCorrections, ih.value_bind, ih, ← gensValue_cons,
      gensValue_dot_cross θ le_rfl fun st => exists_rule_dot_right θ P st h]
  · rw [ih.value_bind, ih, ← gensValue_cons, gensValue_dot_cross_of_ne θ h₁ h₂]

variable {θ P src} in
/-- The step of `insertGen` for a crossing after a crossing. -/
lemma value_insertGen_cross_cross {n : ℕ}
    (ih : InsertsGen θ P src (insertGen (.ofParams θ P) src.toArray n)) (k h : ℕ)
    (w : List RawGen) : (insertGen (.ofParams θ P) src.toArray (n + 1) (.cross k)
      (.cross h :: w)).value θ P src = gensValue θ P src (.cross k :: .cross h :: w) := by
  simp only [insertGen]
  split_ifs with h₁ h₂ h₃ h₄
  · subst h₁
    split
    · next ts hts =>
      rw [InsertResult.value_comb, ih.value_addProducts, GenComb.value_nil, add_zero,
        gensValue_bigon θ hts]
    · exact InsertResult.value_word θ P src _
  · rw [InsertResult.value_cons, ih, ← gensValue_cons, gensValue_cross_cross θ (.inl h₂)]
  · subst h₄
    obtain ⟨v, rfl⟩ : ∃ v, w = .cross (h + 1) :: v := ⟨_, eq_cons_of_runReaches h₃⟩
    rw [ih.value_addCorrections, InsertResult.value_cons, InsertResult.value_cons, ih,
      ← gensValue_cons, ← gensValue_cons, gensValue_braid, List.tail_cons]
  · have hk : h + 1 < k := Nat.lt_of_le_of_ne (lt_of_runReaches h₃) h₄
    rw [ih.value_bind, ih, ← gensValue_cons, gensValue_cross_cross θ (.inr hk)]
  · exact InsertResult.value_word θ P src _

/-- **Soundness of `insertGen`.** Inserting a generator does not change the value of a word. -/
theorem value_insertGen (n : ℕ) (g : RawGen) (w : List RawGen) :
    (insertGen (.ofParams θ P) src.toArray n g w).value θ P src =
      gensValue θ P src (g :: w) := by
  induction n generalizing g w with
  | zero => exact InsertResult.value_word θ P src _
  | succ n ih =>
    rcases w with _ | ⟨q | h, w⟩ <;> rcases g with p | k
    · exact InsertResult.value_word θ P src _
    · exact InsertResult.value_word θ P src _
    · simp only [insertGen]
      split_ifs
      · exact InsertResult.value_word θ P src _
      · rw [InsertResult.value_cons, ih, ← gensValue_cons, gensValue_dot_dot]
    · exact InsertResult.value_word θ P src _
    · exact value_insertGen_dot_cross ih p h w
    · exact value_insertGen_cross_cross ih k h w

/-- **Soundness of `insertWord`.** Inserting a word multiplies the value by the elements of its
generators. -/
theorem value_insertWord (gens : List RawGen) (r : InsertResult S) :
    (insertWord (.ofParams θ P) src.toArray gens r).value θ P src =
      gensProd θ P gens * r.value θ P src :=
  InsertsGen.value_foldr (fun g w => value_insertGen θ P src insertDepth g w) gens r

end Soundness

end KLRW.Straightening
