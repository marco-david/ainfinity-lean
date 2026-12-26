/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations
public import KLRW.Straightening.RawWord

/-! # Interpreting raw words in the KLRW algebra

This file links the computable raw model of `KLRW.Straightening.RawWord` (raw states, raw
generators, raw words and raw elements) to objects, moves (`StrandGenOp`) and elements of the
KLRW algebra `KLRWAlg θ P`. It is the bridge used to prove the rewriting engine sound.

## Main definitions

* `KLRWObject.toList M`: the strands of `M`, from left to right, as a raw state.
* `KLRWObject.ofList st h`: the object of a valid raw state (`RawState.isValid`).
* `RawGen.toOp? P g`, `toOps? P gens`: the move (moves) of `P` named by a raw generator (a list of
  raw generators), if every position used exists in an object of `P`.
* `interpGens θ M gens`: the word `gens` started at `M`, as an element of the algebra
  (`wordMorph θ M ops`, or `0` if a position does not exist).
* `RawWord.interp θ P w`, `RawElt.interp θ P x`: the element of the algebra of a raw word (`0` if
  its source is not an object of `P` or a generator is out of range) and of a raw element.

## Main statements

* `KLRWObject.isValid_iff_exists_toList_eq`: the valid raw states are the strands of objects.
* `isRedAt_toList`, `atCross_toList`, `sameBlackAt_toList_eq_some_iff`, `atBraid_toList`, ...:
  the local tests of raw states, at the strands of an object.
* `apply_toList`, `runGens_toList`, `endState_toList`: running raw generators from an object
  follows the moves they name.
* `RawElt.interp_comp`: composition of raw elements is multiplication in the algebra, with no side
  condition.
* `RawElt.interp_mem_klrwHom`: a raw element from `M.toList` to `N.toList` is a morphism.
* `RawElt.interp_eq_wordSum`, `RawElt.interp_map_append_append`, `WordRule.interp_context`: raw
  elements whose words start at an object and are in range are `wordSum`s, and a `WordRule`
  rewrites raw words in context.

## Implementation notes

Every object of `P` has `P.numStrands` strands, so whether a raw generator is in range does not
depend on the object it is applied at: `toOps?` only looks at `P`. Raw words with an invalid
source, or with out-of-range generators, are interpreted as `0`; with this convention composition
needs no side condition.
-/

@[expose] public section

namespace KLRW

open Straightening

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ}

namespace Straightening

/-! ## Lemmas on raw states -/

/-- The index of a strand is `b` exactly when it is the red strand with index `b`. -/
lemma redIndex?_eq_some_iff {d : StrandData V numRed} {b : ℕ} :
    redIndex? d = some b ↔ ∃ m : Fin numRed, d = .red m ∧ m.val = b := by
  cases d <;> simp [redIndex?]

/-- Swapping the entries `k` and `k + 1` of `List.ofFn f` is precomposing `f` with `adjSwap k`. -/
lemma swapAdj_ofFn {α : Type*} {n : ℕ} (k : Fin (n - 1)) (f : Fin n → α) :
    swapAdj k (List.ofFn f) = List.ofFn (f ∘ adjSwap k) := by
  refine List.ext_getElem? fun i => ?_
  rw [getElem?_swapAdj _ _ _ (by simp only [List.length_ofFn]; omega)]
  simp only [List.getElem?_ofFn, Function.comp_apply]
  by_cases hi : i < n
  · have hv : (adjSwap k ⟨i, hi⟩).val =
        if i = k.val then k.val + 1 else if i = k.val + 1 then k.val else i :=
      adjSwap_val k ⟨i, hi⟩
    rw [dite_eq_left hi]
    split_ifs at hv ⊢ <;> first | omega | exact congrArg (some ∘ f) (Fin.ext hv.symm)
  · rw [dite_eq_right hi]
    split_ifs <;> first | omega | rfl

section Content

variable [DecidableEq V]

/-- The `i`-th coefficient of the total content of a list of strands is the number of black
strands labeled `i`. -/
lemma sum_map_content_apply (l : List (StrandData V numRed)) (i : V) :
    (l.map (StrandData.content Γ)).sum i = l.count (.black i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, BasisSpan.add_apply, ih, List.count_cons, add_comm]
    cases a with
    | black j => by_cases h : j = i <;> simp [BasisSpan.single_apply, h, Ne.symm]
    | red m => simp

/-- The `i`-th coefficient of the content of a sequence of strands is its number of black strands
labeled `i`. -/
lemma content_apply_eq_count {n : ℕ} (f : Fin n → StrandData V numRed) (i : V) :
    content Γ f i = (List.ofFn f).count (.black i) := by
  rw [← sum_map_content_apply, List.map_ofFn, List.sum_ofFn]
  rfl

variable [Fintype V] {P : KLRWStructure Γ numRed}

/-- The length of a raw state: its black strands, counted label by label, and its red strands. -/
lemma length_eq_sum_count_add (st : List (StrandData V numRed)) :
    st.length = ∑ i, st.count (.black i) + (st.filterMap redIndex?).length := by
  induction st with
  | nil => simp
  | cons a st ih =>
    cases a <;> simp [List.count_cons, List.filterMap_cons, Finset.sum_add_distrib, redIndex?, ih]
      <;> omega

/-- The two conditions of `RawState.isValid`, as propositions. -/
lemma RawState.isValid_iff (st : List (StrandData V numRed)) :
    RawState.isValid P st = true ↔
      (∀ i, st.count (.black i) = P.blackStrands i) ∧
        st.filterMap redIndex? = List.range numRed := by
  simp [RawState.isValid]

/-- A valid raw state has `P.numStrands` strands. -/
lemma RawState.length_eq_of_isValid {st : List (StrandData V numRed)}
    (h : RawState.isValid P st = true) : st.length = P.numStrands := by
  obtain ⟨hc, hr⟩ := (RawState.isValid_iff st).1 h
  rw [length_eq_sum_count_add, hr, List.length_range]
  simp only [hc]
  rfl

end Content

/-! ## Raw generators as moves -/

section Ops

variable [Fintype V] {P : KLRWStructure Γ numRed}

/-- The move of `P` named by a raw generator, if the positions it uses exist in the objects of
`P`. -/
def RawGen.toOp? (P : KLRWStructure Γ numRed) : RawGen → Option (StrandGenOp P)
  | .dot p => if h : p < P.numStrands then some (.dot ⟨p, h⟩) else none
  | .cross k => if h : k + 1 < P.numStrands then some (.cross ⟨k, by omega⟩) else none

@[simp] lemma RawGen.toOp?_dot_val (p : Fin P.numStrands) :
    (RawGen.dot p.val).toOp? P = some (.dot p) := by
  simp [RawGen.toOp?]

@[simp] lemma RawGen.toOp?_cross_val (k : Fin (P.numStrands - 1)) :
    (RawGen.cross k.val).toOp? P = some (.cross k) := by
  simp [RawGen.toOp?, show k.val + 1 < P.numStrands by omega]

lemma RawGen.toOp?_dot_eq_some_iff {p : ℕ} {op : StrandGenOp P} :
    (RawGen.dot p).toOp? P = some op ↔ ∃ q : Fin P.numStrands, q.val = p ∧ op = .dot q := by
  simp only [RawGen.toOp?]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun e => ⟨_, rfl, e.symm⟩, fun ⟨q, hq, e⟩ => by subst hq; exact e.symm⟩
  · simp only [false_iff, not_exists, not_and]
    omega

lemma RawGen.toOp?_cross_eq_some_iff {k : ℕ} {op : StrandGenOp P} :
    (RawGen.cross k).toOp? P = some op ↔
      ∃ l : Fin (P.numStrands - 1), l.val = k ∧ op = .cross l := by
  simp only [RawGen.toOp?]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun e => ⟨_, rfl, e.symm⟩, fun ⟨l, hl, e⟩ => by subst hl; exact e.symm⟩
  · simp only [false_iff, not_exists, not_and]
    omega

/-- The moves of `P` named by a list of raw generators, if every position used exists in the
objects of `P`. -/
def toOps? (P : KLRWStructure Γ numRed) : List RawGen → Option (List (StrandGenOp P))
  | [] => some []
  | g :: gs => (g.toOp? P).bind fun op => (toOps? P gs).map (op :: ·)

@[simp] lemma toOps?_nil : toOps? P [] = some [] :=
  rfl

@[simp] lemma toOps?_cons (g : RawGen) (gs : List RawGen) :
    toOps? P (g :: gs) = (g.toOp? P).bind fun op => (toOps? P gs).map (op :: ·) :=
  rfl

lemma toOps?_cons_eq_some_iff {g : RawGen} {gs : List RawGen} {ops : List (StrandGenOp P)} :
    toOps? P (g :: gs) = some ops ↔
      ∃ op os, g.toOp? P = some op ∧ toOps? P gs = some os ∧ ops = op :: os := by
  simp only [toOps?_cons, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨op, h₁, os, h₂, e⟩ => ⟨op, os, h₁, h₂, e.symm⟩,
    fun ⟨op, os, h₁, h₂, e⟩ => ⟨op, h₁, os, h₂, e.symm⟩⟩

lemma toOps?_append (l₁ l₂ : List RawGen) :
    toOps? P (l₁ ++ l₂) = (toOps? P l₁).bind fun o₁ => (toOps? P l₂).map (o₁ ++ ·) := by
  induction l₁ with
  | nil => simp
  | cons g l₁ ih =>
    rw [List.cons_append, toOps?_cons, ih, toOps?_cons]
    cases g.toOp? P <;> cases toOps? P l₁ <;> cases toOps? P l₂ <;> simp

lemma toOps?_append_of_eq {l₁ l₂ : List RawGen} {o₁ o₂ : List (StrandGenOp P)}
    (h₁ : toOps? P l₁ = some o₁) (h₂ : toOps? P l₂ = some o₂) :
    toOps? P (l₁ ++ l₂) = some (o₁ ++ o₂) := by
  simp [toOps?_append, h₁, h₂]

/-- A word of crossings, written with raw generators, is read back by `toOps?`. -/
lemma _root_.KLRW.toOps?_map_cross {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
    {P : KLRWStructure Γ numRed} (v : List (Fin (P.numStrands - 1))) :
    toOps? P ((v.map (·.val)).map RawGen.cross) = some (v.map .cross) := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    simp only [List.map_cons, toOps?_cons, RawGen.toOp?_cross_val, ih]
    rfl

/-- A word of dots, written with raw generators, is read back by `toOps?`. -/
lemma _root_.KLRW.toOps?_map_dot {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
    {P : KLRWStructure Γ numRed} (ds : List (Fin P.numStrands)) :
    toOps? P ((ds.map (·.val)).map RawGen.dot) = some (ds.map .dot) := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    simp only [List.map_cons, toOps?_cons, RawGen.toOp?_dot_val, ih]
    rfl

lemma toOps?_append_eq_some_iff {l₁ l₂ : List RawGen} {ops : List (StrandGenOp P)} :
    toOps? P (l₁ ++ l₂) = some ops ↔
      ∃ o₁ o₂, toOps? P l₁ = some o₁ ∧ toOps? P l₂ = some o₂ ∧ ops = o₁ ++ o₂ := by
  simp only [toOps?_append, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨o₁, h₁, o₂, h₂, e⟩ => ⟨o₁, o₂, h₁, h₂, e.symm⟩,
    fun ⟨o₁, o₂, h₁, h₂, e⟩ => ⟨o₁, h₁, o₂, h₂, e.symm⟩⟩

lemma toOps?_append_eq_none_iff {l₁ l₂ : List RawGen} :
    toOps? P (l₁ ++ l₂) = none ↔ toOps? P l₁ = none ∨ toOps? P l₂ = none := by
  rw [toOps?_append]
  cases toOps? P l₁ <;> cases toOps? P l₂ <;> simp

lemma toOps?_replicate {g : RawGen} {op : StrandGenOp P} (h : g.toOp? P = some op) (n : ℕ) :
    toOps? P (List.replicate n g) = some (List.replicate n op) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, h, ih]

/-- The raw combination `x` names the combination of words of moves `y`: term by term, the two
have the same coefficient, and the raw word of `x` names (through `toOps?`) the word of `y`. -/
def RawNames {S : Type*} (P : KLRWStructure Γ numRed) (x : List (S × List RawGen))
    (y : List (S × List (StrandGenOp P))) : Prop :=
  List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2) x y

lemma RawNames.nil {S : Type*} : RawNames P ([] : List (S × List RawGen)) [] :=
  List.Forall₂.nil

lemma RawNames.cons {S : Type*} {t : S × List RawGen} {u : S × List (StrandGenOp P)}
    {x : List (S × List RawGen)} {y : List (S × List (StrandGenOp P))}
    (h : t.1 = u.1 ∧ toOps? P t.2 = some u.2) (hxy : RawNames P x y) :
    RawNames P (t :: x) (u :: y) :=
  List.Forall₂.cons h hxy

end Ops

end Straightening

variable [DecidableEq V] [Fintype V] {P : KLRWStructure Γ numRed}

/-! ## Objects as raw states -/

namespace KLRWObject

/-- The strands of `M`, from left to right, as a raw state. -/
def toList (M : KLRWObject P) : List (StrandData V numRed) :=
  List.ofFn M.strandSeq

variable (M : KLRWObject P)

@[simp] lemma length_toList : M.toList.length = P.numStrands :=
  List.length_ofFn

lemma getElem?_toList (p : ℕ) :
    M.toList[p]? = if h : p < P.numStrands then some (M.strandSeq ⟨p, h⟩) else none :=
  List.getElem?_ofFn

@[simp] lemma getElem?_toList_fin (p : Fin P.numStrands) :
    M.toList[p.val]? = some (M.strandSeq p) := by
  rw [getElem?_toList, dite_eq_left p.2]

lemma getElem?_toList_of_le {p : ℕ} (h : P.numStrands ≤ p) : M.toList[p]? = none := by
  simp [Nat.not_lt.2 h]

@[simp] lemma getElem_toList (p : ℕ) (h : p < M.toList.length) :
    M.toList[p] = M.strandSeq ⟨p, by simpa using h⟩ :=
  List.getElem_ofFn h

lemma strandSeq_mem_toList (p : Fin P.numStrands) : M.strandSeq p ∈ M.toList :=
  List.mem_ofFn.2 ⟨p, rfl⟩

lemma toList_injective : Function.Injective (toList : KLRWObject P → List (StrandData V numRed)) :=
  fun _ _ h => KLRWObject.ext (List.ofFn_injective h)

@[simp] lemma toList_inj {M N : KLRWObject P} : M.toList = N.toList ↔ M = N :=
  toList_injective.eq_iff

/-- A crossing that is not of two red strands exchanges two entries of the list of strands. -/
lemma toList_afterCross {k : Fin (P.numStrands - 1)} (h : ¬ M.BothRed k) :
    (M.afterCross k).toList = swapAdj k M.toList := by
  rw [toList, toList, M.afterCross_strandSeq h, swapAdj_ofFn]

/-- The object of a valid raw state: its strand at position `p` is the `p`-th entry of the
state. -/
def ofList (st : List (StrandData V numRed)) (h : RawState.isValid P st = true) :
    KLRWObject P where
  strandSeq p := st[p.val]'(by have := RawState.length_eq_of_isValid h; omega)
  content_eq := by
    ext i
    rw [content_apply_eq_count]
    convert ((RawState.isValid_iff st).1 h).1 i using 2
    exact List.ext_getElem (by simp [RawState.length_eq_of_isValid h]) fun _ _ _ => by simp
  red_ordered p q m m' hp hq hpq := by
    have hl := RawState.length_eq_of_isValid h
    have hpw := List.pairwise_iff_getElem.1 (List.pairwise_filterMap.1
      (((RawState.isValid_iff st).1 h).2 ▸ List.pairwise_lt_range)) p q (by omega) (by omega) hpq
    exact hpw m (by simp [hp, redIndex?]) m' (by simp [hq, redIndex?])

@[simp] lemma toList_ofList (st : List (StrandData V numRed)) (h : RawState.isValid P st = true) :
    (ofList st h).toList = st :=
  List.ext_getElem (by simp [RawState.length_eq_of_isValid h]) fun _ _ _ => by simp [toList, ofList]

@[simp] lemma ofList_toList (h : RawState.isValid P M.toList = true) : ofList M.toList h = M :=
  toList_injective (toList_ofList _ h)

/-- The red strands of an object, read from left to right, have increasing indices. -/
lemma pairwise_filterMap_redIndex?_toList :
    (M.toList.filterMap redIndex?).Pairwise (· < ·) := by
  refine List.pairwise_filterMap.2 (List.pairwise_iff_getElem.2 fun i j hi hj hij b hb b' hb' => ?_)
  simp only [getElem_toList, redIndex?_eq_some_iff] at hb hb'
  obtain ⟨m, hm, rfl⟩ := hb
  obtain ⟨m', hm', rfl⟩ := hb'
  exact M.red_ordered hm hm' (Fin.mk_lt_mk.2 hij)

/-- The indices of the red strands of an object are `0, …, numRed - 1`. -/
lemma mem_filterMap_redIndex?_toList (a : ℕ) :
    a ∈ M.toList.filterMap redIndex? ↔ a ∈ List.range numRed := by
  simp only [List.mem_filterMap, List.mem_range, redIndex?_eq_some_iff]
  constructor
  · rintro ⟨_, _, m, rfl, rfl⟩
    exact m.2
  · intro ha
    obtain ⟨p, hp⟩ := M.red_mem ⟨a, ha⟩
    exact ⟨_, M.strandSeq_mem_toList p, ⟨a, ha⟩, hp, rfl⟩

/-- The strands of an object form a valid raw state. -/
lemma isValid_toList : RawState.isValid P M.toList = true := by
  refine (RawState.isValid_iff _).2 ⟨fun i => ?_, ?_⟩
  · rw [toList, ← content_apply_eq_count, M.content_eq]
  · exact List.Pairwise.eq_of_mem_iff M.pairwise_filterMap_redIndex?_toList
      List.pairwise_lt_range M.mem_filterMap_redIndex?_toList

/-- The valid raw states are exactly the strands of the objects. -/
lemma isValid_iff_exists_toList_eq (st : List (StrandData V numRed)) :
    RawState.isValid P st = true ↔ ∃ M : KLRWObject P, M.toList = st :=
  ⟨fun h => ⟨ofList st h, toList_ofList st h⟩, fun ⟨M, hM⟩ => hM ▸ M.isValid_toList⟩

/-- A raw state is the list of strands of an object, or it is not valid. -/
lemma exists_toList_eq_or_isValid_eq_false (st : List (StrandData V numRed)) :
    (∃ M : KLRWObject P, M.toList = st) ∨ RawState.isValid P st = false := by
  rw [← isValid_iff_exists_toList_eq]
  cases RawState.isValid P st <;> simp

end KLRWObject

/-! ## The local tests at an object -/

namespace Straightening

open KLRWObject

section Local

variable (M : KLRWObject P)

/-- At an existing position, `isRedAt` tests the color of the strand of the object. -/
lemma isRedAt_toList (p : ℕ) (h : p < P.numStrands) :
    isRedAt M.toList p = decide ((M.strandSeq ⟨p, h⟩).color = .red) := by
  simp only [isRedAt, getElem?_toList, dite_eq_left h]
  cases M.strandSeq ⟨p, h⟩ <;> rfl

lemma isRedAt_toList_of_le {p : ℕ} (h : P.numStrands ≤ p) : isRedAt M.toList p = false := by
  simp only [isRedAt, getElem?_toList_of_le M h]

/-- The strands met by an existing crossing. -/
lemma atCross_toList (k : Fin (P.numStrands - 1)) :
    atCross M.toList k = some (M.strandSeq (adjLeft k), M.strandSeq (adjRight k)) := by
  simp only [atCross, getElem?_toList, dite_eq_left (show k.val < P.numStrands by omega),
    dite_eq_left (show k.val + 1 < P.numStrands by omega)]
  rfl

lemma atCross_toList_eq_some_iff (k : Fin (P.numStrands - 1)) (d d' : StrandData V numRed) :
    atCross M.toList k = some (d, d') ↔ M.AtCross k d d' := by
  simp [atCross_toList, AtCross]

/-- The crossing `k` meets two red strands. -/
lemma _root_.KLRW.KLRWObject.bothRed_iff_isRedAt (k : Fin (P.numStrands - 1)) :
    M.BothRed k ↔ (isRedAt M.toList k && isRedAt M.toList (k + 1)) = true := by
  rw [isRedAt_toList M k (by omega), isRedAt_toList M (k + 1) (by omega)]
  simp [BothRed, adjLeft, adjRight]

lemma sameBlackAt_toList_eq_some_iff (k : Fin (P.numStrands - 1)) (i : V) :
    sameBlackAt M.toList k = some i ↔ M.SameBlack k i := by
  simp only [sameBlackAt, atCross_toList, SameBlack, AtCross]
  cases M.strandSeq (adjLeft k) <;> cases M.strandSeq (adjRight k) <;>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, StrandData.black.injEq,
      reduceCtorEq, and_false, false_and, and_self]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> subst_vars <;> simp

lemma sameBlackAt_toList_eq_none_iff (k : Fin (P.numStrands - 1)) :
    sameBlackAt M.toList k = none ↔ ∀ i, ¬ M.SameBlack k i := by
  simp [Option.eq_none_iff_forall_ne_some, sameBlackAt_toList_eq_some_iff]

lemma isNone_sameBlackAt_toList_iff (k : Fin (P.numStrands - 1)) :
    (sameBlackAt M.toList k).isNone = true ↔ ∀ i, ¬ M.SameBlack k i := by
  rw [Option.isNone_iff_eq_none, sameBlackAt_toList_eq_none_iff]

lemma isSome_sameBlackAt_toList_iff (k : Fin (P.numStrands - 1)) :
    (sameBlackAt M.toList k).isSome = true ↔ ∃ i, M.SameBlack k i := by
  simp [Option.isSome_iff_exists, sameBlackAt_toList_eq_some_iff]

/-- The strands of an existing braid. -/
lemma atBraid_toList (k : Fin (P.numStrands - 2)) :
    atBraid M.toList k = some (M.strandSeq (braidLeft k), M.strandSeq (braidMid k),
      M.strandSeq (braidRight k)) := by
  simp only [atBraid, getElem?_toList, dite_eq_left (show k.val < P.numStrands by omega),
    dite_eq_left (show k.val + 1 < P.numStrands by omega),
    dite_eq_left (show k.val + 2 < P.numStrands by omega)]
  rfl

lemma atBraid_toList_eq_some_iff (k : Fin (P.numStrands - 2)) (d₁ d₂ d₃ : StrandData V numRed) :
    atBraid M.toList k = some (d₁, d₂, d₃) ↔ M.AtBraid k d₁ d₂ d₃ := by
  simp [atBraid_toList, AtBraid]

lemma _root_.KLRW.KLRWObject.braidAdjacent_iff_atBraid (k : Fin (P.numStrands - 2))
    (i j : V) :
    M.BraidAdjacent k i j ↔
      Γ.Adj i j ∧ atBraid M.toList k = some (.black i, .black j, .black i) := by
  rw [atBraid_toList_eq_some_iff, BraidAdjacent]

lemma _root_.KLRW.KLRWObject.braidRed_iff_atBraid (k : Fin (P.numStrands - 2)) (m : Fin numRed)
    (i : V) :
    M.BraidRed k m i ↔ atBraid M.toList k = some (.black i, .red m, .black i) := by
  rw [atBraid_toList_eq_some_iff, BraidRed]

/-- The braid at `k` has a correction term exactly when its outer strands are black with the same
label `i` and its middle strand is black with a label adjacent to `i`, or red. -/
lemma _root_.KLRW.KLRWObject.braidHasCorrection_iff (k : Fin (P.numStrands - 2)) :
    M.BraidHasCorrection k ↔ ∃ i, M.strandSeq (braidLeft k) = .black i ∧
      M.strandSeq (braidRight k) = .black i ∧
      ((∃ j, M.strandSeq (braidMid k) = .black j ∧ Γ.Adj i j) ∨
        ∃ m, M.strandSeq (braidMid k) = .red m) := by
  simp only [BraidHasCorrection, BraidAdjacent, BraidRed, AtBraid]
  constructor
  · rintro (⟨i, j, hij, h₁, h₂, h₃⟩ | ⟨m, i, h₁, h₂, h₃⟩)
    · exact ⟨i, h₁, h₃, .inl ⟨j, h₂, hij⟩⟩
    · exact ⟨i, h₁, h₃, .inr ⟨m, h₂⟩⟩
  · rintro ⟨i, h₁, h₃, ⟨j, h₂, hij⟩ | ⟨m, h₂⟩⟩
    · exact .inl ⟨i, j, hij, h₁, h₂, h₃⟩
    · exact .inr ⟨m, i, h₁, h₂, h₃⟩

/-- In an object, a raw generator is in range exactly when it names a move of `P`. -/
@[simp] lemma inRange_toList (g : RawGen) : g.inRange M.toList = (g.toOp? P).isSome := by
  cases g <;> simp only [RawGen.inRange, RawGen.toOp?, length_toList] <;> split <;> simp_all

/-- Applying a raw generator to an object is applying the move it names. -/
lemma apply_toList {g : RawGen} {op : StrandGenOp P} (h : g.toOp? P = some op) :
    g.apply M.toList = (op.apply M).toList := by
  cases g with
  | dot p =>
    obtain ⟨q, -, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 h
    rfl
  | cross k =>
    obtain ⟨l, rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 h
    simp only [RawGen.apply, StrandGenOp.apply_cross]
    by_cases hb : M.BothRed l
    · rw [ite_eq_left ((bothRed_iff_isRedAt M l).1 hb), M.afterCross_of_bothRed hb]
    · rw [ite_eq_right (mt (bothRed_iff_isRedAt M l).2 hb), M.toList_afterCross hb]

/-- Running raw generators from an object: they run exactly when they name moves of `P`, and then
end at the object reached by these moves. -/
lemma runGens_toList (gens : List RawGen) :
    runGens M.toList gens = (toOps? P gens).map fun ops => (strandGenSeqEnd M ops).toList := by
  induction gens with
  | nil => rfl
  | cons g gs ih =>
    simp only [runGens, ih, toOps?_cons]
    cases hops : toOps? P gs with
    | none => cases g.toOp? P <;> rfl
    | some ops =>
      simp only [Option.map_some, inRange_toList]
      cases hg : g.toOp? P with
      | none => rfl
      | some op => simp [apply_toList _ hg]

lemma runGens_toList_eq_some_iff (gens : List RawGen) (st : List (StrandData V numRed)) :
    runGens M.toList gens = some st ↔
      ∃ ops, toOps? P gens = some ops ∧ (strandGenSeqEnd M ops).toList = st := by
  simp [runGens_toList]

/-- The end state of in-range raw generators, from an object, is the object reached by the moves
they name. -/
lemma endState_toList {gens : List RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P gens = some ops) : endState M.toList gens = (strandGenSeqEnd M ops).toList :=
  (endState_eq_of_runGens_eq_some ((runGens_toList_eq_some_iff M gens _).2 ⟨ops, h, rfl⟩)).1

/-- The end state of a word of crossings, run from an object. -/
lemma _root_.KLRW.endState_map_cross_toList {V : Type*} [DecidableEq V] [Fintype V]
    {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed} (X : KLRWObject P)
    (v : List (Fin (P.numStrands - 1))) :
    endState X.toList ((v.map (·.val)).map RawGen.cross) =
      (strandGenSeqEnd X (v.map .cross)).toList :=
  endState_toList X (toOps?_map_cross v)

end Local

/-! ## Interpretation in the KLRW algebra -/

section Interp

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (M : KLRWObject P)

/-- The element of the KLRW algebra of the raw generators `gens` started at the object `M`: the
word `wordMorph θ M ops` of the moves they name, or `0` if some position does not exist. -/
noncomputable def interpGens (gens : List RawGen) : KLRWAlg θ P :=
  ((toOps? P gens).map (wordMorph θ M)).getD 0

variable {M}

lemma interpGens_of_toOps?_eq_some {gens : List RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P gens = some ops) : interpGens θ M gens = wordMorph θ M ops := by
  simp [interpGens, h]

lemma interpGens_of_toOps?_eq_none {gens : List RawGen} (h : toOps? P gens = none) :
    interpGens θ M gens = 0 := by
  simp [interpGens, h]

/-- Splitting raw generators: `gs₂` runs first, from `M`, then `gs₁`. -/
lemma interpGens_append {gs₁ gs₂ : List RawGen} {ops₂ : List (StrandGenOp P)}
    (h : toOps? P gs₂ = some ops₂) :
    interpGens θ M (gs₁ ++ gs₂) =
      interpGens θ (strandGenSeqEnd M ops₂) gs₁ * interpGens θ M gs₂ := by
  rw [interpGens_of_toOps?_eq_some θ h]
  cases h₁ : toOps? P gs₁ with
  | none =>
    rw [interpGens_of_toOps?_eq_none θ h₁, zero_mul,
      interpGens_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inl h₁))]
  | some ops₁ =>
    rw [interpGens_of_toOps?_eq_some θ h₁,
      interpGens_of_toOps?_eq_some θ (toOps?_append_of_eq h₁ h),
      wordMorph_append]

/-- Raw generators started at `N` after raw generators that do not end at `N` multiply to zero. -/
lemma interpGens_mul_interpGens_of_ne {N : KLRWObject P} {gs₁ gs₂ : List RawGen}
    {ops₂ : List (StrandGenOp P)} (h : toOps? P gs₂ = some ops₂)
    (hne : strandGenSeqEnd M ops₂ ≠ N) :
    interpGens θ N gs₁ * interpGens θ M gs₂ = 0 := by
  rw [interpGens_of_toOps?_eq_some θ h]
  cases h₁ : toOps? P gs₁ with
  | none => rw [interpGens_of_toOps?_eq_none θ h₁, zero_mul]
  | some ops₁ =>
    rw [interpGens_of_toOps?_eq_some θ h₁, wordMorph_mul_wordMorph_of_ne θ M N hne]

lemma interpGens_mem_klrwHom {gens : List RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P gens = some ops) : interpGens θ M gens ∈ klrwHom θ M (strandGenSeqEnd M ops) := by
  rw [interpGens_of_toOps?_eq_some θ h]
  exact wordMorph_mem_klrwHom θ M ops

/-- The element of the KLRW algebra of a raw word: the word of moves it names, started at the
object `w.src`. It is `0` if `w.src` is not an object of `P` or a generator is out of range. -/
noncomputable def RawWord.interp (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (w : RawWord V numRed) : KLRWAlg θ P :=
  if h : RawState.isValid P w.src then interpGens θ (ofList w.src h) w.gens else 0

lemma RawWord.interp_of_src_eq {w : RawWord V numRed} (h : w.src = M.toList) :
    w.interp θ P = interpGens θ M w.gens := by
  rw [RawWord.interp, dite_eq_left (h ▸ M.isValid_toList)]
  exact congrArg (interpGens θ · w.gens) (toList_injective ((toList_ofList _ _).trans h))

@[simp] lemma RawWord.interp_mk_toList (gens : List RawGen) :
    (⟨M.toList, gens⟩ : RawWord V numRed).interp θ P = interpGens θ M gens :=
  RawWord.interp_of_src_eq θ rfl

lemma RawWord.interp_of_forall_ne {w : RawWord V numRed}
    (h : ∀ M : KLRWObject P, M.toList ≠ w.src) : w.interp θ P = 0 :=
  dite_eq_right fun hv => h _ (toList_ofList _ hv)

/-- A raw word whose source is not valid is zero. -/
lemma RawWord.interp_of_isValid_eq_false {w : RawWord V numRed}
    (h : RawState.isValid P w.src = false) : w.interp θ P = 0 :=
  dite_eq_right fun hv => Bool.false_ne_true (h.symm.trans hv)

/-- A raw word with an out-of-range generator is zero. -/
lemma RawWord.interp_of_toOps?_eq_none {w : RawWord V numRed} (h : toOps? P w.gens = none) :
    w.interp θ P = 0 := by
  rcases exists_toList_eq_or_isValid_eq_false (P := P) w.src with ⟨M, hM⟩ | hv
  · rw [RawWord.interp_of_src_eq θ hM.symm, interpGens_of_toOps?_eq_none θ h]
  · exact RawWord.interp_of_isValid_eq_false θ hv

/-- A raw word from `M.toList` to `N.toList` is a morphism from `M` to `N`. -/
lemma RawWord.interp_mem_klrwHom {N : KLRWObject P} {w : RawWord V numRed} (hs : w.src = M.toList)
    (ht : w.target? = some N.toList) : w.interp θ P ∈ klrwHom θ M N := by
  rw [RawWord.target?, hs, runGens_toList_eq_some_iff] at ht
  obtain ⟨ops, hops, hN⟩ := ht
  rw [RawWord.interp_of_src_eq θ hs, ← toList_injective hN]
  exact interpGens_mem_klrwHom θ hops

/-- The product of a raw word `v` and raw generators started at `M`: their concatenation if the
generators end where `v` starts, and `0` otherwise. -/
lemma RawWord.interp_mul_interpGens (v : RawWord V numRed) (gens : List RawGen) :
    v.interp θ P * interpGens θ M gens =
      if endState M.toList gens = v.src then interpGens θ M (v.gens ++ gens) else 0 := by
  cases hops : toOps? P gens with
  | none =>
    rw [interpGens_of_toOps?_eq_none θ hops, mul_zero,
      interpGens_of_toOps?_eq_none θ (toOps?_append_eq_none_iff.2 (.inr hops)), ite_self]
  | some ops =>
    rw [endState_toList M hops]
    by_cases hv : (strandGenSeqEnd M ops).toList = v.src
    · rw [ite_eq_left hv, RawWord.interp_of_src_eq θ hv.symm, interpGens_append θ hops]
    rw [ite_eq_right hv]
    rcases exists_toList_eq_or_isValid_eq_false (P := P) v.src with ⟨N, hN⟩ | hN
    · rw [RawWord.interp_of_src_eq θ hN.symm]
      exact interpGens_mul_interpGens_of_ne θ hops fun e => hv (e ▸ hN)
    · rw [RawWord.interp_of_isValid_eq_false θ hN, zero_mul]

/-- **Products of raw words.** The product of two raw words is the interpretation of their
composite if the first (`w`) ends where the second (`v`) starts, and `0` otherwise. -/
theorem RawWord.interp_mul_interp (v w : RawWord V numRed) :
    v.interp θ P * w.interp θ P =
      if endState w.src w.gens = v.src then
        (⟨w.src, v.gens ++ w.gens⟩ : RawWord V numRed).interp θ P
      else 0 := by
  obtain ⟨src, gens⟩ := w
  rcases exists_toList_eq_or_isValid_eq_false (P := P) src with ⟨M, rfl⟩ | hv
  · rw [RawWord.interp_mk_toList, RawWord.interp_mk_toList, RawWord.interp_mul_interpGens]
  · rw [RawWord.interp_of_isValid_eq_false θ (w := ⟨src, gens⟩) hv, mul_zero,
      RawWord.interp_of_isValid_eq_false θ (w := ⟨src, _⟩) hv, ite_self]

/-- The element of the KLRW algebra of a raw element: the sum of `c • w.interp θ P` over its terms
`(c, w)`. -/
noncomputable def RawElt.interp (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)
    (x : RawElt S V numRed) : KLRWAlg θ P :=
  (x.map fun t => t.1 • t.2.interp θ P).sum

@[simp] lemma RawElt.interp_nil : RawElt.interp θ P ([] : RawElt S V numRed) = 0 :=
  rfl

@[simp] lemma RawElt.interp_cons (t : S × RawWord V numRed) (x : RawElt S V numRed) :
    RawElt.interp θ P (t :: x) = t.1 • t.2.interp θ P + RawElt.interp θ P x := by
  simp [RawElt.interp]

lemma RawElt.interp_singleton (c : S) (w : RawWord V numRed) :
    RawElt.interp θ P [(c, w)] = c • w.interp θ P := by
  simp

variable {θ} in
/-- The raw element of the empty word at the state of `M`, with coefficient `1`, is the
idempotent `e_M`. -/
lemma RawElt.interp_one_nil (M : KLRWObject P) :
    RawElt.interp θ P [(1, ⟨M.toList, []⟩)] = idemMorph θ M := by
  rw [RawElt.interp_singleton, one_smul, RawWord.interp_of_src_eq θ rfl,
    interpGens_of_toOps?_eq_some θ toOps?_nil, wordMorph_nil]

@[simp] lemma RawElt.interp_append (x y : RawElt S V numRed) :
    RawElt.interp θ P (x ++ y) = RawElt.interp θ P x + RawElt.interp θ P y := by
  simp [RawElt.interp]

/-- The interpretation of a concatenation of raw elements is the sum of their
interpretations. -/
lemma RawElt.interp_flatMap {α : Type*} (g : α → RawElt S V numRed) (l : List α) :
    RawElt.interp θ P (l.flatMap g) = (l.map fun a => RawElt.interp θ P (g a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[simp] lemma RawElt.interp_smul (c : S) (x : RawElt S V numRed) :
    RawElt.interp θ P (RawElt.smul c x) = c • RawElt.interp θ P x := by
  induction x with
  | nil => simp [RawElt.smul]
  | cons t x ih => simp_all [RawElt.smul, mul_smul, smul_add]

/-- Negating the coefficients of a raw element negates its interpretation. -/
@[simp] lemma RawElt.interp_map_neg (x : RawElt S V numRed) :
    RawElt.interp θ P (x.map fun t => (-t.1, t.2)) = -RawElt.interp θ P x := by
  simpa [RawElt.smul] using RawElt.interp_smul θ (-1) x

@[simp] lemma RawElt.interp_sub (x y : RawElt S V numRed) :
    RawElt.interp θ P (RawElt.sub x y) = RawElt.interp θ P x - RawElt.interp θ P y := by
  rw [RawElt.sub, RawElt.interp_append, RawElt.interp_map_neg, sub_eq_add_neg]

/-- A raw element all of whose words are zero is zero. -/
lemma RawElt.interp_eq_zero {x : RawElt S V numRed} (h : ∀ t ∈ x, t.2.interp θ P = 0) :
    RawElt.interp θ P x = 0 := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    rw [RawElt.interp_cons, h t List.mem_cons_self, smul_zero, zero_add,
      ih fun s hs => h s (List.mem_cons_of_mem _ hs)]

/-- A raw element from `M.toList` to `N.toList` is a morphism from `M` to `N`. -/
theorem RawElt.interp_mem_klrwHom {N : KLRWObject P} {x : RawElt S V numRed}
    (h : RawElt.isFromTo M.toList N.toList x = true) : RawElt.interp θ P x ∈ klrwHom θ M N := by
  induction x with
  | nil => exact zero_mem _
  | cons t x ih =>
    simp only [RawElt.isFromTo, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [RawElt.interp_cons]
    exact add_mem (Submodule.smul_mem _ _ (RawWord.interp_mem_klrwHom θ h.1.1 h.1.2)) (ih h.2)

/-- The terms of `RawElt.comp` that come from one term `t` of the first element sum to the
product of the second element with `t`. -/
lemma RawElt.interp_filterMap_comp (t : S × RawWord V numRed) (y : RawElt S V numRed) :
    RawElt.interp θ P (y.filterMap fun u => if endState t.2.src t.2.gens = u.2.src then
        some (t.1 * u.1, ⟨t.2.src, u.2.gens ++ t.2.gens⟩) else none) =
      RawElt.interp θ P y * (t.1 • t.2.interp θ P) := by
  induction y with
  | nil => simp
  | cons u y ih =>
    rw [RawElt.interp_cons, add_mul, ← ih, smul_mul_smul_comm, RawWord.interp_mul_interp,
      List.filterMap_cons]
    split_ifs with hc
    · rw [RawElt.interp_cons, mul_comm]
    · rw [smul_zero, zero_add]

/-- **Composition of raw elements is multiplication**: `RawElt.comp x y` (first `x`, then `y`)
is `y * x`. There is no side condition. -/
theorem RawElt.interp_comp (x y : RawElt S V numRed) :
    RawElt.interp θ P (RawElt.comp x y) = RawElt.interp θ P y * RawElt.interp θ P x := by
  rw [RawElt.comp, RawElt.interp_flatMap]
  simp only [RawElt.interp_filterMap_comp, List.sum_map_mul_left]
  rfl

/-! ## Raw elements as sums of words -/

/-- **Raw elements as `wordSum`s.** If the terms of `x` and `y` correspond, with the same
coefficients, and the words of `x` start at `M` and name the moves of the words of `y`, then `x`
is `wordSum θ M y`. -/
theorem RawElt.interp_eq_wordSum (M : KLRWObject P) {x : RawElt S V numRed}
    {y : List (S × List (StrandGenOp P))}
    (h : List.Forall₂ (fun t u => t.1 = u.1 ∧ t.2.src = M.toList ∧ toOps? P t.2.gens = some u.2)
      x y) :
    RawElt.interp θ P x = wordSum θ M y := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    rw [RawElt.interp_cons, wordSum_cons, ih, hr.1, RawWord.interp_of_src_eq θ hr.2.1,
      interpGens_of_toOps?_eq_some θ hr.2.2]

/-- Raw replacement words, put in the context `pre ++ _ ++ post` and started at `M`, form the
`wordSum` of the corresponding words of moves in the same context. This is the form in which
`WordRule.context` applies. -/
theorem RawElt.interp_map_append_append (M : KLRWObject P) {pre post : List RawGen}
    {opre opost : List (StrandGenOp P)} (hpre : toOps? P pre = some opre)
    (hpost : toOps? P post = some opost) {x : List (S × List RawGen)}
    {y : List (S × List (StrandGenOp P))}
    (h : RawNames P x y) :
    RawElt.interp θ P (x.map fun t => (t.1, ⟨M.toList, pre ++ t.2 ++ post⟩)) =
      wordSum θ M (y.map fun u => (u.1, opre ++ u.2 ++ opost)) := by
  refine RawElt.interp_eq_wordSum θ M (List.forall₂_map_left_iff.2
    (List.forall₂_map_right_iff.2 (List.Forall₂.imp (fun t u hu => ⟨hu.1, rfl, ?_⟩) h)))
  exact toOps?_append_of_eq (toOps?_append_of_eq hpre hu.2) hpost

/-- Raw replacement words in the context `pre ++ _ ++ post` are zero if `pre` or `post` is out of
range. -/
lemma RawElt.interp_map_append_append_of_toOps?_eq_none (src : List (StrandData V numRed))
    {pre post : List RawGen} (h : toOps? P pre = none ∨ toOps? P post = none)
    (x : List (S × List RawGen)) :
    RawElt.interp θ P (x.map fun t => (t.1, ⟨src, pre ++ t.2 ++ post⟩)) = 0 := by
  refine RawElt.interp_eq_zero θ fun t ht => RawWord.interp_of_toOps?_eq_none θ ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
  simp only [toOps?_append_eq_none_iff]
  tauto

/-- **Soundness of one rewriting step.** A `WordRule` for the moves `osub` at the object where
`post` ends rewrites the raw word `pre ++ sub ++ post` started at `M` into the raw replacement
words `x` (whose terms correspond to those of the rule) in the same context. -/
theorem WordRule.interp_context {M : KLRWObject P} {pre sub post : List RawGen}
    {opre osub opost : List (StrandGenOp P)} (hpre : toOps? P pre = some opre)
    (hsub : toOps? P sub = some osub) (hpost : toOps? P post = some opost)
    {x : List (S × List RawGen)} {y : List (S × List (StrandGenOp P))}
    (hrule : WordRule θ (strandGenSeqEnd M opost) osub y)
    (h : RawNames P x y) :
    RawElt.interp θ P (x.map fun t => (t.1, ⟨M.toList, pre ++ t.2 ++ post⟩)) =
      (⟨M.toList, pre ++ sub ++ post⟩ : RawWord V numRed).interp θ P := by
  rw [RawElt.interp_map_append_append θ M hpre hpost h, RawWord.interp_mk_toList,
    interpGens_of_toOps?_eq_some θ (toOps?_append_of_eq (toOps?_append_of_eq hpre hsub) hpost),
    hrule.context]

end Interp

end Straightening

end KLRW
