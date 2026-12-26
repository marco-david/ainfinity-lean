/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.RawWord

/-! # Raw states and objects

This file links the computable raw model of `KLRW/Straightening/RawWord.lean` to the objects of a
KLRW structure and their moves (`StrandGenOp`). It does not mention the KLRW algebra; the
interpretation of raw words in the algebra is `KLRW/Straightening/Interpretation.lean`.

## Main definitions

* `KLRWObject.toList M`: the strands of `M`, from left to right, as a raw state.
* `KLRWObject.ofList st h`: the object of a valid raw state (`RawState.isValid`).
* `RawGen.toOp? P g`, `toOps? P gens`: the move (moves) of `P` named by a raw generator (a list of
  raw generators), if every position used exists in an object of `P`.

## Main statements

* `KLRWObject.isValid_iff_exists_toList_eq`: the valid raw states are the strands of objects.
* `isRedAt_toList`, `atCross_toList`, `sameBlackAt_toList_eq_some_iff`, `atBraid_toList`, ...:
  the local tests of raw states, at the strands of an object.
* `apply_toList`, `runGens_toList`, `endState_toList`: running raw generators from an object
  follows the moves they name.

## Implementation notes

Every object of `P` has `P.numStrands` strands, so whether a raw generator is in range does not
depend on the object it is applied at: `toOps?` only looks at `P`.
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

end Straightening

end KLRW
