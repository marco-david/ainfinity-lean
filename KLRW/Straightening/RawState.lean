/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWObjects
public import KLRW.Straightening.SwapAdj

/-! # Raw states and raw generators

A *raw state* is a `List (StrandData V numRed)`: the strands from left to right. Nothing here
requires it to be a valid `KLRWObject`; `RawState.isValid` checks that. A *raw generator*
(`RawGen`) is a dot on, or a crossing at, a position given as a natural number (`0`-based),
relative to the state at which it is applied. This file describes the action of one generator on
a state; `KLRW/Straightening/RawWord.lean` treats words of generators.

## Main definitions

* `RawGen`: the raw generators.
* `isRedAt`, `atCross`, `sameBlackAt`, `atBraid`: the strands of a state at a position, at a
  crossing and at a braid.
* `RawGen.apply g st`: the state after the generator `g`. A crossing of two red strands does not
  change the state.
* `RawGen.inRange st g`: whether the positions that `g` uses exist in the state `st`.
* `RawState.isValid P st`: whether `st` is the list of the strands of an object of `P`.
* `KLRW.Certificate.blackPositions`: the positions of the black strands of a state.

## Main statements

* `RawGen.apply_cross_apply_cross`: a crossing, applied twice, gives back the state.
* `RawGen.apply_cross_comm`: crossings at distant positions commute.
* `RawState.isValid_iff`: the two conditions of `RawState.isValid`, as propositions.
* `RawState.length_eq_of_isValid`: a valid raw state has `P.numStrands` strands.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-- A raw generator of the KLRW algebra: a dot on the strand at position `p`, or the crossing of
the strands at positions `k` and `k + 1`. Positions are `0`-based and relative to the state at
which the generator is applied. -/
inductive RawGen where
  /-- A dot on the strand at position `p`. -/
  | dot (p : ℕ)
  /-- The crossing of the strands at positions `k` and `k + 1`. -/
  | cross (k : ℕ)
  deriving DecidableEq, Repr, Hashable

/-- Whether the strand at position `p` of the state `st` exists and is red. -/
def isRedAt (st : List (StrandData V numRed)) (p : ℕ) : Bool :=
  match st[p]? with
  | some (.red _) => true
  | _ => false

lemma isRedAt_swapAdj_left {k : ℕ} {st : List (StrandData V numRed)} (h : k + 1 < st.length) :
    isRedAt (swapAdj k st) k = isRedAt st (k + 1) := by
  simp [isRedAt, getElem?_swapAdj k st _ h]

lemma isRedAt_swapAdj_right {k : ℕ} {st : List (StrandData V numRed)} (h : k + 1 < st.length) :
    isRedAt (swapAdj k st) (k + 1) = isRedAt st k := by
  simp [isRedAt, getElem?_swapAdj k st _ h]

lemma isRedAt_cons_succ (x : StrandData V numRed) (R : List (StrandData V numRed)) (i : ℕ) :
    isRedAt (x :: R) (i + 1) = isRedAt R i :=
  rfl

@[simp] lemma isRedAt_red_cons_zero (m : Fin numRed) (R : List (StrandData V numRed)) :
    isRedAt (.red m :: R) 0 = true :=
  rfl

@[simp] lemma isRedAt_black_cons_zero (i : V) (R : List (StrandData V numRed)) :
    isRedAt (.black i :: R) 0 = false :=
  rfl

lemma isRedAt_append_length_add (L R : List (StrandData V numRed)) (i : ℕ) :
    isRedAt (L ++ R) (L.length + i) = isRedAt R i := by
  simp [isRedAt, List.getElem?_append_right]

lemma isRedAt_append_length (L R : List (StrandData V numRed)) :
    isRedAt (L ++ R) L.length = isRedAt R 0 :=
  isRedAt_append_length_add L R 0

lemma lt_length_of_isRedAt {s : List (StrandData V numRed)} {p : ℕ} (h : isRedAt s p = true) :
    p < s.length := by
  by_contra hp
  simp [isRedAt, List.getElem?_eq_none (Nat.le_of_not_lt hp)] at h

/-- The strands at positions `k` and `k + 1` of `st`, if both exist: the strands met by the
crossing `k`. -/
def atCross (st : List (StrandData V numRed)) (k : ℕ) :
    Option (StrandData V numRed × StrandData V numRed) :=
  match st[k]?, st[k + 1]? with
  | some a, some b => some (a, b)
  | _, _ => none

/-- The label `i`, if the strands at positions `k` and `k + 1` of `st` are both black with the
same label `i` (the condition `KLRWObject.SameBlack`). -/
def sameBlackAt [DecidableEq V] (st : List (StrandData V numRed)) (k : ℕ) : Option V :=
  match atCross st k with
  | some (.black i, .black j) => if i = j then some i else none
  | _ => none

lemma getElem?_of_sameBlackAt [DecidableEq V] {st : List (StrandData V numRed)} {k : ℕ} {i : V}
    (h : sameBlackAt st k = some i) : st[k]? = some (.black i) ∧ st[k + 1]? = some (.black i) := by
  rcases h₁ : st[k]? with _ | ⟨a | m⟩ <;> rcases h₂ : st[k + 1]? with _ | ⟨b | m'⟩ <;>
    simp_all [sameBlackAt, atCross]

/-- The strands at positions `k`, `k + 1` and `k + 2` of `st`, if they exist: the strands of the
braid at `k`. -/
def atBraid (st : List (StrandData V numRed)) (k : ℕ) :
    Option (StrandData V numRed × StrandData V numRed × StrandData V numRed) :=
  match st[k]?, st[k + 1]?, st[k + 2]? with
  | some a, some b, some c => some (a, b, c)
  | _, _, _ => none

/-- If the outer strands of the braid at `k` are equal, then the entries of `st` at `k` and `k + 2`
agree, and these positions exist. -/
lemma getElem?_eq_of_atBraid {st : List (StrandData V numRed)} {k : ℕ}
    {a b c : StrandData V numRed} (h : atBraid st k = some (a, b, c)) (hc : c = a) :
    st[k]? = st[k + 2]? ∧ k + 2 < st.length := by
  subst hc
  unfold atBraid at h
  split at h
  · rename_i a' b' c' h₁ h₂ h₃
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨h₁.trans h₃.symm, (List.getElem?_eq_some_iff.1 h₃).1⟩
  · simp at h

/-- The state reached by applying the generator `g` to the state `st`. A crossing of two red
strands does not change the state (as in `KLRWObject.afterCross`). -/
def RawGen.apply : RawGen → List (StrandData V numRed) → List (StrandData V numRed)
  | .dot _, st => st
  | .cross k, st => if isRedAt st k && isRedAt st (k + 1) then st else swapAdj k st

/-- A crossing, applied twice, gives back the state. -/
lemma RawGen.apply_cross_apply_cross (k : ℕ) (st : List (StrandData V numRed)) :
    (RawGen.cross k).apply ((RawGen.cross k).apply st) = st := by
  by_cases hk : k + 1 < st.length
  · by_cases h : (isRedAt st k && isRedAt st (k + 1)) = true
    · simp only [RawGen.apply, h, ↓reduceIte]
    · have h' : (isRedAt st (k + 1) && isRedAt st k) = false := by
        rw [Bool.and_comm]
        exact Bool.eq_false_iff.2 h
      simp only [RawGen.apply, Bool.eq_false_iff.2 h, Bool.false_eq_true, ↓reduceIte,
        isRedAt_swapAdj_left hk, isRedAt_swapAdj_right hk, h', swapAdj_swapAdj]
  · simp only [RawGen.apply, swapAdj_of_length_le (Nat.le_of_not_lt hk), ite_self]

/-- A crossing `k` does not move the strands after the position `k + 1`. -/
lemma RawGen.getElem?_apply_cross_of_lt {k p : ℕ} (st : List (StrandData V numRed))
    (h : k + 1 < p) : ((RawGen.cross k).apply st)[p]? = st[p]? := by
  simp only [RawGen.apply]
  split_ifs
  · rfl
  · exact getElem?_swapAdj_of_lt st h

@[simp] lemma RawGen.apply_dot (p : ℕ) (st : List (StrandData V numRed)) :
    (RawGen.dot p).apply st = st :=
  rfl

lemma RawGen.apply_cross (k : ℕ) (st : List (StrandData V numRed)) :
    (RawGen.cross k).apply st =
      if isRedAt st k && isRedAt st (k + 1) then st else swapAdj k st :=
  rfl

lemma RawGen.length_apply (g : RawGen) (s : List (StrandData V numRed)) :
    (g.apply s).length = s.length := by
  rcases g with p | k
  · rfl
  · simp only [RawGen.apply]
    split_ifs <;> simp [length_swapAdj]

/-- A crossing out of range does not move the strands. -/
lemma RawGen.apply_cross_of_length_le {s : List (StrandData V numRed)} {k : ℕ}
    (hn : s.length ≤ k + 1) : (RawGen.cross k).apply s = s := by
  simp [RawGen.apply, swapAdj_of_length_le hn]

/-- A crossing of two equal black strands does not change the state. -/
lemma RawGen.apply_cross_of_sameBlackAt [DecidableEq V] {st : List (StrandData V numRed)}
    {k : ℕ} {i : V} (h : sameBlackAt st k = some i) : (RawGen.cross k).apply st = st := by
  obtain ⟨h₁, h₂⟩ := getElem?_of_sameBlackAt h
  have hk : k + 1 < st.length := (List.getElem?_eq_some_iff.1 h₂).1
  simp only [RawGen.apply, isRedAt, h₁, h₂, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine List.ext_getElem? fun p => ?_
  rw [getElem?_swapAdj k st p hk]
  split_ifs with hp hp' <;> simp_all

/-- A crossing at `k` of two strands that are not both red moves the red strands as a swap. -/
lemma isRedAt_apply_cross {s : List (StrandData V numRed)} {k : ℕ}
    (hk : (isRedAt s k && isRedAt s (k + 1)) = false) (hn : k + 1 < s.length) (p : ℕ) :
    isRedAt ((RawGen.cross k).apply s) p =
      isRedAt s (if p = k then k + 1 else if p = k + 1 then k else p) := by
  simp only [RawGen.apply, hk, Bool.false_eq_true, ↓reduceIte]
  simp only [isRedAt, getElem?_swapAdj k s p hn]
  split_ifs <;> rfl

/-- A crossing `k` does not move the strands before the position `k`. -/
lemma RawGen.getElem?_apply_cross_of_lt_left {k p : ℕ} (st : List (StrandData V numRed))
    (h : p < k) : ((RawGen.cross k).apply st)[p]? = st[p]? := by
  simp only [RawGen.apply]
  split_ifs
  · rfl
  · exact getElem?_swapAdj_of_lt_left st h

/-- A crossing `k` does not change the colours after the position `k + 1`. -/
lemma isRedAt_apply_cross_of_lt {k p : ℕ} (st : List (StrandData V numRed)) (h : k + 1 < p) :
    isRedAt ((RawGen.cross k).apply st) p = isRedAt st p := by
  simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt st h]

/-- A crossing `k` does not change the colours before the position `k`. -/
lemma isRedAt_apply_cross_of_lt_left {k p : ℕ} (st : List (StrandData V numRed)) (h : p < k) :
    isRedAt ((RawGen.cross k).apply st) p = isRedAt st p := by
  simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt_left st h]

/-- Crossings at distant positions commute. -/
lemma RawGen.apply_cross_comm {k l : ℕ} (h : k + 1 < l) (st : List (StrandData V numRed)) :
    (RawGen.cross l).apply ((RawGen.cross k).apply st) =
      (RawGen.cross k).apply ((RawGen.cross l).apply st) := by
  rw [RawGen.apply_cross l, RawGen.apply_cross k ((RawGen.cross l).apply st),
    isRedAt_apply_cross_of_lt st h, isRedAt_apply_cross_of_lt st (by omega),
    isRedAt_apply_cross_of_lt_left st (by omega), isRedAt_apply_cross_of_lt_left st h]
  simp only [RawGen.apply]
  split_ifs <;> first | rfl | exact (swapAdj_comm st h).symm

lemma RawGen.apply_cross_comm_of_or {k l : ℕ} (h : k + 1 < l ∨ l + 1 < k)
    (st : List (StrandData V numRed)) :
    (RawGen.cross l).apply ((RawGen.cross k).apply st) =
      (RawGen.cross k).apply ((RawGen.cross l).apply st) :=
  h.elim (fun h => RawGen.apply_cross_comm h st) fun h => (RawGen.apply_cross_comm h st).symm

/-- Whether the positions used by the generator `g` exist in the state `st`. -/
def RawGen.inRange (st : List (StrandData V numRed)) : RawGen → Bool
  | .dot p => p < st.length
  | .cross k => k + 1 < st.length

/-- Applying a generator does not change which positions exist. -/
lemma RawGen.inRange_apply (g g' : RawGen) (st : List (StrandData V numRed)) :
    g.inRange (g'.apply st) = g.inRange st := by
  cases g <;> simp only [RawGen.inRange, RawGen.length_apply]

/-! ## Valid states -/

/-- The index of the red strand `d`, if it is red. -/
def redIndex? : StrandData V numRed → Option ℕ
  | .red m => some m.val
  | .black _ => none

/-- The index of a strand is `b` exactly when it is the red strand with index `b`. -/
lemma redIndex?_eq_some_iff {d : StrandData V numRed} {b : ℕ} :
    redIndex? d = some b ↔ ∃ m : Fin numRed, d = .red m ∧ m.val = b := by
  cases d <;> simp [redIndex?]

/-- Whether the raw state `st` describes a `KLRWObject P`: for every label `i` it has exactly
`P.blackStrands i` black strands labeled `i`, and its red strands are, from left to right, the red
strands `0, 1, …, numRed - 1`. (Its length is then `P.numStrands`.) -/
def RawState.isValid [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) : Bool :=
  decide (∀ i : V, st.count (.black i) = P.blackStrands i) &&
    st.filterMap redIndex? = List.range numRed

end KLRW.Straightening

/-! ### Lemmas on valid states -/

namespace KLRW.Straightening

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ} [DecidableEq V] [Fintype V]
  {P : KLRWStructure Γ numRed}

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

end KLRW.Straightening

/-! ### The black positions of a state -/

namespace KLRW.Certificate

open KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-- The positions of the black strands of a raw state, in increasing order. -/
def blackPositions (st : List (StrandData V numRed)) : List ℕ :=
  (List.range st.length).filter fun p => !isRedAt st p

lemma mem_blackPositions {st : List (StrandData V numRed)} {p : ℕ} :
    p ∈ blackPositions st ↔ p < st.length ∧ isRedAt st p = false := by
  simp [blackPositions]

lemma pairwise_blackPositions (st : List (StrandData V numRed)) :
    (blackPositions st).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

end KLRW.Certificate
