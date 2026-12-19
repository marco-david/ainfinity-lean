/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Degree

/-! # Raw words in the KLRW algebra

A computable, kernel-evaluable model of words in the generators of the KLRW algebra
(`KLRW.KLRWAlg`), used to check certificates (computed complexes) by straightening.

* A *raw state* is a `List (StrandData V numRed)`: the strands from left to right. Nothing here
  requires it to be a valid `KLRWObject`; `RawState.isValid` checks that.
* A *raw generator* (`RawGen`) is a dot on, or a crossing at, a position given as a natural
  number (`0`-based), relative to the state at which the generator is applied.
* A *raw word* (`RawWord`) is a source state and a list of raw generators.
* A *raw element* (`RawElt`) is a formal linear combination of raw words.

## Order convention

The generators of a raw word are listed **in the same order as in `KLRW.strandGenSeq`**: the list
is applied right to left, so the **last** entry is applied **first** and the **head** is applied
**last**. For instance `⟨M, [.cross 0, .dot 1]⟩` first puts a dot on strand `1` of `M`, then
crosses strands `0` and `1`. Its intended interpretation is `strandGenSeq S M [.cross 0, .dot 1]`.
(This is the opposite of *time order*, used by the Python reference checker and by the data
files, in which the first generator is applied first.)

Composition is written in diagrammatic order: `RawElt.comp x y` is "first `x`, then `y`", i.e.
`x ≫ y` in `KLRWCat`, i.e. the product `y * x` in the algebra. Its words are `y.gens ++ x.gens`.

## Grading

`RawWord.degree` is the syntactic `q`-degree of a word: a dot has degree `2` and a crossing of
the strands `a` and `b` has degree `KLRW.crossDegree P a b` (see `KLRW.Grading.Degree`), the
degrees of a simply laced Dynkin diagram. `KLRW.Straightening.RawWord.interp_mem_grading` (in
`KLRW.Straightening.Grading`) shows that the interpretation of a raw word in `KLRW.KLRWAlg` lies in
the graded piece of its degree.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## Raw generators and states -/

/-- A raw generator of the KLRW algebra: a dot on the strand at position `p`, or the crossing of
the strands at positions `k` and `k + 1`. Positions are `0`-based and relative to the state at
which the generator is applied. -/
inductive RawGen where
  /-- A dot on the strand at position `p`. -/
  | dot (p : ℕ)
  /-- The crossing of the strands at positions `k` and `k + 1`. -/
  | cross (k : ℕ)
  deriving DecidableEq, Repr

/-- Swap the entries at positions `k` and `k + 1` of a list (the identity if `k + 1` is out of
range). This is the effect of a crossing on a state. -/
def swapAdj {α : Type*} : ℕ → List α → List α
  | 0, a :: b :: l => b :: a :: l
  | k + 1, a :: l => a :: swapAdj k l
  | _, l => l

/-- Entries of `swapAdj k l`, when the positions `k` and `k + 1` exist. -/
lemma getElem?_swapAdj {α : Type*} (k : ℕ) (l : List α) (i : ℕ) (h : k + 1 < l.length) :
    (swapAdj k l)[i]? = if i = k then l[k + 1]? else if i = k + 1 then l[k]? else l[i]? := by
  induction k generalizing l i with
  | zero =>
    match l, h with
    | a :: b :: t, _ => rcases i with _ | _ | i <;> simp [swapAdj]
  | succ k ih =>
    match l, h with
    | a :: t, h =>
      rcases i with _ | i
      · simp [swapAdj]
      · simp only [swapAdj, List.getElem?_cons_succ, ih t i (Nat.lt_of_succ_lt_succ h)]
        simp

/-- `swapAdj k` is the identity on a list without the position `k + 1`. -/
lemma swapAdj_of_length_le {α : Type*} :
    ∀ {k : ℕ} {l : List α}, l.length ≤ k + 1 → swapAdj k l = l
  | 0, [], _ => rfl
  | 0, [_], _ => rfl
  | 0, _ :: _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | k + 1, a :: l, h => by
    simp only [swapAdj, List.cons.injEq, true_and]
    exact swapAdj_of_length_le (by simpa using h)

lemma swapAdj_nil {α : Type*} (k : ℕ) : swapAdj (α := α) k [] = [] := by
  cases k <;> rfl

lemma swapAdj_perm {α : Type*} : ∀ (k : ℕ) (l : List α), (swapAdj k l).Perm l
  | 0, a :: b :: l => List.Perm.swap a b l
  | k + 1, a :: l => (swapAdj_perm k l).cons a
  | 0, [] => .refl _
  | 0, [_] => .refl _
  | _ + 1, [] => .refl _

lemma length_swapAdj {α : Type*} (k : ℕ) (l : List α) : (swapAdj k l).length = l.length :=
  (swapAdj_perm k l).length_eq

lemma swapAdj_swapAdj {α : Type*} : ∀ (k : ℕ) (l : List α), swapAdj k (swapAdj k l) = l
  | 0, [] => rfl
  | 0, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: l => by simp only [swapAdj, swapAdj_swapAdj k l]

/-- `swapAdj k` does not move the entries after the position `k + 1`. -/
lemma getElem?_swapAdj_of_lt {α : Type*} {k p : ℕ} (l : List α) (h : k + 1 < p) :
    (swapAdj k l)[p]? = l[p]? := by
  by_cases hk : k + 1 < l.length
  · rw [getElem?_swapAdj k l p hk]
    split_ifs <;> first | omega | rfl
  · rw [swapAdj_of_length_le (by omega)]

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

/-- The strands at positions `k`, `k + 1` and `k + 2` of `st`, if they exist: the strands of the
braid at `k`. -/
def atBraid (st : List (StrandData V numRed)) (k : ℕ) :
    Option (StrandData V numRed × StrandData V numRed × StrandData V numRed) :=
  match st[k]?, st[k + 1]?, st[k + 2]? with
  | some a, some b, some c => some (a, b, c)
  | _, _, _ => none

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

/-- Whether the positions used by the generator `g` exist in the state `st`. -/
def RawGen.inRange (st : List (StrandData V numRed)) : RawGen → Bool
  | .dot p => p < st.length
  | .cross k => k + 1 < st.length

/-- The state reached from `src` by applying `gens` right to left (the last generator first), as
in `KLRW.strandGenSeqEnd`. No range check. -/
def endState (src : List (StrandData V numRed)) (gens : List RawGen) :
    List (StrandData V numRed) :=
  gens.foldr RawGen.apply src

lemma endState_nil (st : List (StrandData V numRed)) : endState st [] = st := rfl

lemma endState_cons (st : List (StrandData V numRed)) (g : RawGen) (gens : List RawGen) :
    endState st (g :: gens) = g.apply (endState st gens) := rfl

lemma endState_append (st : List (StrandData V numRed)) (u v : List RawGen) :
    endState st (u ++ v) = endState (endState st v) u := by
  simp [endState, List.foldr_append]

/-- Dots do not change the state. -/
lemma endState_map_dot (st : List (StrandData V numRed)) (ds : List ℕ) :
    endState st (ds.map .dot) = st := by
  induction ds with
  | nil => rfl
  | cons p ds ih => rw [List.map_cons, endState_cons, ih]; rfl

/-- Running a crossing word and then its reverse gives back the state. -/
lemma endState_reverse_endState (st : List (StrandData V numRed)) (u : List ℕ) :
    endState (endState st (u.map .cross)) (u.reverse.map .cross) = st := by
  induction u with
  | nil => rfl
  | cons k u ih =>
    simpa only [List.reverse_cons, List.map_append, endState_append, List.map_cons, List.map_nil,
      endState_cons, endState_nil, RawGen.apply_cross_apply_cross] using ih

/-- A crossing word takes `W` to `Y` exactly when its reverse takes `Y` to `W`. -/
lemma endState_eq_iff_eq_endState_reverse (W Y : List (StrandData V numRed)) (u : List ℕ) :
    endState W (u.map .cross) = Y ↔ W = endState Y (u.reverse.map .cross) := by
  constructor
  · rintro rfl
    exact (endState_reverse_endState W u).symm
  · rintro rfl
    simpa using endState_reverse_endState Y u.reverse

/-- A crossing word on the first `p` strands does not move the strand at the position `p`. -/
lemma getElem?_endState_of_forall_succ_lt (st : List (StrandData V numRed)) {w : List ℕ} {p : ℕ}
    (h : ∀ k ∈ w, k + 1 < p) : (endState st (w.map .cross))[p]? = st[p]? := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [List.map_cons, endState_cons, RawGen.getElem?_apply_cross_of_lt _ (h k (by simp))]
    exact ih fun k hk => h k (by simp [hk])

/-- The state reached from `src` by applying `gens` right to left, or `none` if some generator
uses a position that does not exist in the state at which it is applied. -/
def runGens (src : List (StrandData V numRed)) : List RawGen → Option (List (StrandData V numRed))
  | [] => some src
  | g :: gs =>
    match runGens src gs with
    | some st => if g.inRange st then some (g.apply st) else none
    | none => none

/-! ## Raw words and elements -/

variable (V numRed) in
/-- A raw word: the source state `src` and the generators `gens`, applied right to left (the
**head is applied last**, as in `KLRW.strandGenSeq`). -/
structure RawWord where
  /-- The state the word starts at. -/
  src : List (StrandData V numRed)
  /-- The generators, applied right to left. -/
  gens : List RawGen
  deriving DecidableEq, Repr

/-- The state a raw word ends at, or `none` if it uses an out-of-range position. -/
def RawWord.target? (w : RawWord V numRed) : Option (List (StrandData V numRed)) :=
  runGens w.src w.gens

/-- A raw element: a formal `S`-linear combination of raw words, as a list of terms. Repeated
words are allowed; the element is the sum of all its terms. -/
abbrev RawElt (S : Type*) (V : Type*) (numRed : ℕ) := List (S × RawWord V numRed)

section Elt

variable {S : Type*} [CommRing S]

/-- Composition of raw elements in diagrammatic order: first `x`, then `y`. Only composable
pairs of words (the first ends where the second starts) contribute; the composite of words
`w` and `v` has the generators `v.gens ++ w.gens` (`v` is applied last). In the algebra this is
the product `y * x`. -/
def RawElt.comp [DecidableEq V] (x y : RawElt S V numRed) : RawElt S V numRed :=
  x.flatMap fun t =>
    y.filterMap fun u =>
      if endState t.2.src t.2.gens = u.2.src then some (t.1 * u.1, ⟨t.2.src, u.2.gens ++ t.2.gens⟩)
      else none

/-- The difference `x - y` of raw elements. -/
def RawElt.sub (x y : RawElt S V numRed) : RawElt S V numRed :=
  x ++ y.map fun t => (-t.1, t.2)

/-- The multiple `c • x` of a raw element. -/
def RawElt.smul (c : S) (x : RawElt S V numRed) : RawElt S V numRed :=
  x.map fun t => (c * t.1, t.2)

/-- The image of a raw element under a map of coefficients (for instance `Int.cast`). -/
def RawElt.mapCoeff {R : Type*} (f : R → S) (x : RawElt R V numRed) : RawElt S V numRed :=
  x.map fun t => (f t.1, t.2)

/-- Whether every word of `x` starts at `a`, ends at `b` and uses only positions in range. -/
def RawElt.isFromTo [DecidableEq V] (a b : List (StrandData V numRed)) (x : RawElt S V numRed) :
    Bool :=
  x.all fun t => t.2.src = a && t.2.target? = some b

omit [CommRing S] in
lemma RawElt.isFromTo_singleton [DecidableEq V] {a b : List (StrandData V numRed)} {c : S}
    {w : RawWord V numRed} :
    RawElt.isFromTo a b [(c, w)] = true ↔ w.src = a ∧ w.target? = some b := by
  simp [RawElt.isFromTo]

end Elt

/-! ## Degrees -/

section Degree

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The `q`-degree of the generator `g` applied at the state `st`: `2` for a dot,
`KLRW.crossDegree` of the two strands for a crossing (`0` if they do not exist). -/
def RawGen.degree (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) : RawGen → ℤ
  | .dot _ => 2
  | .cross k =>
    match atCross st k with
    | some (a, b) => crossDegree P a b
    | none => 0

/-- The `q`-degree of the generators `gens` applied right to left from `src`. -/
def gensDegree (P : KLRWStructure Γ numRed) (src : List (StrandData V numRed)) :
    List RawGen → ℤ
  | [] => 0
  | g :: gs => gensDegree P src gs + g.degree P (endState src gs)

/-- The `q`-degree of a raw word. -/
def RawWord.degree (P : KLRWStructure Γ numRed) (w : RawWord V numRed) : ℤ :=
  gensDegree P w.src w.gens

/-- Whether every word of the raw element `x` has `q`-degree `d`. -/
def RawElt.isHomogeneous {S : Type*} (P : KLRWStructure Γ numRed) (d : ℤ)
    (x : RawElt S V numRed) : Bool :=
  x.all fun t => t.2.degree P = d

end Degree

/-! ## Valid states -/

/-- The index of the red strand `d`, if it is red. -/
def redIndex? : StrandData V numRed → Option ℕ
  | .red m => some m.val
  | .black _ => none

/-- Whether the raw state `st` describes a `KLRWObject P`: for every label `i` it has exactly
`P.blackStrands i` black strands labeled `i`, and its red strands are, from left to right, the red
strands `0, 1, …, numRed - 1`. (Its length is then `P.numStrands`.) -/
def RawState.isValid [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) : Bool :=
  decide (∀ i : V, st.count (.black i) = P.blackStrands i) &&
    st.filterMap redIndex? = List.range numRed

end KLRW.Straightening
