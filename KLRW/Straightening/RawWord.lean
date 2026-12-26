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
  deriving DecidableEq, Repr, Hashable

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

/-- A swap after the first `b` entries does not change them. -/
lemma swapAdj_add {α : Type*} (k : ℕ) : ∀ (b : ℕ) (l : List α),
    swapAdj (b + k) l = l.take b ++ swapAdj k (l.drop b)
  | 0, l => by simp
  | b + 1, [] => by simp [swapAdj_nil]
  | b + 1, a :: l => by
    rw [show b + 1 + k = (b + k) + 1 by omega]
    simp only [swapAdj, swapAdj_add k b l, List.take_succ_cons, List.drop_succ_cons,
      List.cons_append]

/-- A swap among the first `b` entries does not change the entries after them. -/
lemma swapAdj_eq_of_lt {α : Type*} : ∀ (k b : ℕ) (l : List α), k + 1 < b →
    swapAdj k l = swapAdj k (l.take b) ++ l.drop b
  | 0, b + 2, a :: c :: l, _ => by simp [swapAdj]
  | 0, _, [], _ => by simp [swapAdj]
  | 0, b, [a], h => by
    rw [List.take_of_length_le (by rw [List.length_singleton]; omega),
      List.drop_eq_nil_of_le (by rw [List.length_singleton]; omega)]
    rfl
  | k + 1, b + 1, a :: l, h => by
    simp only [swapAdj, swapAdj_eq_of_lt k b l (by omega), List.take_succ_cons,
      List.drop_succ_cons, List.cons_append]
  | _ + 1, _, [], _ => by simp [swapAdj_nil]

lemma swapAdj_comm {α : Type*} : ∀ {k l : ℕ} (st : List α), k + 1 < l →
    swapAdj k (swapAdj l st) = swapAdj l (swapAdj k st)
  | 0, l + 2, a :: b :: st, _ => by simp [swapAdj]
  | 0, _, [], _ => by simp [swapAdj_nil]
  | 0, _ + 2, [_], _ => rfl
  | k + 1, l + 1, a :: st, h => by
    simp only [swapAdj, swapAdj_comm st (by omega : k + 1 < l)]
  | _ + 1, _ + 1, [], _ => rfl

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
  by_cases hk : k + 1 < st.length
  · rw [getElem?_swapAdj k st p hk]
    split_ifs <;> first | omega | rfl
  · rw [swapAdj_of_length_le (by omega)]

/-- Crossings at distant positions commute. -/
lemma RawGen.apply_cross_comm {k l : ℕ} (h : k + 1 < l) (st : List (StrandData V numRed)) :
    (RawGen.cross l).apply ((RawGen.cross k).apply st) =
      (RawGen.cross k).apply ((RawGen.cross l).apply st) := by
  have h₁ : ∀ p, k + 1 < p → isRedAt ((RawGen.cross k).apply st) p = isRedAt st p := fun p hp => by
    simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt st hp]
  have h₂ : ∀ p, p < l → isRedAt ((RawGen.cross l).apply st) p = isRedAt st p := fun p hp => by
    simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt_left st hp]
  rw [RawGen.apply.eq_2 _ l, RawGen.apply.eq_2 ((RawGen.cross l).apply st) k, h₁ l h,
    h₁ (l + 1) (by omega), h₂ k (by omega), h₂ (k + 1) h]
  simp only [RawGen.apply]
  split_ifs <;> first | rfl | exact (swapAdj_comm st h).symm

lemma RawGen.apply_cross_comm_of_or {k l : ℕ} (h : k + 1 < l ∨ l + 1 < k)
    (st : List (StrandData V numRed)) :
    (RawGen.cross l).apply ((RawGen.cross k).apply st) =
      (RawGen.cross k).apply ((RawGen.cross l).apply st) :=
  h.elim (fun h => RawGen.apply_cross_comm h st) fun h => (RawGen.apply_cross_comm h st).symm

/-- Crossings at positions below `p - 1` do not change the colour at `p`. -/
lemma isRedAt_foldl_map_cross {p : ℕ} : ∀ (D : List ℕ) (st : List (StrandData V numRed)),
    (∀ d ∈ D, d + 1 < p) →
    isRedAt ((D.map RawGen.cross).foldl (fun s g => g.apply s) st) p = isRedAt st p
  | [], _, _ => rfl
  | d :: D, st, h => by
    rw [List.map_cons, List.foldl_cons,
      isRedAt_foldl_map_cross D _ fun d' hd' => h d' (List.mem_cons_of_mem d hd')]
    simp only [isRedAt, RawGen.getElem?_apply_cross_of_lt st (h d List.mem_cons_self)]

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

lemma length_endState (s : List (StrandData V numRed)) :
    ∀ gens : List RawGen, (endState s gens).length = s.length
  | [] => rfl
  | g :: gs => by rw [endState_cons, RawGen.length_apply, length_endState s gs]

/-- The state reached by generators in time order (the head applied first), as computed by the
planner. -/
lemma foldl_eq_endState_reverse (src : List (StrandData V numRed)) (ops : List RawGen) :
    ops.foldl (fun s g => g.apply s) src = endState src ops.reverse := by
  simp [endState, List.foldr_reverse]

/-- The state reached from `src` by applying `gens` right to left, or `none` if some generator
uses a position that does not exist in the state at which it is applied. -/
def runGens (src : List (StrandData V numRed)) : List RawGen → Option (List (StrandData V numRed))
  | [] => some src
  | g :: gs =>
    match runGens src gs with
    | some st => if g.inRange st then some (g.apply st) else none
    | none => none

@[simp] lemma runGens_nil (src : List (StrandData V numRed)) : runGens src [] = some src :=
  rfl

lemma runGens_cons (src : List (StrandData V numRed)) (g : RawGen) (gs : List RawGen) :
    runGens src (g :: gs) =
      (runGens src gs).bind fun st => if g.inRange st then some (g.apply st) else none := by
  simp only [runGens]
  cases runGens src gs <;> rfl

lemma runGens_cons_eq_some_iff {src tgt : List (StrandData V numRed)} {g : RawGen}
    {gs : List RawGen} :
    runGens src (g :: gs) = some tgt ↔
      ∃ st, runGens src gs = some st ∧ g.inRange st = true ∧ g.apply st = tgt := by
  rw [runGens_cons, Option.bind_eq_some_iff]
  simp

lemma runGens_append (src : List (StrandData V numRed)) (l₁ l₂ : List RawGen) :
    runGens src (l₁ ++ l₂) = (runGens src l₂).bind fun st => runGens st l₁ := by
  induction l₁ with
  | nil => simp [runGens]
  | cons g l₁ ih => simp [runGens_cons, ih, Option.bind_assoc]

/-- Generators that run from `src` to `Y` end at `Y`, and their crossings are in range. -/
lemma endState_eq_of_runGens_eq_some {src Y : List (StrandData V numRed)} :
    ∀ {gens : List RawGen}, runGens src gens = some Y →
      endState src gens = Y ∧ ∀ k, RawGen.cross k ∈ gens → k + 1 < src.length
  | [], h => by simp_all [runGens, endState_nil]
  | g :: gs, h => by
    simp only [runGens] at h
    split at h
    · rename_i st hst
      obtain ⟨he, hk⟩ := endState_eq_of_runGens_eq_some hst
      split_ifs at h with hg
      cases h
      refine ⟨by rw [endState_cons, he], fun k hk' => ?_⟩
      rcases List.mem_cons.1 hk' with rfl | hk'
      · simpa [RawGen.inRange, ← he, length_endState] using hg
      · exact hk k hk'
    · simp at h

lemma runGens_eq_some_endState {src st : List (StrandData V numRed)} {gens : List RawGen}
    (h : runGens src gens = some st) : runGens src gens = some (endState src gens) := by
  rw [h, (endState_eq_of_runGens_eq_some h).1]

/-- A word that runs, split in time order into three parts: each part runs from where the
previous one ends. -/
lemma runGens_reverse_append_append {src Y : List (StrandData V numRed)} {A B C : List RawGen}
    (h : runGens src (A ++ B ++ C).reverse = some Y) :
    ∃ tgt, runGens src A.reverse = some (A.foldl (fun s g => g.apply s) src) ∧
      runGens (A.foldl (fun s g => g.apply s) src) B.reverse = some tgt ∧
      runGens tgt C.reverse = some Y := by
  simp only [List.reverse_append, runGens_append, Option.bind_eq_some_iff] at h
  obtain ⟨t, ⟨s, hs, ht⟩, hY⟩ := h
  rw [foldl_eq_endState_reverse, (endState_eq_of_runGens_eq_some hs).1]
  exact ⟨t, hs, ht, hY⟩

lemma runGens_map_dot {st : List (StrandData V numRed)} {ds : List ℕ}
    (h : ∀ p ∈ ds, p < st.length) : runGens st (ds.map .dot) = some st := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    simp only [List.map_cons, runGens, ih fun q hq => h q (by simp [hq])]
    simp [RawGen.inRange, RawGen.apply, h p (by simp)]

lemma runGens_replicate_dot {st : List (StrandData V numRed)} {p : ℕ} (h : p < st.length)
    (n : ℕ) : runGens st (List.replicate n (.dot p)) = some st := by
  rw [← List.map_replicate]
  exact runGens_map_dot fun q hq => (List.eq_of_mem_replicate hq) ▸ h

/-- Dots that run are at existing positions. -/
lemma lt_length_of_runGens_map_dot {st tgt : List (StrandData V numRed)} :
    ∀ {ds : List ℕ}, runGens st (ds.map RawGen.dot) = some tgt → ∀ p ∈ ds, p < st.length
  | [], _ => by simp
  | p :: ds, h => by
    obtain ⟨st', h', hp, -⟩ := runGens_cons_eq_some_iff.1 h
    obtain rfl : st' = st := (endState_eq_of_runGens_eq_some h').1.symm.trans (endState_map_dot _ _)
    simp only [RawGen.inRange, decide_eq_true_eq] at hp
    simpa [hp] using lt_length_of_runGens_map_dot h'

/-- The positions of a braid that runs exist. -/
lemma add_two_lt_length_of_runGens_braid {st tgt : List (StrandData V numRed)} {k : ℕ}
    (h : runGens st [.cross (k + 1), .cross k, .cross (k + 1)] = some tgt) :
    k + 2 < st.length := by
  simp only [runGens] at h
  split_ifs at h with h₁
  simp_all [RawGen.inRange]

/-- Dots that run first are at existing positions. -/
lemma lt_length_of_runGens_append_map_dot {st tgt : List (StrandData V numRed)} {l : List RawGen}
    {ds : List ℕ} (h : runGens st (l ++ ds.map RawGen.dot) = some tgt) :
    ∀ p ∈ ds, p < st.length := by
  rw [runGens_append, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, -⟩ := h
  exact lt_length_of_runGens_map_dot ht

/-! ## Raw words and elements -/

variable (V numRed) in
/-- A raw word: the source state `src` and the generators `gens`, applied right to left (the
**head is applied last**, as in `KLRW.strandGenSeq`). -/
@[ext]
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

/-- The composite of raw elements from `X` to `Y` and from `Y` to `Z` goes from `X` to `Z`. -/
lemma RawElt.isFromTo_comp {V : Type*} [DecidableEq V] {numRed : ℕ} {S : Type*} [CommRing S]
    {X Y Z : List (StrandData V numRed)} {x y : RawElt S V numRed}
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
