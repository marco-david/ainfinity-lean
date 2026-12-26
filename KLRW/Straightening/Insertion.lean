/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWAlgebra
public import KLRW.Straightening.InsertResult

/-! # Straightening by inserting generators

`normalize` searches the whole word for a pattern before every rewriting step. This file
straightens a word one generator at a time instead, without a search and without a table:
`insertGen R src g w` straightens the word `g :: w`, for a word `w` in normal form.

## The algorithm

In time order a word in normal form has its dots first, and then descending runs of crossings. The
new generator `g` moves towards the start of the word, past one generator after the other, with the
relations of the KLRW algebra:

* a dot moves past a crossing, with a correction term if the strands of the crossing are equal;
* a crossing commutes with a distant one, and makes a bigon with an equal one;
* a crossing `k` that meets a run through `k` and `k - 1` passes it by a braid relation, with
  correction terms. Otherwise it extends the last run or starts a new one, and stays.

The strands at a place in the word are only looked up where a relation depends on them, by
following a position back to the source (`sourcePos`).

Words with a dot on a red strand or a crossing of two red strands are zero. The algorithm does not
look for them. The caller removes them first (`hasRedPattern`), and the moves create no new ones.

## Main definitions

* `DotComb`: a linear combination of products of dots, the form of all correction terms.
* `InsertRules`: the constants of the relations; `InsertRules.ofParams θ P` are those of `θ`.
* `insertGen`, `insertWord`: a generator, or a word, after straightened words.
* `insertMeasure`: the measure for the termination of `insertGen`.

`KLRW/Straightening/InsertionSoundness.lean` proves that inserting generators does not change the
value in the KLRW algebra, whatever the word `w`. It is not proved that the results are in normal
form.

## Implementation notes

The recursion inserts generators into its own results, so its termination needs a fact about them:
no result has more crossings than the word that it straightens. The results carry this bound
(`BoundedResult`), and `insertGen` forgets it. With the bound, every recursive call decreases
`insertMeasure`. Calls with the same number of crossings are of three kinds: a dot moves into a
shorter word; the crossing that a dot has passed is inserted again; and a crossing `k` that has
passed the crossing `h < k` is followed by inserting `h` again.

The functions take the operations of the ring one by one (`Mul S`, `Add S`, ...), and the constants
of the relations as a record. Compiled code that is not specialized to a ring would otherwise build
these instances again from `CommRing S` for every operation, and this would take most of the time.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ} {S : Type*}

/-! ## The constants of the relations -/

/-- A linear combination of products of dots. A product is given by the positions of its dots. All
correction terms of the relations have this form. -/
abbrev DotComb (S : Type*) := List (S × List ℕ)

/-- The products of dots as words. -/
def DotComb.toGenComb (ts : DotComb S) : GenComb S :=
  ts.map fun t => (t.1, t.2.map .dot)

/-- The constants of the relations of the KLRW algebra, with their signs. -/
structure InsertRules (S V : Type*) (numRed : ℕ) where
  /-- Whether two labels are adjacent. -/
  adj : V → V → Bool
  /-- The correction for a dot on the left strand of a crossing of two strands `i`. -/
  dotLeft : V → S
  /-- The correction for a dot on the right strand of a crossing of two strands `i`. -/
  dotRight : V → S
  /-- The coefficient of the dot on the left strand in the bigon of adjacent strands `i`, `j`; that
  of the right strand is `bigon j i`. -/
  bigon : V → V → S
  /-- The correction of the braid relation of black strands `i`, `j`, `i`. -/
  braid : V → V → S
  /-- The number of dots in the bigon of the `m`-th red strand and a black strand `i`. -/
  redDots : Fin numRed → V → ℕ
  /-- The coefficient of the bigon of a red strand and a black strand. -/
  bigonRed : Fin numRed → V → S
  /-- The correction of the braid relation of a black, a red and a black strand. -/
  braidRed : Fin numRed → V → S

namespace InsertRules

/-- The constants of the relations for the parameters `θ`. -/
def ofParams [CommRing S] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (θ : KLRWParams S Γ)
    (P : KLRWStructure Γ numRed) : InsertRules S V numRed where
  adj i j := decide (Γ.Adj i j)
  dotLeft i := θ.r i
  dotRight i := -θ.r i
  bigon i j := if h : Γ.Adj i j then θ.t ⟨(i, j), h⟩ else 0
  braid i j := if h : Γ.Adj i j then -(θ.r i * θ.t ⟨(i, j), h⟩) else 0
  redDots m i := P.redStrands m i
  bigonRed m i := θ.u i ^ P.redStrands m i
  braidRed m i := -(θ.r i * θ.u i ^ P.redStrands m i)

variable [DecidableEq V] (R : InsertRules S V numRed)

/-- The correction term for a dot that passes a crossing of the two given strands: `c i` times the
empty product if both are black `i`. -/
def dotTerms (c : V → S) :
    Option (StrandData V numRed) → Option (StrandData V numRed) → DotComb S
  | some (.black i), some (.black j) => if i = j then [(c i, [])] else []
  | _, _ => []

/-- The right side of the bigon relation at `h` for the two given strands; `none` if one of them
does not exist or both are red. -/
def bigonTerms [One S] (h : ℕ) :
    Option (StrandData V numRed) → Option (StrandData V numRed) → Option (DotComb S)
  | some (.black i), some (.black j) =>
    if i = j then some []
    else if R.adj i j then some [(R.bigon i j, [h]), (R.bigon j i, [h + 1])]
    else some [(1, [])]
  | some (.red m), some (.black i) =>
    some [(R.bigonRed m i, List.replicate (R.redDots m i) (h + 1))]
  | some (.black i), some (.red m) =>
    some [(R.bigonRed m i, List.replicate (R.redDots m i) h)]
  | _, _ => none

/-- The correction terms of the braid relation at `h` for the three given strands. -/
def braidTerms (h : ℕ) : Option (StrandData V numRed) → Option (StrandData V numRed) →
    Option (StrandData V numRed) → DotComb S
  | some (.black i), some (.black j), some (.black i') =>
    if i' = i ∧ R.adj i j then [(R.braid i j, [])] else []
  | some (.black i), some (.red m), some (.black i') =>
    if i' = i then (List.range (R.redDots m i)).map fun e => (R.braidRed m i,
      List.replicate e h ++ List.replicate (R.redDots m i - 1 - e) (h + 2))
    else []
  | _, _, _ => []

end InsertRules

/-! ## Inserting a generator -/

/-- The position at the source of the strand that is at the position `p` after the word, if every
crossing of the word swaps two strands (see `strandAfter`). -/
def sourcePos : List RawGen → ℕ → ℕ
  | [], p => p
  | .dot _ :: w, p => sourcePos w p
  | .cross k :: w, p => sourcePos w (if p = k then k + 1 else if p = k + 1 then k else p)

/-- The strand at the position `p` after the word `w` from the state `src`, if all crossings of `w`
are in range and none is of two red strands. Otherwise `w` is zero. -/
@[inline] def strandAfter (src : Array (StrandData V numRed)) (w : List RawGen) (p : ℕ) :
    Option (StrandData V numRed) :=
  src[sourcePos w p]?

/-- Whether the word starts with the crossings `h + 1, h + 2, ..., k`. -/
def runReaches (k h : ℕ) : List RawGen → Bool
  | .cross j :: w => j = h + 1 && (j = k || runReaches k j w)
  | _ => false

/-! ## The measure for termination -/

/-- A run through `k` that starts above `h` shows `h < k`. -/
lemma lt_of_runReaches {k : ℕ} : ∀ {h : ℕ} {w : List RawGen}, runReaches k h w = true → h < k
  | h, .cross j :: w, hr => by
    simp only [runReaches, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨rfl, rfl | hr⟩
    · exact Nat.lt_succ_self _
    · exact Nat.lt_of_succ_lt (lt_of_runReaches hr)
  | _, [], hr => by simp [runReaches] at hr
  | _, .dot _ :: _, hr => by simp [runReaches] at hr

/-- A word that starts with a run has one crossing more than its tail. -/
lemma numCrossings_tail_of_runReaches {k h : ℕ} {w : List RawGen} (hr : runReaches k h w = true) :
    numCrossings w.tail + 1 = numCrossings w := by
  rcases w with _ | ⟨_ | j, w⟩ <;> simp_all [runReaches]

/-- The measure that decreases in the recursion of `boundedInsertGen`, in the lexicographic order:
the number of crossings of `g :: w`; then a crossing `g` is smaller than a dot; then the position of
the crossing `g`, or the length of `w` for a dot. -/
def insertMeasure : RawGen → List RawGen → ℕ × ℕ × ℕ
  | .dot _, w => (numCrossings w, 1, w.length)
  | .cross k, w => (numCrossings w + 1, 0, k)

/-! ## The algorithm -/

section Insert

variable [Zero S] [One S] [Add S] [Mul S] [DecidableEq S]

section Products

variable {m m' : ℕ} (f : (p : ℕ) → (w : List RawGen) → numCrossings w ≤ m → BoundedResult S m)

/-- Insert the dots at the positions `ps` after the words of `r`, where `f` inserts a dot. -/
@[specialize] def insertDots (ps : List ℕ) (r : BoundedResult S m) : BoundedResult S m :=
  ps.foldr (fun p r => r.bind (f p)) r

/-- Add the products of the terms `ts` with the word `w` to `acc`, where `f` inserts a dot. -/
@[specialize] def addProducts (hm : m ≤ m') (ts : DotComb S) (w : List RawGen)
    (hw : numCrossings w ≤ m) (acc : BoundedComb S m') : BoundedComb S m' :=
  ts.foldl (fun acc t => acc.addSMul t.1 ((insertDots f t.2 (.word w hw)).ofLE hm)) acc

/-- The result `main`, plus the products of the correction terms `ts` with the word `w`. -/
@[specialize] def addCorrections (hm : m ≤ m') (ts : DotComb S) (w : List RawGen)
    (hw : numCrossings w ≤ m) (main : BoundedResult S m') : BoundedResult S m' :=
  match ts with
  | [] => main
  | ts => .comb (addProducts f hm ts w hw main.terms)

end Products

variable [DecidableEq V] (R : InsertRules S V numRed) (src : Array (StrandData V numRed))

/-- The straightening of the word `g :: w`, for a word `w` in normal form from the state `src`,
together with the bound for its crossings that the recursion needs (`insertMeasure`). -/
def boundedInsertGen : (g : RawGen) → (w : List RawGen) → BoundedResult S (numCrossings (g :: w))
  | g, [] => .word [g] le_rfl
  | .dot p, .dot q :: w =>
    if q ≤ p then .word (.dot p :: .dot q :: w) le_rfl
    else (boundedInsertGen (.dot p) w).cons (.dot q) (by simp)
  | .dot p, .cross h :: w =>
    let insertDot (p : ℕ) (u : List RawGen) (hu : numCrossings u ≤ numCrossings w) :=
      (boundedInsertGen (.dot p) u).ofLE (by simpa using hu)
    let insertCross (u : List RawGen) (hu : numCrossings u ≤ numCrossings w) :=
      (boundedInsertGen (.cross h) u).ofLE (m' := numCrossings (.dot p :: .cross h :: w))
        (by simpa using hu)
    if p = h then
      addCorrections insertDot (by simp)
        (InsertRules.dotTerms R.dotLeft (strandAfter src w h) (strandAfter src w (h + 1))) w le_rfl
        ((insertDot (h + 1) w le_rfl).bind insertCross)
    else if p = h + 1 then
      addCorrections insertDot (by simp)
        (InsertRules.dotTerms R.dotRight (strandAfter src w h) (strandAfter src w (h + 1))) w le_rfl
        ((insertDot h w le_rfl).bind insertCross)
    else (insertDot p w le_rfl).bind insertCross
  | .cross k, .dot q :: w => .word (.cross k :: .dot q :: w) le_rfl
  | .cross k, .cross h :: w =>
    if k = h then
      match R.bigonTerms h (strandAfter src w h) (strandAfter src w (h + 1)) with
      | some [(c, [])] => if c = 1 then .word w (by grind) else
          .comb ⟨[(c, w)], List.forall_mem_singleton.2 (by grind)⟩
      | some ts => .comb (addProducts (m := numCrossings w)
          (fun p u hu => (boundedInsertGen (.dot p) u).ofLE (by simpa using hu))
          (by grind) ts w le_rfl ⟨[], List.forall_mem_nil _⟩)
      | none => .word (.cross k :: .cross h :: w) le_rfl
    else if k + 1 < h then (boundedInsertGen (.cross k) w).cons (.cross h) (by simp)
    else if hr : runReaches k h w then
      have hlt := lt_of_runReaches hr
      have hw := numCrossings_tail_of_runReaches hr
      if h + 1 = k then
        addCorrections (m := numCrossings w.tail)
          (fun p u hu => (boundedInsertGen (.dot p) u).ofLE (by simpa using hu))
          (by grind)
          (R.braidTerms h (strandAfter src w.tail h) (strandAfter src w.tail (h + 1))
            (strandAfter src w.tail (h + 2))) w.tail le_rfl
          (((boundedInsertGen (.cross h) w.tail).cons (m' := numCrossings w.tail + 2) (.cross k)
            (by simp)).cons (.cross h) (by grind))
      else (boundedInsertGen (.cross k) w).bind fun u hu =>
        (boundedInsertGen (.cross h) u).ofLE (by grind)
    else .word (.cross k :: .cross h :: w) le_rfl
termination_by g w => insertMeasure g w
decreasing_by
  all_goals
    simp only [insertMeasure, Prod.lex_def, numCrossings_dot_cons, numCrossings_cross_cons,
      List.length_cons, true_and] at *
    omega

/-- The straightening of the word `g :: w`, for a word `w` in normal form from the state `src`. -/
def insertGen (g : RawGen) (w : List RawGen) : InsertResult S :=
  (boundedInsertGen R src g w).1

/-- The straightening of the words of `r`, each followed by the word `gens`. -/
def insertWord (gens : List RawGen) (r : InsertResult S) : InsertResult S :=
  gens.foldr (fun g r => r.bind r.forall_true fun w _ => insertGen R src g w) r

end Insert

end KLRW.Straightening
