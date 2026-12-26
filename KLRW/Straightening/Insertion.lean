/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.LocalRule

/-! # Straightening by inserting generators

`normalize` searches the whole word for a pattern before every rewriting step. This file
straightens a word one generator at a time instead, without a search and without a table:
`insertGen R src n g w` straightens the word `g :: w`, for a word `w` in normal form.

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

## Main definitions

* `GenComb`: a linear combination of lists of generators, applied at one source state.
* `InsertRules`: the constants of the relations; `InsertRules.ofParams θ P` are those of `θ`.
* `insertGen`, `insertWord`: a generator, or a word, after straightened words.

`KLRW/Straightening/InsertionSoundness.lean` proves that inserting generators does not change the
value in the KLRW algebra, whatever the word `w`.

## Implementation notes

The number `n` only bounds the depth of the recursion. If it is used up, `insertGen` returns the
word `g :: w` unchanged, which is sound. So the definition needs no proof of termination.

The functions take the operations of the ring one by one (`Mul S`, `Add S`, ...), and the constants
of the relations as a record. Compiled code that is not specialized to a ring would otherwise build
these instances again from `CommRing S` for every operation, and this would take most of the time.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ} {S : Type*}

/-! ## Combinations of words -/

/-- A linear combination of lists of generators, all applied at the same source state. -/
abbrev GenComb (S : Type*) := List (S × List RawGen)

namespace GenComb

variable [Add S]

/-- Add the term `c • w`, merging equal words. -/
def addTerm (c : S) (w : List RawGen) : GenComb S → GenComb S
  | [] => [(c, w)]
  | u :: x => if u.2 = w then (u.1 + c, w) :: x else u :: addTerm c w x

/-- Add `c • x` to `acc`. -/
def addSMul [Mul S] (c : S) (x acc : GenComb S) : GenComb S :=
  x.foldl (fun acc t => addTerm (c * t.1) t.2 acc) acc

end GenComb

/-- The result of inserting generators: a single word with the coefficient `1`, the usual case,
which needs no arithmetic, or a linear combination of words. -/
inductive InsertResult (S : Type*) where
  /-- One word with the coefficient `1`. -/
  | word (w : List RawGen)
  /-- A linear combination of words. -/
  | comb (x : GenComb S)

namespace InsertResult

/-- Put `g` in front of all words. -/
def cons (g : RawGen) : InsertResult S → InsertResult S
  | .word w => .word (g :: w)
  | .comb x => .comb (x.map fun t => (t.1, g :: t.2))

variable [Add S] [Mul S]

/-- Add `c • r` to `acc`. -/
def addTo (c : S) (acc : GenComb S) : InsertResult S → GenComb S
  | .word w => GenComb.addTerm c w acc
  | .comb x => GenComb.addSMul c x acc

/-- Replace every word `w` of `r` by `f w`. -/
@[inline] def bind [Zero S] [DecidableEq S] (f : List RawGen → InsertResult S)
    (r : InsertResult S) : InsertResult S :=
  match r with
  | .word w => f w
  | .comb x => .comb (x.foldl (fun acc t => if t.1 = 0 then acc else (f t.2).addTo t.1 acc) [])

end InsertResult

/-! ## The constants of the relations -/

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
empty word if both are black `i`. -/
def dotTerms (c : V → S) :
    Option (StrandData V numRed) → Option (StrandData V numRed) → GenComb S
  | some (.black i), some (.black j) => if i = j then [(c i, [])] else []
  | _, _ => []

/-- The right side of the bigon relation at `h` for the two given strands; `none` if there is no
relation for them. -/
def bigonTerms [One S] (h : ℕ) :
    Option (StrandData V numRed) → Option (StrandData V numRed) → Option (GenComb S)
  | some (.black i), some (.black j) =>
    if i = j then some []
    else if R.adj i j then some [(R.bigon i j, [.dot h]), (R.bigon j i, [.dot (h + 1)])]
    else some [(1, [])]
  | some (.red m), some (.black i) =>
    some [(R.bigonRed m i, List.replicate (R.redDots m i) (.dot (h + 1)))]
  | some (.black i), some (.red m) =>
    some [(R.bigonRed m i, List.replicate (R.redDots m i) (.dot h))]
  | _, _ => none

/-- The correction terms of the braid relation at `h` for the three given strands. -/
def braidTerms (h : ℕ) : Option (StrandData V numRed) → Option (StrandData V numRed) →
    Option (StrandData V numRed) → GenComb S
  | some (.black i), some (.black j), some (.black i') =>
    if i' = i ∧ R.adj i j then [(R.braid i j, [])] else []
  | some (.black i), some (.red m), some (.black i') =>
    if i' = i then (List.range (R.redDots m i)).map fun e => (R.braidRed m i,
      List.replicate e (.dot h) ++ List.replicate (R.redDots m i - 1 - e) (.dot (h + 2)))
    else []
  | _, _, _ => []

end InsertRules

/-! ## Inserting a generator -/

/-- The position at the source of the strand that is at the position `p` after the word. -/
def sourcePos : List RawGen → ℕ → ℕ
  | [], p => p
  | .dot _ :: w, p => sourcePos w p
  | .cross k :: w, p => sourcePos w (if p = k then k + 1 else if p = k + 1 then k else p)

/-- The strand at the position `p` after the word `w` from the state `src`. -/
@[inline] def strandAfter (src : Array (StrandData V numRed)) (w : List RawGen) (p : ℕ) :
    Option (StrandData V numRed) :=
  src[sourcePos w p]?

/-- Whether the word starts with the crossings `h + 1, h + 2, ..., k`. -/
def runReaches (k h : ℕ) : List RawGen → Bool
  | .cross j :: w => j = h + 1 && (j = k || runReaches k j w)
  | _ => false

section Insert

variable [Zero S] [One S] [Add S] [Mul S] [DecidableEq S]

/-- Add the products of the terms `ts` with the word `w` to `acc`, where `f` inserts a
generator. -/
@[specialize] def addProducts (f : RawGen → List RawGen → InsertResult S) (ts : GenComb S)
    (w : List RawGen) (acc : GenComb S) : GenComb S :=
  ts.foldl (fun acc t =>
    (t.2.foldr (fun g (r : InsertResult S) => r.bind (f g)) (.word w)).addTo t.1 acc) acc

/-- The result `main`, plus the products of the correction terms `ts` with the word `w`. -/
@[specialize] def addCorrections (f : RawGen → List RawGen → InsertResult S) (ts : GenComb S)
    (w : List RawGen) (main : InsertResult S) : InsertResult S :=
  match ts with
  | [] => main
  | ts => .comb (addProducts f ts w (main.addTo 1 []))

variable [DecidableEq V] (R : InsertRules S V numRed) (src : Array (StrandData V numRed))

/-- The straightening of the word `g :: w`, for a word `w` in normal form from the state `src`. The
first argument bounds the depth of the recursion (see the module docstring). -/
def insertGen : ℕ → RawGen → List RawGen → InsertResult S
  | 0, g, w => .word (g :: w)
  | _ + 1, g, [] => .word [g]
  | n + 1, .dot p, .dot q :: w =>
    if q ≤ p then .word (.dot p :: .dot q :: w) else (insertGen n (.dot p) w).cons (.dot q)
  | n + 1, .dot p, .cross h :: w =>
    if p = h then
      addCorrections (insertGen n)
        (InsertRules.dotTerms R.dotLeft (strandAfter src w h) (strandAfter src w (h + 1))) w
        ((insertGen n (.dot (h + 1)) w).bind (insertGen n (.cross h)))
    else if p = h + 1 then
      addCorrections (insertGen n)
        (InsertRules.dotTerms R.dotRight (strandAfter src w h) (strandAfter src w (h + 1))) w
        ((insertGen n (.dot h) w).bind (insertGen n (.cross h)))
    else (insertGen n (.dot p) w).bind (insertGen n (.cross h))
  | _ + 1, .cross k, .dot q :: w => .word (.cross k :: .dot q :: w)
  | n + 1, .cross k, .cross h :: w =>
    if k = h then
      match R.bigonTerms h (strandAfter src w h) (strandAfter src w (h + 1)) with
      | some ts => .comb (addProducts (insertGen n) ts w [])
      | none => .word (.cross k :: .cross h :: w)
    else if k + 1 < h then (insertGen n (.cross k) w).cons (.cross h)
    else if runReaches k h w then
      if h + 1 = k then
        let v := w.tail
        addCorrections (insertGen n)
          (R.braidTerms h (strandAfter src v h) (strandAfter src v (h + 1))
            (strandAfter src v (h + 2))) v
          (((insertGen n (.cross h) v).cons (.cross k)).cons (.cross h))
      else (insertGen n (.cross k) w).bind (insertGen n (.cross h))
    else .word (.cross k :: .cross h :: w)

/-- The bound for the depth of the recursion of `insertGen` that `insertWord` uses. -/
def insertDepth : ℕ := 1000000

/-- The straightening of the words of `r`, each followed by the word `gens`. -/
def insertWord (gens : List RawGen) (r : InsertResult S) : InsertResult S :=
  gens.foldr (fun g r => r.bind (insertGen R src insertDepth g)) r

end Insert

end KLRW.Straightening
