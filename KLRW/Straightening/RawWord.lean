/-
Copyright (c) 2026 Lillian Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lillian Liu, Marco David
-/
module

public import KLRW.KLRWObjects

/-! # Raw words in the KLRW algebra

A computable, kernel-evaluable model of words in the generators of the KLRW algebra
(`KLRW.KLRWAlg`), used to check certificates (computed complexes) by straightening.

* A *raw state* is a `List (StrandData V numRed)`: the strands from left to right. Nothing here
  requires it to be a valid `KLRWObject`; `RawState.IsValid` checks that.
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

`RawWord.degree` is the syntactic `q`-degree of a word: a dot has degree `2`; a crossing of two
black strands has degree `-2` (same label), `1` (adjacent labels) or `0` (other labels); a
crossing of a black strand `i` with the red strand `m` has degree `⟨αᵢ^∨, λₘ⟩`; a crossing of
two red strands (which is zero in the algebra) has degree `0`. These are the degrees of a simply
laced Dynkin diagram.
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

/-- Whether the strand at position `p` of the state `st` exists and is red. -/
def isRedAt (st : List (StrandData V numRed)) (p : ℕ) : Bool :=
  match st[p]? with
  | some (.red _) => true
  | _ => false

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

/-- Whether the positions used by the generator `g` exist in the state `st`. -/
def RawGen.inRange (st : List (StrandData V numRed)) : RawGen → Bool
  | .dot p => p < st.length
  | .cross k => k + 1 < st.length

/-- The state reached from `src` by applying `gens` right to left (the last generator first), as
in `KLRW.strandGenSeqEnd`. No range check. -/
def endState (src : List (StrandData V numRed)) (gens : List RawGen) :
    List (StrandData V numRed) :=
  gens.foldr RawGen.apply src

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
def RawElt.IsFromTo [DecidableEq V] (a b : List (StrandData V numRed)) (x : RawElt S V numRed) :
    Bool :=
  x.all fun t => t.2.src = a && t.2.target? = some b

end Elt

/-! ## Degrees -/

section Degree

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The `q`-degree of the crossing of the strands `a` (left) and `b` (right). -/
def crossDegree (P : KLRWStructure Γ numRed) : StrandData V numRed → StrandData V numRed → ℤ
  | .black i, .black j => if i = j then -2 else if Γ.Adj i j then 1 else 0
  | .black i, .red m => P.redStrands m i
  | .red m, .black i => P.redStrands m i
  | .red _, .red _ => 0

/-- The `q`-degree of the generator `g` applied at the state `st`: `2` for a dot, `crossDegree`
of the two strands for a crossing (`0` if they do not exist). -/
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
def RawElt.IsHomogeneous {S : Type*} (P : KLRWStructure Γ numRed) (d : ℤ)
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
def RawState.IsValid [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
    (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed)) : Bool :=
  decide (∀ i : V, st.count (.black i) = P.blackStrands i) &&
    st.filterMap redIndex? = List.range numRed

end KLRW.Straightening
