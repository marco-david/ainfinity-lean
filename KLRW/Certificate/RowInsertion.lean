/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Basic
public import KLRW.Straightening.Insertion

/-! # The test of a row by inserting generators

The row `a` of `d ≫ d = 0` says that for every summand `c` the composites of two components from `a`
to `c` add up to zero. `checkRowByInsertion` tests this with the algorithm of
`KLRW/Straightening/Insertion.lean`. For components with long words this is more than 20 times
faster than `checkRow`, which plans every rewriting step from the whole word.

The word of a first component `x : a → b` is straightened once. Then the words of all components
`y : b → c` are inserted after it, and the results are added up in a table by their targets `c`.
An entry of this table can have thousands of terms, so it is a search tree (`TermTree`).

The test is sound: a row that passes it passes `checkRow`, if the summands and the components of
the certificate pass their tests (`checkRow_of_checkRowByInsertion` in
`KLRW/Certificate/RowInsertionSoundness.lean`). It is not proved to be complete: in principle a
valid row could be refused, if the results were not in normal form.

## Implementation notes

`checkRowByInsertion` reads the operations of the ring from `CommRing S` once and passes them to
`checkRowByInsertionWith`; see the implementation notes of `KLRW/Straightening/Insertion.lean`. That
function is not inlined (`noinline`): inlining would put the expressions that build the operations
from `CommRing S` back into its body, where the loops would evaluate them again and again.

`TermTree` is used instead of a list, because the search for a word in a list of thousands of terms
would take most of the time. It is used instead of `Std.HashMap`, because its value is defined by
recursion, which keeps the proof of soundness short. It is not balanced; the hashes keep it shallow.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} [DecidableEq V] {numRed : ℕ}

omit [DecidableEq V] in
/-- Whether the word `gens` has a dot on a red strand or a crossing of two red strands, if it is
applied at a state with `n` strands and the positions `reds` of the red strands. Such a word is
zero. -/
def hasRedPattern (reds : List ℕ) (n : ℕ) (gens : List RawGen) : Bool :=
  (findRed n reds 0 gens.reverse).isSome

/-! ## Sums as search trees -/

/-- A linear combination of words with many terms, as a binary search tree by the hashes of the
words. Soundness uses neither the order nor the hashes; they only make it fast to find a word. -/
inductive TermTree (S : Type*) where
  /-- The empty sum. -/
  | leaf
  /-- The term `c • w`, for a word `w` with the hash `h`, and the terms of the two subtrees. -/
  | node (h : UInt64) (c : S) (w : List RawGen) (l r : TermTree S)

namespace TermTree

/-- Add the term `c • w` to the sum, for a word `w` with the hash `h`. -/
def addTerm [Add S] (h : UInt64) (c : S) (w : List RawGen) : TermTree S → TermTree S
  | leaf => node h c w leaf leaf
  | node h' c' w' l r =>
    if h < h' then node h' c' w' (l.addTerm h c w) r
    else if h' < h then node h' c' w' l (r.addTerm h c w)
    else if w = w' then node h' (c' + c) w' l r
    else node h' c' w' l (r.addTerm h c w)

/-- Add `c • r` to the sum. -/
def addSMul [Add S] [Mul S] (c : S) (t : TermTree S) : InsertResult S → TermTree S
  | .word w => t.addTerm (hash w) c w
  | .comb x => x.foldl (fun t u => t.addTerm (hash u.2) (c * u.1) u.2) t

/-- Whether all coefficients are zero. -/
def allZero [Zero S] [DecidableEq S] : TermTree S → Bool
  | leaf => true
  | node _ c _ l r => c = 0 && l.allZero && r.allZero

end TermTree

/-! ## The test -/

section Operations

variable [Zero S] [One S] [Add S] [Mul S] [DecidableEq S]
variable (R : InsertRules S V numRed) (src : Array (StrandData V numRed))

/-- Add `c` times the composite of `N` and the raw element `y` to `acc`. Here `N` is a combination
of straightened words from `src` to `mid`, and `reds` are the positions of the red strands of
`mid`. -/
def addComposite (mid : List (StrandData V numRed)) (reds : List ℕ) (N : InsertResult S) (c : S)
    (y : RawElt S V numRed) (acc : TermTree S) : TermTree S :=
  y.foldl (fun acc u =>
    if mid = u.2.src then
      if hasRedPattern reds src.size u.2.gens then acc
      else acc.addSMul (c * u.1) (insertWord R src u.2.gens N)
    else acc) acc

/-- Add the composites of the term `t` with all components of `ys` to the table `T` of the entries
of the row, by the targets of the components. The word of `t` is straightened once. -/
def addComposites (reds : List ℕ) (t : S × RawWord V numRed) (ys : List (RawComponent S V numRed))
    (T : Std.HashMap ℕ (TermTree S)) : Std.HashMap ℕ (TermTree S) :=
  if hasRedPattern reds src.size t.2.gens then T else
    let N := insertWord R src t.2.gens (.word [])
    let mid := endState t.2.src t.2.gens
    let midReds := redPositions 0 mid
    ys.foldl (fun T y => T.alter y.tgt fun o =>
      some (addComposite R src mid midReds N t.1 y.elt (o.getD .leaf))) T

/-- The entries of a row of `d ≫ d` by their targets: `out` are the components with the source of
the row, and `next b` those with the source `b`. -/
def rowEntries (reds : List ℕ) (out : List (RawComponent S V numRed))
    (next : ℕ → List (RawComponent S V numRed)) : Std.HashMap ℕ (TermTree S) :=
  out.foldl (fun T x => x.elt.foldl (fun T t => addComposites R src reds t (next x.tgt) T) T) ∅

/-- The test `checkRowByInsertion`, with the operations of the ring and the constants `R` of the
relations as arguments. -/
@[noinline, nospecialize]
def checkRowByInsertionWith (st : List (StrandData V numRed)) (out : List (RawComponent S V numRed))
    (next : ℕ → List (RawComponent S V numRed)) : Bool :=
  (out.all fun x => x.elt.all fun t => t.2.src = st) &&
    (rowEntries R st.toArray (redPositions 0 st) out next).all fun _ x => x.allZero

end Operations

/-- **The test of a row** of `d ≫ d = 0` by inserting generators: `st` is the state of the summand
of the row, `out` are the components with this source, and `next b` those with the source `b`. Not
specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkRowByInsertion {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
    (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed))
    (out : List (RawComponent S V numRed)) (next : ℕ → List (RawComponent S V numRed)) : Bool :=
  checkRowByInsertionWith (.ofParams θ P) st out next

end KLRW.Certificate
