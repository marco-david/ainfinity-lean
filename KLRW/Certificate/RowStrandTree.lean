/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RowInsertion
public import KLRW.Straightening.StrandTree

/-! # The test of a row on trees of strands

The row `a` of `d ≫ d = 0` says that for every summand `c` the composites of two components from `a`
to `c` add up to zero. `checkRowByStrands` tests this with the algorithm of
`KLRW/Straightening/StrandTree.lean`. It has the arguments of `checkRowByInsertion` and tests the
same, but it keeps linear combinations as trees by the strands instead of lists of words. For the
rows of `E₆ ω₁` it was measured to be 80 to 500 times faster. For rows with a few short words it can
be slower, since the tables of the constants are computed for every row.

All words of a first component `x : a → b` are straightened into one tree, so equal diagrams of
different words are added up before the words of the second components `y : b → c` are inserted. The
results are added up in one tree for each target `c`.

The test is sound: a row that passes it passes `checkRow`, if the summands and the components of
the certificate pass their tests (`checkRow_of_checkRowByStrands` in
`KLRW/Certificate/RowStrandTreeSoundness.lean`). It is not proved to be complete. It refuses a row
if the words of a first component do not all end with the same labels at the same places. The words
of a component of a certificate do, unless a word has a crossing of two red strands.

## Implementation notes

The attributes `noinline` and `nospecialize` are used as in `KLRW/Certificate/RowInsertion.lean` and
`KLRW/Straightening/StrandTree.lean`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} [DecidableEq V] {numRed : ℕ}

section Operations

variable [Zero S] [One S] [Add S] [Mul S] [DecidableEq S] (R : StrandRules S) (n : ℕ)

/-- The state where a word ends, and the colors at its places. The word starts at the state of
`R`. -/
def wordEnd (w : RawWord V numRed) : List (StrandData V numRed) × Array ℕ :=
  (endState w.src w.gens, StrandTree.placeColors w.gens R.color)

/-- The end of the first word of `x`, or the state `st` with its colors if there is none. -/
def eltEnd (st : List (StrandData V numRed)) (x : RawElt S V numRed) :
    List (StrandData V numRed) × Array ℕ :=
  (x.head?.map fun t => wordEnd R t.2).getD (st, R.color)

/-- Add the products of the tree `x` with the terms of `y` that start at the state `mid`. The
diagrams of `x` end at `mid`, with the colors `L` at the places. -/
@[nospecialize] def addWords (mid : List (StrandData V numRed)) (L : Array ℕ) (x : StrandTree S n)
    (y : RawElt S V numRed) (acc : StrandTree S n) : StrandTree S n :=
  let reds := redPositions 0 mid
  y.foldl (fun acc u =>
    if mid = u.2.src then
      if hasRedPattern reds n u.2.gens then acc
      else StrandTree.add n
        (StrandTree.smul u.1 n (StrandTree.insertWord R n u.2.gens L x).2) acc
    else acc) acc

/-- The entries of a row of `d ≫ d` by their targets: `st` is the state of the summand of the row,
`out` are the components with this source, and `next b` those with the source `b`. -/
@[nospecialize] def rowTrees (st : List (StrandData V numRed))
    (out : List (RawComponent S V numRed))
    (next : ℕ → List (RawComponent S V numRed)) : Std.HashMap ℕ (StrandTree S n) :=
  out.foldl (fun T x =>
    let A := addWords R n st R.color (.one S n) x.elt (.zero S n)
    let e := eltEnd R st x.elt
    (next x.tgt).foldl (fun T y => T.alter y.tgt fun o =>
      some (addWords R n e.1 e.2 A y.elt (o.getD (.zero S n)))) T) ∅

/-- The test `checkRowByStrands`, with the operations of the ring and the constants `R` of the
relations as arguments. -/
@[noinline, nospecialize]
def checkRowByStrandsWith (R : InsertRules S V numRed) (st : List (StrandData V numRed))
    (out : List (RawComponent S V numRed))
    (next : ℕ → List (RawComponent S V numRed)) : Bool :=
  let R := StrandRules.ofState R st
  let n := st.length
  (out.all fun x => x.elt.all fun t => t.2.src = st && wordEnd R t.2 = eltEnd R st x.elt) &&
    (rowTrees R n st out next).all fun _ x => x.isZero n

end Operations

/-- **The test of a row** of `d ≫ d = 0` on trees of strands: `st` is the state of the summand of
the row, `out` are the components with this source, and `next b` those with the source `b`. The
arguments are those of `checkRowByInsertion`. Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkRowByStrands {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
    (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (st : List (StrandData V numRed))
    (out : List (RawComponent S V numRed)) (next : ℕ → List (RawComponent S V numRed)) : Bool :=
  checkRowByStrandsWith (.ofParams θ P) st out next

end KLRW.Certificate
