/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CupSpan
public import KLRW.Certificate.Json

/-! # Spanning witnesses from trees of states

A spanning witness (`KLRW.Certificate.RawSpanWitness`, `KLRW/Certificate/CupSpanCheck.lean`) has
one row for every spanning morphism and every generator of the algebra. For a cup state the rows
follow a pattern, so this file computes them from data whose size is the number of states that
occur, not the number of rows (`KLRW.Certificate.RawSpanTrees`):

* a tree of the spanning states, with the state of the first summand as root: every other
  state is its parent after one crossing. The spanning morphism of a state is the word of
  crossings along the path to the root;
* the known boundaries, which are read as they are. For a cup state there is one for every
  strand `p` of the first summand, red strands included: the dot on the strand `p`, or zero if
  the strand is red;
* for some summands `a` of degree `1`, a tree of states with the state of `a` as root.

The rows (`KLRW.Certificate.RawSpanTrees.toWitness`):

* the dot at the position `p` of a spanning state `Y`: the composite of the spanning morphism
  of `Y` with the known boundary of the strand of the first summand that sits at `p` in `Y`;
* a crossing at a spanning state `Y`, from the state `Z`: the spanning morphism of `Z` if `Z`
  is a spanning state; if `Z` is a state of the tree of the summand `a`, the composite of the
  word of crossings from `Z` to the root of that tree with the component of the differential
  from `a`.

The rows of the crossings between spanning states are right if these crossings are of strands that
commute, and no two neighbouring strands of a spanning state are equal black strands or both red, as
for a cup state. A state `Z` that is in no tree gets an empty row. The check rejects a wrong row.

Nothing is proved about this computation. The rows that it returns are checked by
`KLRW.Certificate.checkSpanWitness`, like rows that are stored.

## Format of the file

The reader `spanTreesOfString` reads an object with the fields

* `"spanning"`: a tree, as a list of pairs `[parent, k]` (see `RawSpanTrees`);
* `"known"`: a list of pairs `[elt, [[a, elt], ...]]`: a known boundary and the pairs of a
  summand and a morphism of its expression. Raw elements are in the format of the
  factorizations (`KLRW/Certificate/Json.lean`);
* `"exits"`: a list of pairs `[a, tree]` of a summand and a tree.

The file is written by `scripts/klrw_presentation.py`.
-/

@[expose] public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

/- The vertex type and the coefficient ring live in `Type`, as in `KLRW/Certificate/Json.lean`:
the readers at the end of this file run in `Except String`, at one universe. -/
variable {S V : Type} {numRed : ℕ}

variable (S V numRed) in
/-- The data from which the rows of a spanning witness of a cup state are computed: a tree of
the spanning states, the known boundaries, and trees of states for summands of degree `1`. A
tree is a list of pairs `(parent, k)`: the state number `j + 1` is the state number `parent`
after the crossing at the position `k`, for the `j`-th pair, and the state number `0` is the
root. -/
structure RawSpanTrees where
  /-- The tree of the spanning states. Its root is the state of the first summand. -/
  spanning : List (ℕ × ℕ)
  /-- The known boundaries, as in `RawSpanWitness.known`. -/
  known : List (RawElt S V numRed × List (ℕ × RawElt S V numRed))
  /-- Pairs of a summand and a tree whose root is the state of the summand. -/
  exits : List (ℕ × List (ℕ × ℕ))

/-- The states of a tree with the root `root`. Each comes with the word of crossings from the
state to the root, in the order of time (the head is applied first), and with the list of its
strands by their positions in the root. A pair with a parent that does not exist gives the
root. -/
def treeNodes (root : List (StrandData V numRed)) (tree : List (ℕ × ℕ)) :
    Array (List (StrandData V numRed) × List RawGen × Array ℕ) :=
  let rootNode := (root, [], Array.range root.length)
  tree.foldl (init := #[rootNode]) fun nodes t =>
    let (st, word, names) := nodes[t.1]?.getD rootNode
    nodes.push ((RawGen.cross t.2).apply st, .cross t.2 :: word,
      names.swapIfInBounds t.2 (t.2 + 1))

variable [DecidableEq V] [Hashable V] [One S]

/-- The spanning witness of the data `t` for the certificate `cert`: the spanning morphisms are
the words of crossings from the states of the tree to its root, the state of the first summand,
and the rows are computed as the module docstring describes. A row for which the data has no
state is empty. -/
def RawSpanTrees.toWitness (cert : RawCertificate S V numRed) (t : RawSpanTrees S V numRed) :
    RawSpanWitness S V numRed :=
  let nodes := treeNodes ((cert.summands.head?.map (·.state)).getD []) t.spanning
  let index : Std.HashMap (List (StrandData V numRed)) ℕ :=
    nodes.zipIdx.foldl (fun m nd => m.insertIfNew nd.1.1 nd.2) ∅
  let exits : Std.HashMap (List (StrandData V numRed)) (ℕ × List RawGen) :=
    t.exits.foldl (init := ∅) fun m at_ =>
      (treeNodes ((cert.summands[at_.1]?.map (·.state)).getD []) at_.2).foldl (init := m)
        fun m nd => m.insertIfNew nd.1 (at_.1, nd.2.1)
  { spanning := nodes.toList.map fun nd => (nd.1, [(1, ⟨nd.1, nd.2.1.reverse⟩)])
    known := t.known
    row := fun j i =>
      match nodes[j]? with
      | none => ⟨[], [], []⟩
      | some (Y, word, names) =>
        if i < Y.length then ⟨[], [], [(names[i]?.getD 0, [(1, ⟨Y, word.reverse⟩)])]⟩
        else
          let Z := (RawGen.cross (i - Y.length)).apply Y
          match index[Z]?, exits[Z]? with
          | some j', _ => ⟨[(1, j')], [], []⟩
          | none, some (a, h) => ⟨[], [(a, [(1, ⟨Z, h.reverse⟩)])], []⟩
          | none, none => ⟨[], [], []⟩ }

omit [DecidableEq V] [Hashable V] [One S]

variable [FromJson S]

/-- Read a tree: a list of pairs `[parent, k]`. -/
def treeOfJson? (j : Json) : Except String (List (ℕ × ℕ)) := do
  (← j.getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [parent, k] => pure (← parent.getNat?, ← k.getNat?)
    | _ => throw "a node of a tree is [parent, k]"

/-- Read a known boundary: a pair `[elt, [[a, elt], ...]]`. -/
def knownBoundaryOfJson? (decV : ℕ → Option V) (j : Json) :
    Except String (RawElt S V numRed × List (ℕ × RawElt S V numRed)) := do
  match (← j.getArr?).toList with
  | [elt, terms] =>
    pure (← rawEltOfJson? decV elt, ← (← terms.getArr?).toList.mapM fun t => do
      match (← t.getArr?).toList with
      | [a, h] => pure (← a.getNat?, ← rawEltOfJson? decV h)
      | _ => throw "a term of a boundary is [summand, elt]")
  | _ => throw "a known boundary is [elt, terms]"

/-- The data of a JSON file with the fields `"spanning"`, `"known"` and `"exits"`, or an error
message. -/
def spanTreesOfString? (decV : ℕ → Option V) (s : String) :
    Except String (RawSpanTrees S V numRed) := do
  let j ← Json.parse s
  pure ⟨← treeOfJson? (← j.getObjVal? "spanning"),
    ← (← (← j.getObjVal? "known").getArr?).toList.mapM (knownBoundaryOfJson? decV),
    ← (← (← j.getObjVal? "exits").getArr?).toList.mapM fun t => do
      match (← t.getArr?).toList with
      | [a, tree] => pure (← a.getNat?, ← treeOfJson? tree)
      | _ => throw "an entry of the exits is [summand, tree]"⟩

/-- The data of a JSON file. A file that cannot be read gives the data without trees and known
boundaries. -/
def spanTreesOfString (decV : ℕ → Option V) (s : String) : RawSpanTrees S V numRed :=
  (spanTreesOfString? decV s).toOption.getD ⟨[], [], []⟩

end KLRW.Certificate
