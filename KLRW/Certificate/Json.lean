/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.StateReduction
public import Lean.Data.Json

/-! # Reading witnesses of exactness from JSON

The witnesses of exactness at the states (`KLRW.Certificate.RawStateWitness`: a contracting
homotopy or a comparison with the Koszul complex), the reductions of the other states
(`KLRW.Certificate.RawStateReduction`) and the factorizations through violated states
(`KLRW.Certificate.isViolatedElt`) are computed outside Lean, by `scripts/klrw_homotopy.py`, and
written as JSON. This file reads them. The reader is not trusted and nothing is proved about it:
the data it returns is checked by `KLRW.Certificate.checkStateWitness`,
`KLRW.Certificate.checkStateReductionChain` and `KLRW.Certificate.checkDegreeZero`, and the
states of the data that was read have to cover all states. Data that cannot be read gives the
empty list, which fails these checks.

## Format of the witnesses

A file is an object with a field `"states"`, a list of objects with the fields

* `"strands"`: the state, a list of integers: `i ≥ 0` for a black strand labeled by the vertex
  number `i`, and `-(m + 1)` for the red strand `m`;
* `"kind"`: `"homotopy"` or `"comparison"`;
* `"entries"`: a list of `[src, word, image, boundary]`, one for each basis element, where
  `image` and `boundary` are lists of terms `[tgt, coeff, dots, word]` in the basis;
* for a comparison, `"lift"`: a list of `[J, terms]`, and `"proj"`: a list of
  `[src, word, [[J, [[coeff, dots], ...]], ...]]`.

Coefficients are read with `Lean.FromJson S` for the coefficient ring `S`, which is determined by
the expected type: for `ℤ`, a JSON integer (`Lean.Json.getInt?`). For `ℚ`, the scoped instance
`KLRW.Certificate.instFromJsonRat` reads a JSON integer `n` or a pair `[p, q]` of integers with
`q > 0`, meaning `p / q`.

## Format of the factorizations

A file is an object with a field `"factorizations"`, a list of raw elements. A raw element is a
list of terms `[coeff, strands, gens]`: a coefficient, the source state of a raw word and its
generators, in the order of the Lean list (the head is applied last). A generator is an
integer: `k ≥ 0` is the crossing at the position `k`, and `-(p + 1)` is the dot at the
position `p`.

## Format of the reductions

A file is an object with a field `"reductions"`, a list of pairs `[strands, elt]`: a state, and
a raw element in the format of the factorizations. The order of the list matters: the reductions
are checked as a chain (`KLRW.Certificate.checkStateReductionChain`).
-/

@[expose] public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

/- The vertex type and the coefficient ring live in `Type`: the `Except` monad cannot mix
universes. -/
variable {S V : Type} [FromJson S] {numRed : ℕ}

/-- Read a rational number: a JSON integer `n`, or a pair `[p, q]` of integers with `q > 0`,
meaning `p / q`. -/
scoped instance instFromJsonRat : FromJson ℚ where
  fromJson?
    | .arr #[p, q] => do
      let p : ℤ ← p.getInt?
      let q : ℤ ← q.getInt?
      if 0 < q then pure (p / q) else throw "the denominator of a rational number must be positive"
    | j => do pure ((← j.getInt?) : ℚ)

/-- Read a list of natural numbers. -/
def natListOfJson? (j : Json) : Except String (List ℕ) := do
  (← j.getArr?).toList.mapM Json.getNat?

/-- Read a strand: `i ≥ 0` is the black strand labeled by the vertex `decV i`, and `-(m + 1)`
is the red strand `m`. -/
def strandOfJson? (decV : ℕ → Option V) (j : Json) : Except String (StrandData V numRed) := do
  let i : ℤ ← j.getInt?
  if 0 ≤ i then
    match decV i.toNat with
    | some v => pure (.black v)
    | none => throw s!"unknown vertex {i}"
  else if h : (-i - 1).toNat < numRed then pure (.red ⟨(-i - 1).toNat, h⟩)
  else throw s!"unknown red strand {i}"

/-- Read a state: a list of strands. -/
def stateOfJson? (decV : ℕ → Option V) (j : Json) :
    Except String (List (StrandData V numRed)) := do
  (← j.getArr?).toList.mapM (strandOfJson? decV)

/-- Read a term `[tgt, coeff, dots, word]` of an expansion in the basis. -/
def termOfJson? (j : Json) : Except String (ℕ × S × List ℕ × List ℕ) := do
  match (← j.getArr?).toList with
  | [tgt, coeff, dots, word] =>
    pure (← tgt.getNat?, ← fromJson? coeff, ← natListOfJson? dots, ← natListOfJson? word)
  | _ => throw "a term is [tgt, coeff, dots, word]"

/-- Read a list of terms of an expansion in the basis. -/
def termsOfJson? (j : Json) : Except String (List (ℕ × S × List ℕ × List ℕ)) := do
  (← j.getArr?).toList.mapM termOfJson?

/-- Read an entry `[src, word, image, boundary]` of a homotopy. -/
def entryOfJson? (j : Json) : Except String
    (ℕ × List ℕ × List (ℕ × S × List ℕ × List ℕ) × List (ℕ × S × List ℕ × List ℕ)) := do
  match (← j.getArr?).toList with
  | [src, word, image, boundary] =>
    pure (← src.getNat?, ← natListOfJson? word, ← termsOfJson? image, ← termsOfJson? boundary)
  | _ => throw "an entry is [src, word, image, boundary]"

/-- Read the homotopy of a state object: its fields `"strands"` and `"entries"`. -/
def RawStateHomotopy.ofJson? [DecidableEq V] (decV : ℕ → Option V) (j : Json) :
    Except String (RawStateHomotopy S V numRed) := do
  let st ← stateOfJson? decV (← j.getObjVal? "strands")
  let entries ← (← (← j.getObjVal? "entries").getArr?).toList.mapM entryOfJson?
  pure (RawStateHomotopy.ofCompact st entries)

/-- Read a raw polynomial: a list of monomials `[coeff, dots]`. -/
def rawPolyOfJson? (j : Json) : Except String (RawPoly S) := do
  (← j.getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [coeff, dots] => pure (← fromJson? coeff, ← natListOfJson? dots)
    | _ => throw "a monomial is [coeff, dots]"

/-- Read a raw element of the Koszul complex: a list of `[J, polynomial]`. -/
def rawKoszulVecOfJson? (j : Json) : Except String (RawKoszulVec S) := do
  (← j.getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [J, f] => pure (← natListOfJson? J, ← rawPolyOfJson? f)
    | _ => throw "a Koszul term is [J, polynomial]"

/-- Read the comparison with the Koszul complex of a state object: its fields `"strands"`,
`"entries"`, `"lift"` and `"proj"`. -/
def RawKoszulComparison.ofJson? [DecidableEq V] (decV : ℕ → Option V) (j : Json) :
    Except String (RawKoszulComparison S V numRed) := do
  let hom ← RawStateHomotopy.ofJson? decV j
  let lift ← (← (← j.getObjVal? "lift").getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [J, terms] =>
      let ts ← termsOfJson? terms
      pure (← natListOfJson? J,
        boundaryVec hom.state (ts.map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩))
    | _ => throw "a lift is [J, terms]"
  let proj ← (← (← j.getObjVal? "proj").getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [src, word, x] =>
      pure ((← src.getNat?, ← natListOfJson? word), ← rawKoszulVecOfJson? x)
    | _ => throw "a projection is [src, word, Koszul element]"
  pure { hom, lift, proj }

/-- The state objects of the given kind in a JSON file, read with `f`. A file or an object that
cannot be read gives no data. -/
def stateObjectsOfString {α : Type} (kind : String) (f : Json → Except String α)
    (s : String) : List α :=
  match (do
    let j ← Json.parse s
    let states ← (← j.getObjVal? "states").getArr?
    let sel := states.toList.filter fun o => (o.getObjVal? "kind" >>= Json.getStr?) == .ok kind
    sel.mapM f : Except String (List α)) with
  | .ok l => l
  | .error _ => []

/-- The vertex `i` of `Fin n`, for reading the vertex labels of the strands. -/
def finOfNat? (n i : ℕ) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none

/-- Read a raw generator: `k ≥ 0` is the crossing at `k`, and `-(p + 1)` is the dot at `p`. -/
def rawGenOfJson? (j : Json) : Except String RawGen := do
  let i : ℤ ← j.getInt?
  pure (if 0 ≤ i then .cross i.toNat else .dot (-i - 1).toNat)

/-- Read a raw element: a list of terms `[coeff, strands, gens]`. -/
def rawEltOfJson? (decV : ℕ → Option V) (j : Json) : Except String (RawElt S V numRed) := do
  (← j.getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [coeff, strands, gens] =>
      pure (← fromJson? coeff, ⟨← stateOfJson? decV strands,
        ← (← gens.getArr?).toList.mapM rawGenOfJson?⟩)
    | _ => throw "a term is [coeff, strands, gens]"

/-- The raw elements in the field `"factorizations"` of a JSON file. A file that cannot be read
gives no data. -/
def factorizationsOfString (decV : ℕ → Option V) (s : String) : List (RawElt S V numRed) :=
  match (do
    let j ← Json.parse s
    (← (← j.getObjVal? "factorizations").getArr?).toList.mapM (rawEltOfJson? decV) :
      Except String (List (RawElt S V numRed))) with
  | .ok l => l
  | .error _ => []

/-- Read a reduction of a state: a pair `[strands, elt]`. -/
def RawStateReduction.ofJson? (decV : ℕ → Option V) (j : Json) :
    Except String (RawStateReduction S V numRed) := do
  match (← j.getArr?).toList with
  | [strands, elt] => pure ⟨← stateOfJson? decV strands, ← rawEltOfJson? decV elt⟩
  | _ => throw "a reduction is [strands, elt]"

/-- The reductions in the field `"reductions"` of a JSON file. A file that cannot be read gives
no data. -/
def reductionsOfString (decV : ℕ → Option V) (s : String) :
    List (RawStateReduction S V numRed) :=
  match (do
    let j ← Json.parse s
    (← (← j.getObjVal? "reductions").getArr?).toList.mapM (RawStateReduction.ofJson? decV) :
      Except String (List (RawStateReduction S V numRed))) with
  | .ok l => l
  | .error _ => []

/-- The homotopies in a JSON file. -/
def homotopiesOfString [DecidableEq V] (decV : ℕ → Option V) (s : String) :
    List (RawStateHomotopy S V numRed) :=
  stateObjectsOfString "homotopy" (RawStateHomotopy.ofJson? decV) s

/-- The comparisons with the Koszul complex in a JSON file. -/
def koszulComparisonsOfString [DecidableEq V] (decV : ℕ → Option V) (s : String) :
    List (RawKoszulComparison S V numRed) :=
  stateObjectsOfString "comparison" (RawKoszulComparison.ofJson? decV) s

/-- The witnesses of exactness in a JSON file: its homotopies and its comparisons with the
Koszul complex. -/
def witnessesOfString [DecidableEq V] (decV : ℕ → Option V) (s : String) :
    List (RawStateWitness S V numRed) :=
  (homotopiesOfString decV s).map .homotopy ++ (koszulComparisonsOfString decV s).map .comparison

end KLRW.Certificate
