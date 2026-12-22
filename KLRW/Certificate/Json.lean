/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Family
public import KLRW.Certificate.Rigidity
public import KLRW.Certificate.StateReduction
public import Lean.Data.Json

/-! # Reading witnesses of exactness from JSON

The witnesses of exactness at the states (`KLRW.Certificate.RawStateWitness`: a contracting
homotopy, a contracting homotopy modulo the dots or a comparison with the Koszul complex), the
witnesses for families of states (`KLRW.Certificate.RawFamilyWitness`), the reductions of the
other states (`KLRW.Certificate.RawStateReduction`) and the factorizations through violated
states (`KLRW.Certificate.isViolatedElt`) are computed outside Lean, by
`scripts/klrw_homotopy.py`, and written as JSON. This file reads them. The reader is not trusted
and nothing is proved about it: the data it returns is checked by
`KLRW.Certificate.checkStateWitness`, `KLRW.Certificate.checkFamilyWitness`,
`KLRW.Certificate.checkStateReductionChain` and `KLRW.Certificate.checkDegreeZero`, and the
states of the data that was read have to cover all states. Each reader has a form that returns an
error message (`witnessesOfString?`) and a total form (`witnessesOfString`), in which data that
cannot be read gives the empty list, which fails these checks. The commands of
`KLRW/Certificate/Command.lean` report a file that is not JSON, or lacks the list of its data,
before they use the total form.

## Format of the witnesses

A file is an object with a field `"states"`, a list of objects with the fields

* `"strands"`: the state, a list of integers: `i ≥ 0` for a black strand labeled by the vertex
  number `i`, and `-(m + 1)` for the red strand `m`;
* `"kind"`: `"homotopy"`, `"homotopy_mod_dots"` or `"comparison"`;
* `"entries"`: a list of `[src, word, image, boundary]`, one for each basis element, where
  `image` and `boundary` are lists of terms `[tgt, coeff, dots, word]` in the basis; for a
  homotopy modulo the dots (`KLRW/Certificate/HomotopyModDots.lean`), the terms are
  `[tgt, coeff, word]`, without dots, and an entry may be `[src, word, image]`: if one is, the
  boundaries of the state are not read but computed by the check
  (`checkStateHomotopyModDotsAuto`);
* for a comparison, `"lift"`: a list of `[J, terms]`, and `"proj"`: a list of
  `[src, word, [[J, [[coeff, dots], ...]], ...]]`.

Coefficients are read with `Lean.FromJson S` for the coefficient ring `S`, which is determined by
the expected type: for `ℤ`, a JSON integer (`Lean.Json.getInt?`). For `ℚ`, the scoped instance
`KLRW.Certificate.instFromJsonRat` reads a JSON integer `n` or a pair `[p, q]` of integers with
`q > 0`, meaning `p / q`.

## Format of the family witnesses

A file is an object with a field `"families"`, a list of objects with the fields `"kind"`
(`"family"`), `"blocks"` (the sizes of the blocks), `"strands"` (one state of the family, as
above) and `"entries"`: a list of `[src, word, image, boundary]`, one for each generator
(`KLRW.Certificate.RawFamilyEntry`), where `image` is a list of terms `[tgt, coeff, dots, word]`
in the basis, as for a homotopy, and `boundary` a list of terms
`[tgt, coeff, dots, block, shuffle]` (`KLRW.Certificate.RawFamilyTerm`).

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

## Format of the witnesses of rigidity

A file is an object with the fields `"scalar"`, a coefficient, and `"sigma"` and `"tau"`, two
tables (`KLRW.Certificate.RawRigidityWitness`). A table is a list of objects with the fields
`"src"` and `"tgt"`, the indices of two summands, `"gens"`, the generators of a word of the
basis as in a raw element, and `"value"`, a matrix: a list of objects with the fields `"src"`,
`"tgt"` and `"elt"`, a raw element in the format of the factorizations.
-/

public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

/- The vertex type and the coefficient ring live in `Type`, which is all that the data needs:
the readers run in `Except String`, at one universe. -/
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
    pure (← tgt.getNat?, ← fromJson? coeff, ← fromJson? dots, ← fromJson? word)
  | _ => throw "a term is [tgt, coeff, dots, word]"

/-- Read a list of terms of an expansion in the basis. -/
def termsOfJson? (j : Json) : Except String (List (ℕ × S × List ℕ × List ℕ)) := do
  (← j.getArr?).toList.mapM termOfJson?

/-- Read an entry `[src, word, image, boundary]` of a homotopy. -/
def entryOfJson? (j : Json) : Except String
    (ℕ × List ℕ × List (ℕ × S × List ℕ × List ℕ) × List (ℕ × S × List ℕ × List ℕ)) := do
  match (← j.getArr?).toList with
  | [src, word, image, boundary] =>
    pure (← src.getNat?, ← fromJson? word, ← termsOfJson? image, ← termsOfJson? boundary)
  | _ => throw "an entry is [src, word, image, boundary]"

/-- Read the homotopy of a state object: its fields `"strands"` and `"entries"`. -/
def RawStateHomotopy.ofJson? [DecidableEq V] (decV : ℕ → Option V) (j : Json) :
    Except String (RawStateHomotopy S V numRed) := do
  let st ← stateOfJson? decV (← j.getObjVal? "strands")
  let entries ← (← (← j.getObjVal? "entries").getArr?).toList.mapM entryOfJson?
  pure (RawStateHomotopy.ofCompact st entries)

/-- Read a term `[tgt, coeff, word]` of an expansion modulo the dots, without dots. -/
def termModDotsOfJson? (j : Json) : Except String (ℕ × S × List ℕ) := do
  match (← j.getArr?).toList with
  | [tgt, coeff, word] => pure (← tgt.getNat?, ← fromJson? coeff, ← fromJson? word)
  | _ => throw "a term modulo the dots is [tgt, coeff, word]"

/-- Read a list of terms of an expansion modulo the dots. -/
def termsModDotsOfJson? (j : Json) : Except String (List (ℕ × S × List ℕ)) := do
  (← j.getArr?).toList.mapM termModDotsOfJson?

/-- Read an entry `[src, word, image, boundary]` or `[src, word, image]` of a homotopy modulo
the dots, with an empty boundary in the second case, and whether it has a boundary. -/
def entryModDotsOfJson? (j : Json) : Except String
    ((ℕ × List ℕ × List (ℕ × S × List ℕ) × List (ℕ × S × List ℕ)) × Bool) := do
  match (← j.getArr?).toList with
  | [src, word, image, boundary] =>
    pure ((← src.getNat?, ← fromJson? word, ← termsModDotsOfJson? image,
      ← termsModDotsOfJson? boundary), true)
  | [src, word, image] =>
    pure ((← src.getNat?, ← fromJson? word, ← termsModDotsOfJson? image, []), false)
  | _ => throw "an entry modulo the dots is [src, word, image, boundary] or [src, word, image]"

/-- Read the homotopy modulo the dots of a state object: its fields `"strands"` and
`"entries"`, and whether its boundaries are to be computed: whether an entry has no
boundary. -/
def RawStateHomotopy.ofJsonModDots? [DecidableEq V] (decV : ℕ → Option V) (j : Json) :
    Except String (RawStateHomotopy S V numRed × Bool) := do
  let st ← stateOfJson? decV (← j.getObjVal? "strands")
  let entries ← (← (← j.getObjVal? "entries").getArr?).toList.mapM entryModDotsOfJson?
  pure (RawStateHomotopy.ofCompactModDots st (entries.map (·.1)), entries.any (!·.2))

/-- Read the comparison with the Koszul complex of a state object: its fields `"strands"`,
`"entries"`, `"lift"` and `"proj"`. An element of the Koszul complex (`RawKoszulVec`) is a list
of pairs `[J, polynomial]`, and a polynomial (`RawPoly`) is a list of monomials
`[coeff, dots]`: these are read by the instances of `Lean.FromJson` for lists and pairs. -/
def RawKoszulComparison.ofJson? [DecidableEq V] (decV : ℕ → Option V) (j : Json) :
    Except String (RawKoszulComparison S V numRed) := do
  let hom ← RawStateHomotopy.ofJson? decV j
  let lift ← (← (← j.getObjVal? "lift").getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [J, terms] =>
      let ts ← termsOfJson? terms
      pure (← fromJson? J,
        boundaryVec hom.state (ts.map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩))
    | _ => throw "a lift is [J, terms]"
  let proj ← (← (← j.getObjVal? "proj").getArr?).toList.mapM fun t => do
    match (← t.getArr?).toList with
    | [src, word, x] =>
      pure ((← src.getNat?, ← fromJson? word), ← fromJson? x)
    | _ => throw "a projection is [src, word, Koszul element]"
  pure { hom, lift, proj }

/-- Read a witness of exactness: a state object, a contracting homotopy, a contracting homotopy
modulo the dots or a comparison with the Koszul complex according to its field `"kind"`. -/
def RawStateWitness.ofJson? [DecidableEq V] (decV : ℕ → Option V) (j : Json) :
    Except String (RawStateWitness S V numRed) := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "homotopy" => .homotopy <$> RawStateHomotopy.ofJson? decV j
  | "homotopy_mod_dots" => do
    let (hom, computeBoundaries) ← RawStateHomotopy.ofJsonModDots? decV j
    pure (.homotopyModDots hom computeBoundaries)
  | "comparison" => .comparison <$> RawKoszulComparison.ofJson? decV j
  | kind => throw s!"unknown kind of witness: {kind}"

/-- The witnesses of exactness in the field `"states"` of a JSON file, in the order of the
file, or an error message. -/
def witnessesOfString? [DecidableEq V] (decV : ℕ → Option V) (s : String) :
    Except String (List (RawStateWitness S V numRed)) := do
  (← (← (← Json.parse s).getObjVal? "states").getArr?).toList.mapM (RawStateWitness.ofJson? decV)

/-- The witnesses of exactness in a JSON file, in the order of the file. A file that cannot be
read gives no data. -/
def witnessesOfString [DecidableEq V] (decV : ℕ → Option V) (s : String) :
    List (RawStateWitness S V numRed) :=
  (witnessesOfString? decV s).toOption.getD []

/-- Read a term `[tgt, coeff, dots, block, shuffle]` of the boundary of a generator of a family
witness. -/
def familyTermOfJson? (j : Json) : Except String (RawFamilyTerm S) := do
  match (← j.getArr?).toList with
  | [tgt, coeff, dots, block, shuffle] =>
    pure ⟨← tgt.getNat?, ← fromJson? coeff, ← fromJson? dots, ← fromJson? block,
      ← fromJson? shuffle⟩
  | _ => throw "a term of a family boundary is [tgt, coeff, dots, block, shuffle]"

/-- Read an entry `[src, word, image, boundary]` of a family witness. -/
def familyEntryOfJson? (j : Json) : Except String (RawFamilyEntry S V numRed) := do
  match (← j.getArr?).toList with
  | [src, word, image, boundary] =>
    let image ← termsOfJson? (S := S) image
    pure { src := ← src.getNat?, word := ← fromJson? word
           image := image.map fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
           boundary := ← (← boundary.getArr?).toList.mapM familyTermOfJson? }
  | _ => throw "an entry of a family witness is [src, word, image, boundary]"

/-- Read a family witness: an object with the fields `"kind"` (`"family"`), `"blocks"`,
`"strands"` and `"entries"`. -/
def RawFamilyWitness.ofJson? (decV : ℕ → Option V) (j : Json) :
    Except String (RawFamilyWitness S V numRed) := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "family" =>
    pure { blocks := ← fromJson? (← j.getObjVal? "blocks")
           state := ← stateOfJson? decV (← j.getObjVal? "strands")
           entries := ← (← (← j.getObjVal? "entries").getArr?).toList.mapM familyEntryOfJson? }
  | kind => throw s!"a family witness has the kind \"family\", not {kind}"

/-- The family witnesses in the field `"families"` of a JSON file, in the order of the file, or
an error message. -/
def familiesOfString? (decV : ℕ → Option V) (s : String) :
    Except String (List (RawFamilyWitness S V numRed)) := do
  (← (← (← Json.parse s).getObjVal? "families").getArr?).toList.mapM
    (RawFamilyWitness.ofJson? decV)

/-- The family witnesses in the field `"families"` of a JSON file, in the order of the file. A
file that cannot be read gives no data. -/
def familiesOfString (decV : ℕ → Option V) (s : String) : List (RawFamilyWitness S V numRed) :=
  (familiesOfString? decV s).toOption.getD []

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

/-- The raw elements in the field `"factorizations"` of a JSON file, or an error message. -/
def factorizationsOfString? (decV : ℕ → Option V) (s : String) :
    Except String (List (RawElt S V numRed)) := do
  (← (← (← Json.parse s).getObjVal? "factorizations").getArr?).toList.mapM (rawEltOfJson? decV)

/-- The raw elements in the field `"factorizations"` of a JSON file. A file that cannot be read
gives no data. -/
def factorizationsOfString (decV : ℕ → Option V) (s : String) : List (RawElt S V numRed) :=
  (factorizationsOfString? decV s).toOption.getD []

/-- Read a reduction of a state: a pair `[strands, elt]`. -/
def RawStateReduction.ofJson? (decV : ℕ → Option V) (j : Json) :
    Except String (RawStateReduction S V numRed) := do
  match (← j.getArr?).toList with
  | [strands, elt] => pure ⟨← stateOfJson? decV strands, ← rawEltOfJson? decV elt⟩
  | _ => throw "a reduction is [strands, elt]"

/-- The reductions in the field `"reductions"` of a JSON file, or an error message. -/
def reductionsOfString? (decV : ℕ → Option V) (s : String) :
    Except String (List (RawStateReduction S V numRed)) := do
  (← (← (← Json.parse s).getObjVal? "reductions").getArr?).toList.mapM
    (RawStateReduction.ofJson? decV)

/-- The reductions in the field `"reductions"` of a JSON file. A file that cannot be read gives
no data. -/
def reductionsOfString (decV : ℕ → Option V) (s : String) :
    List (RawStateReduction S V numRed) :=
  (reductionsOfString? decV s).toOption.getD []

/-- Read a raw matrix: a list of objects with the fields `"src"`, `"tgt"` and `"elt"`. -/
def rawMatrixOfJson? (decV : ℕ → Option V) (j : Json) : Except String (RawMatrix S V numRed) := do
  (← j.getArr?).toList.mapM fun c => do
    pure ⟨← (← c.getObjVal? "src").getNat?, ← (← c.getObjVal? "tgt").getNat?,
      ← rawEltOfJson? decV (← c.getObjVal? "elt")⟩

/-- Read an entry of a table of a witness of rigidity: an object with the fields `"src"`,
`"tgt"`, `"gens"` and `"value"`. -/
def RawTableEntry.ofJson? (decV : ℕ → Option V) (j : Json) :
    Except String (RawTableEntry S V numRed) := do
  pure ⟨← (← j.getObjVal? "src").getNat?, ← (← j.getObjVal? "tgt").getNat?,
    ← (← (← j.getObjVal? "gens").getArr?).toList.mapM rawGenOfJson?,
    ← rawMatrixOfJson? decV (← j.getObjVal? "value")⟩

/-- The witness of rigidity of a JSON file, with the fields `"scalar"`, `"sigma"` and `"tau"`,
or an error message. -/
def rigidityWitnessOfString? (decV : ℕ → Option V) (s : String) :
    Except String (RawRigidityWitness S V numRed) := do
  let j ← Json.parse s
  let table (key : String) : Except String (List (RawTableEntry S V numRed)) := do
    (← (← j.getObjVal? key).getArr?).toList.mapM (RawTableEntry.ofJson? decV)
  pure ⟨← fromJson? (← j.getObjVal? "scalar"), ← table "sigma", ← table "tau"⟩

/-- The witness of rigidity of a JSON file. A file that cannot be read gives the witness with
the scalar `0` and empty tables, which does not pass `checkRigidity`. -/
def rigidityWitnessOfString [Zero S] (decV : ℕ → Option V) (s : String) :
    RawRigidityWitness S V numRed :=
  (rigidityWitnessOfString? decV s).toOption.getD ⟨0, [], []⟩

end KLRW.Certificate
