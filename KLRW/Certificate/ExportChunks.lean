/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Export

/-! # Reading the chunks of a complex

A complex can be stored in several files: one with the summands, and one for every chunk of the
components (`KLRW/Certificate/Chunks.lean`). This file reads such a file of components. The file of
the summands is an export with an empty list of components, which
`KLRW.Certificate.certificateOfExport` reads.

As in `KLRW/Certificate/Export.lean`, nothing here is trusted: the theorems are about the components
that were read. A file that cannot be read gives no components.

## Format of a chunk

An object with the field `"differential"`, a list of components as in
`KLRW/Certificate/Export.lean`. The fields `"src"` and `"tgt"` are the indices of the summands in
the complex, counted from `0`, not identifiers. The state of the source is not looked up in the
summands. It is computed from the first term of a component, as the right state with the word
undone.
Consecutive components with the same source share this state, so a file should list the components
with the same source together.
-/

public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

variable {S V : Type} [FromJson S] [DecidableEq V] {numRed : ℕ}

/-- The left state of an element of an export: the right state of its first term, with the word of
this term undone. For the empty element it is the empty state, which is not used. -/
def exportLeftStateOfJson? (decV : ℕ → Option V) (j : Json) :
    Except String (List (StrandData V numRed)) := do
  let some term := (← j.getArr?)[0]? | return []
  let right ← exportStateOfString? decV (← (← term.getObjVal? "right_state").getStr?)
  let word ← (← (← term.getObjVal? "word").getArr?).toList.mapM (·.getNat?)
  return word.foldr (fun k st => swapAdj (k - 1) st) right

/-- Read a chunk of components (see the module docstring for the format), with an error message if
it cannot be read. -/
def componentsOfExport? (decV : ℕ → Option V) (s : String) :
    Except String (List (RawComponent S V numRed)) := do
  let mut components := #[]
  let mut last : Option (ℕ × List (StrandData V numRed)) := none
  for x in ← (← (← Json.parse s).getObjVal? "differential").getArr? do
    let src ← (← x.getObjVal? "src").getNat?
    let tgt ← (← x.getObjVal? "tgt").getNat?
    let element ← x.getObjVal? "element"
    let state ← match last with
      | some (a, state) => if a = src then pure state else exportLeftStateOfJson? decV element
      | none => exportLeftStateOfJson? decV element
    last := if state.isEmpty then none else some (src, state)
    let terms ← exportEltOfJson? (numRed := numRed) decV element
    components := components.push ⟨src, tgt, rawEltOfTerms id state terms⟩
  return components.toList

/-- The components of a chunk. A file that cannot be read gives no components. Not specialized, so
that the modules of the data do not compile the reader again. -/
@[nospecialize]
def componentsOfExport (decV : ℕ → Option V) (s : String) : List (RawComponent S V numRed) :=
  (componentsOfExport? decV s).toOption.getD []

end KLRW.Certificate
