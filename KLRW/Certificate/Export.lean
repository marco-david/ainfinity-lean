/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Json

/-! # Reading a complex exported by `klrw_project`

The complexes of this project come from the scripts of `klrw_project`, which export them as JSON
(for instance `data/kosz26_A3_w2.json`). This file reads such an export as a raw certificate
(`KLRW.Certificate.RawCertificate`), so that a Lean file can use the export itself, with
`include_str`, in place of a generated Lean file of data. The solver
`scripts/klrw_homotopy.py` reads the same export.

Nothing here is trusted or needs to be: the certificate that is read is checked by
`RawCertificate.check`, and all theorems are about the certificate that was read. An export that
cannot be read gives the empty certificate. The empty certificate passes
`RawCertificate.check`, so a user of `certificateOfExport` should also state how many summands
the certificate has, as the command `klrw_certificate` does (`cert_summands_length`); it is not
a resolution of anything (`KLRW.Certificate.checkDegreeZero` fails on it).

## Format of an export

An object with the fields `"summands"` and `"differential"`.

* A summand is an object with an identifier `"id"`, a type label `"type"`, the homological degree
  `"h"`, a state `"state"`, an element `"idempotent"` and, optionally, an integer `"offset"`,
  its grading shift. A state is a string such as
  `"W2 V2 V1 V3 V2 W2"`: `Wc` is a red strand (the red strands are numbered `0, 1, ...` from the
  left; the label `c` is not read), and `Vc` is a black strand of colour `c`, which is the
  vertex `c - 1`.
* A component of the differential is an object with the identifiers `"src"` and `"tgt"` of two
  summands and an element `"element"`.
* An element is a list of terms, each an object with `"right_state"`, `"word"`, `"dots"`,
  `"coeff"` and `"laurent"`. In the order of composition, a term is first its dots, at its left
  state, and then the crossings `word[0], word[1], ...`, where `k` crosses the positions `k`
  and `k + 1`, counted from `1`. The left state is the right state with the word undone. In
  `"dots"`, the key `x_c_n` with value `e` means `e` dots on the `n`-th strand of colour `c` from
  the left. The coefficient is a string that contains an integer or a fraction `p/q`.

The reader refuses an export in which a term of a component does not go from the state of its
source to the state of its target, or a term of an idempotent does not stay at the state of
its summand (`checkExportEltStates`), and one in which a component names an unknown summand.

The monomial `"laurent"` in the parameters is not read, so the certificate is the complex at
the parameters `r = t = u = 1`, where this monomial is `1`. The grading shift of a summand is
its field `"offset"`. The exports of `klrw_project` and the linear strand of
`scripts/klrw_complex.py` do not have this field: the shift is then computed from the state
(`stateOffset`), which is right for a summand `A g e_X` whose idempotent `g` is the product of
the divided-power idempotents of the runs of equal strands of `X`. The general method of that
script writes summands `A e_X` with the trivial idempotent, whose shift the state does not
determine, and gives the field. Either way the shifts are only data: `RawCertificate.check`
checks that every component is homogeneous for them.

Positions are counted from `0` in Lean, and the generators of a raw word are listed in the order
of `KLRW.strandGenSeq`: the head is applied last.
-/

public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

/- The vertex type and the coefficient ring live in `Type`, which is all that the data needs:
the readers run in `Except String`, at one universe. -/
variable {S V : Type} [FromJson S] [DecidableEq V] {numRed : ℕ}

/-- The vertex of a colour `c ≥ 1` of an export: `decV (c - 1)`. -/
def exportVertex? (decV : ℕ → Option V) (colour : String) : Option V :=
  colour.toNat? >>= fun c => if c = 0 then none else decV (c - 1)

/-- Read a state of an export, such as `"W2 V2 V1 V3 V2 W2"`: `Wc` is the next red strand from
the left, and `Vc` is the black strand labeled by the vertex `decV (c - 1)`. -/
def exportStateOfString? (decV : ℕ → Option V) (s : String) :
    Except String (List (StrandData V numRed)) := do
  let mut state := #[]
  let mut reds := 0
  for token in (s.splitOn " ").filter (· ≠ "") do
    match token.toList with
    | 'W' :: _ =>
      if h : reds < numRed then state := state.push (.red ⟨reds, h⟩)
      else throw s!"more than {numRed} red strands in {s}"
      reds := reds + 1
    | 'V' :: colour =>
      match exportVertex? decV (String.ofList colour) with
      | some v => state := state.push (.black v)
      | none => throw s!"unknown colour in the strand {token}"
    | _ => throw s!"unknown strand {token}"
  return state.toList

/-- The grading shift of a summand at a state, if the export does not give one: the sum, over
the maximal runs of `k` equal adjacent strands, of `k (k - 1) / 2`. Only black strands form runs
of more than one strand. -/
def stateOffset (state : List (StrandData V numRed)) : ℕ :=
  ((state.splitBy (· == ·)).map fun run => run.length * (run.length - 1) / 2).sum

/-- A coefficient of an export, the string of an integer or of a fraction `p/q`, as the JSON
value that `Lean.FromJson S` reads (`KLRW.Certificate.instFromJsonRat` for `ℚ`). -/
def exportCoeffJson? (s : String) : Except String Json :=
  match (s.splitOn "/").map String.toInt? with
  | [some p] => pure (toJson p)
  | [some p, some q] => pure (Json.arr #[toJson p, toJson q])
  | _ => throw s!"the coefficient {s} is not an integer or a fraction"

/-- The dots of a term of an export, as generators: the entry `x_c_n : e` is `e` dots on the
`n`-th black strand labeled by the vertex `decV (c - 1)` of the state. -/
def exportDotsOfJson? (decV : ℕ → Option V) (state : List (StrandData V numRed)) (j : Json) :
    Except String (List RawGen) := do
  let mut gens := []
  for (name, e) in (← j.getObj?).toArray do
    let [_, colour, index] := name.splitOn "_" | throw s!"unknown variable {name}"
    let some v := exportVertex? decV colour | throw s!"unknown colour in {name}"
    let positions := (List.range state.length).filter fun p => state[p]? = some (.black v)
    let some p := index.toNat? >>= fun n => if n = 0 then none else positions[n - 1]?
      | throw s!"no strand for {name}"
    gens := gens ++ List.replicate (← e.getNat?) (RawGen.dot p)
  return gens

/-- Read a term of an element of an export as a coefficient and the generators of a raw word,
in the order of `KLRW.strandGenSeq`: the crossings of `"word"`, the last one first, and then the
dots, which sit at the left state of the term. -/
def exportTermOfJson? (decV : ℕ → Option V) (j : Json) : Except String (S × List RawGen) := do
  let right : List (StrandData V numRed) ←
    exportStateOfString? decV (← (← j.getObjVal? "right_state").getStr?)
  let word ← (← (← j.getObjVal? "word").getArr?).toList.mapM fun k => do
    let k ← k.getNat?
    if k = 0 then throw "crossings are counted from 1" else pure (k - 1)
  let dots ← exportDotsOfJson? decV (word.foldr swapAdj right) (← j.getObjVal? "dots")
  let coeff ← fromJson? (← exportCoeffJson? (← (← j.getObjVal? "coeff").getStr?))
  return (coeff, (word.map RawGen.cross).reverse ++ dots.reverse)

/-- Read an element of an export: a list of terms. -/
def exportEltOfJson? (decV : ℕ → Option V) (j : Json) :
    Except String (List (S × List RawGen)) := do
  (← j.getArr?).toList.mapM (exportTermOfJson? (numRed := numRed) decV)

/-- Test that every term of an element of an export goes from the state `src` to the state
`tgt`: its field `"right_state"` is `tgt`, and `tgt` with the crossings of `"word"` undone is
`src`. The reader of a term uses `"right_state"` only to place the dots, so without this test
a file whose terms do not fit the states of its summands would be read as other elements. -/
def checkExportEltStates (decV : ℕ → Option V) (src tgt : List (StrandData V numRed))
    (j : Json) : Except String Unit := do
  for t in ← j.getArr? do
    let rightStr ← (← t.getObjVal? "right_state").getStr?
    let right : List (StrandData V numRed) ← exportStateOfString? decV rightStr
    unless right = tgt do
      throw s!"the right state {rightStr} of a term is not the state of its target"
    let word ← (← (← t.getObjVal? "word").getArr?).toList.mapM fun k => do
      let k ← k.getNat?
      if k = 0 then throw "crossings are counted from 1" else pure (k - 1)
    unless word.foldr swapAdj right = src do
      throw s!"a term with the right state {rightStr} does not start at the state of its source"

/-- Read an export of `klrw_project` as a raw certificate (see the module docstring for the
format), with an error message if it cannot be read, if a component names a summand that
does not exist, or if a term does not go between the states of its summands
(`checkExportEltStates`). -/
def certificateOfExport? (decV : ℕ → Option V) (s : String) :
    Except String (RawCertificate S V numRed) := do
  let j ← Json.parse s
  let summands ← (← j.getObjVal? "summands").getArr?
  let ids ← summands.toList.mapM fun x => do (← x.getObjVal? "id").getInt?
  let summandData ← summands.toList.mapM fun x => do
    let state : List (StrandData V numRed) ←
      exportStateOfString? decV (← (← x.getObjVal? "state").getStr?)
    let idemJson ← x.getObjVal? "idempotent"
    checkExportEltStates decV state state idemJson
    let idem ← exportEltOfJson? (numRed := numRed) decV idemJson
    let offset ← match x.getObjVal? "offset" with
      | .ok offset => offset.getInt?
      | .error _ => pure (stateOffset state : ℤ)
    pure (state, ← (← x.getObjVal? "h").getNat?, offset,
      ← (← x.getObjVal? "type").getNat?, idem)
  let states := (summandData.map (·.1)).toArray
  let componentData ← (← (← j.getObjVal? "differential").getArr?).toList.mapM fun x => do
    let src ← (← x.getObjVal? "src").getInt?
    let tgt ← (← x.getObjVal? "tgt").getInt?
    let some a := ids.idxOf? src | throw s!"there is no summand with the id {src}"
    let some b := ids.idxOf? tgt | throw s!"there is no summand with the id {tgt}"
    let eltJson ← x.getObjVal? "element"
    checkExportEltStates decV (states[a]?.getD []) (states[b]?.getD []) eltJson
    pure (a, b, ← exportEltOfJson? (numRed := numRed) decV eltJson)
  return RawCertificate.ofCompact id summandData componentData

/-- The raw certificate of an export of `klrw_project`. An export that cannot be read gives the
empty certificate. -/
def certificateOfExport (decV : ℕ → Option V) (s : String) : RawCertificate S V numRed :=
  (certificateOfExport? decV s).toOption.getD ⟨[], []⟩

end KLRW.Certificate
