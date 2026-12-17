/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public meta import Lean.Meta.Tactic.TryThis

/-! # Writing the statement of a case from an export

The commands of `KLRW/Certificate/Command.lean` prove that the complex of an export (of
`klrw_project`, or of the command `klrw_complex`) is a projective resolution, for a KLRW
structure and a first state that the Lean file states. This file has the command that writes
these statements:

```
klrw_case? "../../data/kosz26_A3_w2.json" in "Sl4Omega2"
```

reads the name of the case (`A3_w2`), the state of the first summand and the coefficients of
the export, and suggests ("Try this") the Lean text of the case: the definition of the KLRW
structure, the command `klrw_certificate`, the definition of the first state, and the command
`klrw_resolve` with the data folder `Sl4Omega2`.

The command proves nothing and declares nothing. The suggested text is the statement of the
theorems that the other commands prove, and the export is not trusted: read the suggested
structure before accepting it. With a wrong structure the check of `klrw_certificate` is likely
to fail, but it need not: the labels of the red strands and the Dynkin diagram enter the check
only through the relations. If the checks pass, the theorems are about the suggested structure,
whatever the export meant. The name of the case goes into a docstring, so it may only have
letters, digits and `_`.

The Dynkin diagram is read off the name of the case: `An` is `SimpleGraph.pathGraph n` and `Dn`
is `KLRW.Certificate.dynkinD n`; the colour `c` of the export is the vertex `c - 1`. The ring is
`ℤ` if all coefficients of the export are integers, and `ℚ` otherwise.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command

/-- What the statement of a case needs from an export of `klrw_project`. -/
structure ExportCase where
  /-- The name of the case in the export, such as `A3_w2`. -/
  name : String
  /-- The letter of the Dynkin type. -/
  type : Char
  /-- The rank: the number of vertices of the Dynkin diagram. -/
  rank : ℕ
  /-- The strands of the state of the first summand, from the left: a red strand labeled by the
  fundamental weight of the vertex `i` is `(true, i)`, and a black strand labeled by the
  vertex `i` is `(false, i)`. -/
  strands : List (Bool × ℕ)
  /-- Whether all coefficients of the export are integers. -/
  integral : Bool

/-- The letter of the Dynkin type and the rank in the name of a case, such as `A3_w2`. A name
with other characters than letters, digits and `_` is rejected: the name is copied into the
suggested text. -/
def exportTypeAndRank? (name : String) : Except String (Char × ℕ) := do
  unless name.toList.all fun ch => ch.isAlphanum || ch == '_' do
    throw "the name of the case has other characters than letters, digits and _"
  match name.toList with
  | type :: rest =>
    match (String.ofList (rest.takeWhile Char.isDigit)).toNat? with
    | some rank => pure (type, rank)
    | none => throw s!"cannot read the type and the rank in the name {name} of the case"
  | [] => throw "the case has no name"

/-- The strands of a state of an export, such as `"W2 V2 V1 V3 V2 W2"`, for a Dynkin diagram
with `rank` vertices. -/
def exportStrands? (rank : ℕ) (state : String) : Except String (List (Bool × ℕ)) :=
  ((state.splitOn " ").filter (· ≠ "")).mapM fun token => do
    let (red, label) ← match token.toList with
      | 'W' :: label => pure (true, label)
      | 'V' :: label => pure (false, label)
      | _ => throw s!"unknown strand {token}"
    match (String.ofList label).toNat? with
    | some (i + 1) => if i < rank then pure (red, i) else throw s!"the strand {token} is not \
        a vertex of a diagram of rank {rank}"
    | _ => throw s!"unknown strand {token}"

/-- The coefficients of an element of an export, as strings. -/
def exportCoeffs? (element : Json) : Except String (Array String) := do
  (← element.getArr?).mapM fun term => do (← term.getObjVal? "coeff").getStr?

/-- Read from an export of `klrw_project` what the statement of its case needs. -/
def ExportCase.ofString? (text : String) : Except String ExportCase := do
  let j ← Json.parse text
  let name ← (← j.getObjVal? "case").getStr?
  let (type, rank) ← exportTypeAndRank? name
  let summands ← (← j.getObjVal? "summands").getArr?
  let some first := summands[0]? | throw "the export has no summands"
  let strands ← exportStrands? rank (← (← first.getObjVal? "state").getStr?)
  let idems ← summands.mapM fun s => do exportCoeffs? (← s.getObjVal? "idempotent")
  let components ← (← (← j.getObjVal? "differential").getArr?).mapM fun x => do
    exportCoeffs? (← x.getObjVal? "element")
  let integral := (idems ++ components).all fun cs => cs.all fun c => !c.toList.contains '/'
  return { name, type, rank, strands, integral }

namespace ExportCase

variable (c : ExportCase)

/-- The digits of a number as subscripts, for docstrings. -/
def subscript (n : ℕ) : String :=
  String.ofList ((toString n).toList.map fun d => Char.ofNat (d.toNat - '0'.toNat + 0x2080))

/-- The items joined by `sep`, in lines of at most 100 characters: the first line starts with
`first`, the other lines with `indent`, and a line that is followed by another one ends with
`sep` without its trailing spaces. Without items, the result is `first`. -/
def wrap (first indent sep : String) (items : List String) : String :=
  let fits (start : String) (line : List String) : Bool :=
    (start ++ sep.intercalate line ++ sep).length ≤ 100
  let step (lines : Array (List String)) (item : String) : Array (List String) :=
    match lines.back? with
    | some line =>
      if fits (if lines.size = 1 then first else indent) (line ++ [item]) then
        lines.pop.push (line ++ [item])
      else lines.push [item]
    | none => #[[item]]
  let lines := (items.foldl step #[]).toList.zipIdx.map fun (line, k) =>
    (if k = 0 then first else indent) ++ sep.intercalate line
  let lineEnd := String.ofList (sep.toList.reverse.dropWhile (· == ' ')).reverse ++ "\n"
  if lines.isEmpty then first else lineEnd.intercalate lines

/-- The Lean term of the Dynkin diagram. -/
def diagram? : Except String String :=
  match c.type with
  | 'A' => pure s!"SimpleGraph.pathGraph {c.rank}"
  | 'D' => pure s!"KLRW.Certificate.dynkinD {c.rank}"
  | type => throw s!"type {type}: only the types A and D have a Dynkin diagram here"

/-- The number of black strands labeled by each vertex that has one. -/
def blackCounts : List (ℕ × ℕ) :=
  (List.range c.rank).filterMap fun i =>
    match c.strands.count (false, i) with
    | 0 => none
    | k => some (i, k)

/-- The vertices of the labels of the red strands, from the left. -/
def redLabels : List ℕ :=
  c.strands.filterMap fun s => if s.1 then some s.2 else none

/-- The field of the sum of the simple roots of the black strands. -/
def blackStrandsField : String :=
  wrap "  blackStrands := " "    " " + " <|
    match c.blackCounts with
    | [] => ["0"]
    | counts => counts.map fun (i, k) =>
      if k = 1 then s!"simpleRoot _ {i}" else s!"{k} • simpleRoot _ {i}"

/-- The field of the labels of the red strands. -/
def redStrandsField : String :=
  wrap "  redStrands := ![" "    " ", " (c.redLabels.map fun i => s!"fundamentalWeight _ {i}")
    ++ "]"

/-- The Lean term of the state of the first summand: the red strands are numbered from the
left. -/
def stateTerm : String :=
  let step (acc : List String × ℕ) (s : Bool × ℕ) : List String × ℕ :=
    if s.1 then (acc.1 ++ [s!".red {acc.2}"], acc.2 + 1) else (acc.1 ++ [s!".black {s.2}"], acc.2)
  wrap "  [" "    " ", " (c.strands.foldl step ([], 0)).1 ++ "]"

/-- The docstring of the structure: the black strands and the red labels in words. Each item
of the list stays on one line. -/
def docstring : List String :=
  let black := c.blackCounts.map fun (i, k) =>
    (if k = 1 then "" else toString k) ++ "α" ++ subscript (i + 1)
  let red := c.redLabels.map fun i => s!"`ω{subscript (i + 1)}`"
  "/-- The KLRW structure of the case".splitOn " " ++ [s!"`{c.name}`:", "type"] ++
    [s!"`{c.type}{subscript c.rank}`,"] ++
    "black strands".splitOn " " ++
    [s!"`{if black.isEmpty then "0" else " + ".intercalate black}`,"] ++
    (if red.isEmpty then "no red strands.".splitOn " "
      else "red strands labeled".splitOn " " ++ [", ".intercalate red ++ "."]) ++ ["-/"]

/-- The Lean text of the case: the structure, the command `klrw_certificate` for the export
`file`, the first state, and the command `klrw_resolve` with the data folder `dir`. -/
def text? (file dir : String) : Except String String := do
  let diagram ← c.diagram?
  let numRed := c.redLabels.length
  let structName := s!"structure{c.type}{c.rank}"
  let ring := if c.integral then "ℤ" else "ℚ"
  return "\n".intercalate [
    wrap "" "" " " c.docstring,
    s!"def {structName} : KLRWStructure ({diagram}) {numRed} where",
    c.blackStrandsField,
    c.redStrandsField,
    "",
    s!"klrw_certificate {repr file} for {structName}",
    s!"  with KLRWParams.one {ring} ({diagram})",
    "",
    "/-- The state of the first summand of the complex. -/",
    s!"def cupState : List (StrandData (Fin {c.rank}) {numRed}) :=",
    c.stateTerm,
    "",
    s!"klrw_resolve for check_cert at cupState in {repr dir} from {repr file}"]

end ExportCase

/-- `klrw_case? "export.json" in "Dir"` suggests the Lean text of the case of the export
`export.json`, of `klrw_project` or of the command `klrw_complex` (the file name is relative to
the Lean file): the definition of the KLRW structure, the command `klrw_certificate`, the
definition `cupState` of the state of the first summand, and the command `klrw_resolve` with
the data folder `Dir`.

The command declares nothing. The suggested structure is read off the export, which is not
trusted, and it is the statement of the theorems of the other commands: read it before
accepting it. The text is meant for a namespace under `KLRW.Certificate`, in a file that imports
`KLRW.Certificate.Command` and the file of the Dynkin diagram (`KLRW.Certificate.TypeA` or
`KLRW.Certificate.TypeD`), each with `public import` and with `meta import`. The command
`klrw_resolve` of the text starts the solver when the data folder has no data, which takes
minutes for 6 strands and hours for 8. -/
elab (name := klrwCase) "klrw_case? " file:str " in " dir:str : command => do
  let case ← ofReadResult file.getString (ExportCase.ofString? (← readDataFile file.getString))
  let text ← ofReadResult file.getString (case.text? file.getString dir.getString)
  liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion (← getRef) (text : String)
    (footer := "\n\nThis is the statement, as read off the export: check that it is the case \
      you mean. Its last command starts the solver if the data folder has no data.")

end KLRW.Certificate
