/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CupState
public import KLRW.Certificate.SolverCommand
public meta import Lean.Data.Json

/-! # The Lean text of a case

`KLRW.Certificate.ExportCase` is what the statement of a case needs. It is read from an export
(`ExportCase.ofString?`) or computed from the name of the case of a cup state
(`ExportCase.ofCupName?`), and `ExportCase.text?` and `ExportCase.computedText?` write the Lean text
that the commands of `KLRW/Certificate/CaseCommand.lean` suggest or run. That file describes the
conventions, and why the text has to be read: nothing checks it.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command

/-- What the statement of a case needs: read from an export (`ExportCase.ofString?`), or
computed from the name of the case of a cup state (`ExportCase.ofCupName?`). -/
structure ExportCase where
  /-- The name of the case, such as `A3_w2`. -/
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

/-- The first letter of the name of a case, such as `A3_w2`, and the number after it. A name with
other characters than letters, digits and `_` is an error. -/
def letterAndNumber? (name : String) : Except String (Char × ℕ) := do
  unless name.toList.all fun ch => ch.isAlphanum || ch == '_' do
    throw "the name of the case has other characters than letters, digits and _"
  match name.toList with
  | type :: rest =>
    match (String.ofList (rest.takeWhile Char.isDigit)).toNat? with
    | some rank => pure (type, rank)
    | none => throw s!"cannot read the type and the rank in the name {name} of the case"
  | [] => throw "the case has no name"

/-- The letter of the Dynkin type and the rank in the name of a case, such as `A3_w2`. A name
with other characters than letters, digits and `_` is an error, since the name is copied into the
suggested text. A rank that the commands do not treat is an error too: the rank is at least `1` and
at most `30`, at least `4` in type `D` (`KLRW.Certificate.dynkinD` is the Dynkin diagram from there
on), and `6`, `7` or `8` in type `E`. -/
def exportTypeAndRank? (name : String) : Except String (Char × ℕ) := do
  let (type, rank) ← letterAndNumber? name
  if rank = 0 then throw "the rank is 0: a Dynkin diagram has at least one vertex"
  unless rank ≤ 30 do throw s!"the rank {rank} is too large: at most 30"
  if type == 'D' && rank < 4 then throw s!"type D needs the rank 4 or more, not {rank}"
  if type == 'E' && (rank < 6 || 8 < rank) then
    throw s!"type E needs the rank 6, 7 or 8, not {rank}"
  return (type, rank)

/-- The strands of a state of an export, such as `"W2 V2 V1 V3 V2 W2"`, for a Dynkin diagram
with `rank` vertices. Unlike `exportStateOfString?`, which the checks evaluate, this keeps the
labels of the red strands. -/
def exportStrands? (rank : ℕ) (state : String) : Except String (List (Bool × ℕ)) :=
  ((state.splitOn " ").filter (· ≠ "")).mapM fun token => do
    let (red, label) ← match token.toList with
      | 'W' :: label => pure (true, label)
      | 'V' :: label => pure (false, label)
      | _ => throw s!"unknown strand {token}"
    match (String.ofList label).toNat? with
    | some (i + 1) => if i < rank then pure (red, i) else throw s!"the label of \
        the strand {token} is not a vertex of a diagram of rank {rank}"
    | _ => throw s!"unknown strand {token}"

/-- The coefficients of an element of an export, as strings. -/
def exportCoeffs? (element : Json) : Except String (Array String) := do
  (← element.getArr?).mapM fun term => do (← term.getObjVal? "coeff").getStr?

/-- Read from an export of `klrw_project` what the statement of its case needs. -/
def ExportCase.ofString? (text : String) : Except String ExportCase := do
  let j ← Json.parse text
  let (name, state) ← caseAndStateOfJson j
  let (type, rank) ← exportTypeAndRank? name
  let strands ← exportStrands? rank state
  let summands ← (← j.getObjVal? "summands").getArr?
  let idems ← summands.mapM fun s => do exportCoeffs? (← s.getObjVal? "idempotent")
  let components ← (← (← j.getObjVal? "differential").getArr?).mapM fun x => do
    exportCoeffs? (← x.getObjVal? "element")
  let integral := (idems ++ components).all fun cs => cs.all fun c => !c.toList.contains '/'
  return { name, type, rank, strands, integral }

/-- The name of a data folder, relative to the Lean file, is not empty and not absolute, and
does not leave the folder of the file through `..`: the commands of a case write there. -/
def checkFolder? (dir : String) : Except String Unit := do
  if dir.isEmpty then throw "the data folder has no name"
  if (System.FilePath.mk dir).isAbsolute || (System.FilePath.mk dir).components.contains ".."
  then throw s!"the data folder {dir} is not a folder next to the Lean file"

/-- The digits of a number as subscripts, for docstrings. -/
def subscriptDigits (n : ℕ) : String :=
  String.ofList ((toString n).toList.map fun d => Char.ofNat (d.toNat - '0'.toNat + 0x2080))

@[deprecated (since := "2026-12-28")]
alias ExportCase.subscript := subscriptDigits

/-- The items joined by `sep`, in lines of at most 100 characters, as far as the single items
allow: the first line starts with `first`, the other lines with `indent`, and a line that is
followed by another one ends with `sep` without its trailing spaces. Without items, the result
is `first`. -/
def wrapItems (first indent sep : String) (items : List String) : String :=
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

@[deprecated (since := "2026-12-28")]
alias ExportCase.wrap := wrapItems

namespace ExportCase

variable (c : ExportCase)

/-- The Lean term of the Dynkin diagram. -/
def diagram? : Except String String :=
  (·.1) <$> dynkinDiagram? c.type c.rank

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
  wrapItems "  blackStrands := " "    " " + " <|
    match c.blackCounts with
    | [] => ["0"]
    | counts => counts.map fun (i, k) =>
      if k = 1 then s!"simpleRoot _ {i}" else s!"{k} • simpleRoot _ {i}"

/-- The field of the labels of the red strands. -/
def redStrandsField : String :=
  wrapItems "  redStrands := ![" "    " ", " (c.redLabels.map fun i => s!"fundamentalWeight _ {i}")
    ++ "]"

/-- The Lean term of the state of the first summand: the red strands are numbered from the
left. -/
def stateTerm : String :=
  let step (acc : List String × ℕ) (s : Bool × ℕ) : List String × ℕ :=
    if s.1 then (acc.1 ++ [s!".red {acc.2}"], acc.2 + 1) else (acc.1 ++ [s!".black {s.2}"], acc.2)
  wrapItems "  [" "    " ", " (c.strands.foldl step ([], 0)).1 ++ "]"

/-- The docstring of the structure: the black strands and the red labels in words. Each item
of the list stays on one line. -/
def docstring : List String :=
  let black := c.blackCounts.map fun (i, k) =>
    (if k = 1 then "" else toString k) ++ "α" ++ subscriptDigits (i + 1)
  let red := c.redLabels.map fun i => s!"`ω{subscriptDigits (i + 1)}`"
  "/-- The KLRW structure of the case".splitOn " " ++ [s!"`{c.name}`:", "type"] ++
    [s!"`{c.type}{subscriptDigits c.rank}`,"] ++
    "black strands".splitOn " " ++
    [s!"`{if black.isEmpty then "0" else " + ".intercalate black}`,"] ++
    (if red.isEmpty then "no red strands.".splitOn " "
      else "red strands labeled".splitOn " " ++ [", ".intercalate red ++ "."]) ++ ["-/"]

/-- The Lean text of the case: the structure, the command `klrw_certificate` for the export
`file`, the first state, and the command `klrw_resolve` with the data folder `dir`, which lets
the solver use `jobs` processes if that is given, and names the solver `solver` if that is not
the solver of family witnesses. -/
def text? (file dir : String) (jobs : Option ℕ := none) (solver : Solver := .families) :
    Except String String := do
  checkFolder? dir
  let diagram ← c.diagram?
  let numRed := c.redLabels.length
  let structName := s!"structure{c.type}{c.rank}"
  let ring := if c.integral then "ℤ" else "ℚ"
  return "\n".intercalate [
    wrapItems "" "" " " c.docstring,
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
    wrapItems "" "  " " " <|
      [s!"klrw_resolve for check_cert at cupState in {repr dir}", s!"from {repr file}"] ++
      solver.clause.toList ++
      (jobs.map fun n => s!"using {n}").toList]

/-- The state of the first summand in the notation of the exports, such as
`W2 V2 V1 V3 V2 W2`. -/
def stateString : String :=
  " ".intercalate (c.strands.map fun s => s!"{if s.1 then "W" else "V"}{s.2 + 1}")

/-- Why `scripts/klrw_complex.py` computes the complex of the first state by its general
method, which is slow, if it does: its fast method treats the states in which every colour
occurs at most twice, with at most `250000` arrangements of the strands if a colour is repeated
and at most `2000000` if none is (the defaults of its option `--max-states`). This repeats the
first test of the script; the script can also turn to the general method later, when the fast
one stops. -/
def generalMethodReason? : Option String :=
  let counts := c.blackCounts.map (·.2)
  let total := c.strands.length
  let arrangements :=
    counts.foldl (· / ·.factorial) (total.factorial / (total - counts.sum).factorial)
  let limit := if counts.any (1 < ·) then 250000 else 2000000
  if counts.any (2 < ·) then some "a colour occurs three times or more"
  else if limit < arrangements then
    some s!"the strands have {arrangements} arrangements, more than {limit}"
  else none

/-- The Lean text of a case whose complex is computed here: the command `klrw_complex` for
the file `complex.json` of the folder `dir`, and then the text of `ExportCase.text?`. -/
def computedText? (dir : String) (jobs : Option ℕ := none) (solver : Solver := .families) :
    Except String String := do
  checkFolder? dir
  let file := (System.FilePath.mk dir / "complex.json").toString
  let complex := wrapItems "" "  " " "
    [s!"klrw_complex {repr file}", s!"for {repr c.name}", s!"at {repr c.stateString}"]
  return complex ++ "\n\n" ++ (← c.text? file dir jobs solver)

end ExportCase

/-- The case of the cup state of a minuscule fundamental weight, from its name: `D4_w1` is the
type `D₄` and the weight `ω₁`. Its complex is computed over `ℤ`. The ranks are those of
`exportTypeAndRank?`. -/
def ExportCase.ofCupName? (name : String) : Except String ExportCase := do
  let (type, rank) ← exportTypeAndRank? name
  let some k := (List.range rank).find? fun k => name == s!"{type}{rank}_w{k + 1}"
    | throw s!"the name of a case is like A3_w2 or D4_w1, with a vertex of the diagram, \
        not {name}"
  return { name, type, rank, strands := ← cupStrands? type rank k, integral := true }

end KLRW.Certificate
