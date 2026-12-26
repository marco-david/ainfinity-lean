/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public meta import KLRW.Certificate.TypeA
public meta import KLRW.Certificate.TypeD
public meta import KLRW.Certificate.TypeE
public meta import Lean.Meta.Tactic.TryThis

/-! # Writing the statement of a case, from an export or from the type and the weight

The commands of `KLRW/Certificate/Command.lean` prove theorems about a KLRW structure and a first
state that the Lean file states. The commands of this file write these statements:

* `klrw_case? "export.json" in "Dir"` suggests the text of the case of an export;
* `klrw_cup_case? "D4_w1" in "Dir"` suggests the text of the case of a minuscule fundamental
  weight, whose complex is computed by `klrw_complex`;
* `klrw_cup_case "D4_w1" in "Dir"` runs this text. `with modules` is for large cases.

`docs/commands.md` has examples of all three.

**The structure and the first state are not checked.** They are the statement of the theorems,
and they come from the export or from the code of this file. If the checks pass, the theorems
are about the structure that was written, whatever the export meant. So read the suggested text,
or state the structure and the state after `klrw_cup_case` (as `Sl2Omega1.lean` does).

## Conventions

The name of a case is a type, a rank and a weight: `D4_w1`. It goes into a docstring, so it may
only have letters, digits and `_`. The diagram of `An` is `SimpleGraph.pathGraph n`, that of `Dn`
is `KLRW.Certificate.dynkinD n` and that of `En` is `KLRW.Certificate.dynkinE n`. The colour `c`
of an export is the vertex `c - 1`. The ring is `ℤ` if all coefficients of the export are
integers, and `ℚ` otherwise.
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

/-- The Dynkin diagrams that the commands know, by the letter of the type and the rank: the
Lean term of the diagram, and its adjacency on the vertices `0, …, rank - 1`, evaluated from
that diagram (`SimpleGraph.pathGraph` for `A`, `KLRW.Certificate.dynkinD` for `D`,
`KLRW.Certificate.dynkinE` for `E`). -/
def dynkinDiagram? (type : Char) (rank : ℕ) : Except String (String × (ℕ → ℕ → Bool)) :=
  match type with
  | 'A' => pure (s!"SimpleGraph.pathGraph {rank}", fun i j =>
      if h : i < rank ∧ j < rank then (SimpleGraph.pathGraph rank).Adj ⟨i, h.1⟩ ⟨j, h.2⟩
      else false)
  | 'D' => pure (s!"KLRW.Certificate.dynkinD {rank}", fun i j =>
      if h : i < rank ∧ j < rank then (dynkinD rank).Adj ⟨i, h.1⟩ ⟨j, h.2⟩ else false)
  | 'E' => pure (s!"KLRW.Certificate.dynkinE {rank}", fun i j =>
      if h : i < rank ∧ j < rank then (dynkinE rank).Adj ⟨i, h.1⟩ ⟨j, h.2⟩ else false)
  | type => throw s!"type {type}: only the types A, D and E have a Dynkin diagram here"

/-- The name of a data folder, relative to the Lean file, is not empty and not absolute, and
does not leave the folder of the file through `..`: the commands of a case write there. -/
def checkFolder? (dir : String) : Except String Unit := do
  if dir.isEmpty then throw "the data folder has no name"
  if (System.FilePath.mk dir).isAbsolute || (System.FilePath.mk dir).components.contains ".."
  then throw s!"the data folder {dir} is not a folder next to the Lean file"

namespace ExportCase

variable (c : ExportCase)

/-- The digits of a number as subscripts, for docstrings. -/
def subscript (n : ℕ) : String :=
  String.ofList ((toString n).toList.map fun d => Char.ofNat (d.toNat - '0'.toNat + 0x2080))

/-- The items joined by `sep`, in lines of at most 100 characters, as far as the single items
allow: the first line starts with `first`, the other lines with `indent`, and a line that is
followed by another one ends with `sep` without its trailing spaces. Without items, the result
is `first`. -/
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
    wrap "" "  " " " <|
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
  let complex := wrap "" "  " " "
    [s!"klrw_complex {repr file}", s!"for {repr c.name}", s!"at {repr c.stateString}"]
  return complex ++ "\n\n" ++ (← c.text? file dir jobs solver)

end ExportCase

/-! ### The cup state of a minuscule weight -/

/-- A path from a weight `μ` down to the lowest weight of its orbit under the Weyl group, in a
simply-laced type. The list `weight` holds the pairings `⟨μ, αᵢ^∨⟩` with the simple coroots.
While some pairing is positive, the simple root `αᵢ` of the least such vertex `i` is subtracted
from `μ`; this is the reflection of `μ` at `αᵢ` if the pairing is `1`, and a pairing `2` or more
is an error. The result is the list of these vertices and the lowest weight.

All pairings on the path from a dominant weight are `1` exactly when that weight is minuscule
(the pairings on the path add up to the sum of the pairings of the weight with all positive
coroots, and the path has one step for each positive coroot whose pairing is not `0`); this is
not proved here, and nothing depends on it. -/
def lowestWeightPath? (adj : ℕ → ℕ → Bool) :
    (fuel : ℕ) → (weight : List ℤ) → Except String (List ℕ × List ℤ)
  | 0, _ => throw "the path to the lowest weight does not end"
  | fuel + 1, weight =>
    match weight.findIdx? (0 < ·) with
    | none => pure ([], weight)
    | some i => do
      unless weight[i]? == some 1 do throw "the weight is not minuscule"
      let next := weight.zipIdx.map fun (c, j) =>
        if j = i then c - 2 else if adj i j then c + 1 else c
      let (path, lowest) ← lowestWeightPath? adj fuel next
      pure (i :: path, lowest)

/-- The cup state of the minuscule fundamental weight `ω` of the vertex `k` (counted from `0`),
in type `A`, `D` or `E`: a red strand labeled `ω`, then one black strand for each step of the
path of `lowestWeightPath?` from `ω` to the lowest weight `-ω*` of its representation, and a red
strand labeled by the dual weight `ω*`. It is known that other paths give the same state up to
crossings of strands whose colours are not adjacent in the Dynkin diagram; this is not proved
here. The path has at most one step for each positive root, and the diagrams of these types with
`rank` vertices have at most `2 * rank * rank` positive roots. -/
def cupStrands? (type : Char) (rank k : ℕ) : Except String (List (Bool × ℕ)) := do
  let (_, adj) ← dynkinDiagram? type rank
  unless k < rank do throw s!"the diagram of rank {rank} has no vertex {k + 1}"
  let (path, lowest) ← lowestWeightPath? adj (2 * rank * rank + 1)
    ((List.range rank).map fun i => if i = k then 1 else 0)
  match lowest.zipIdx.filter (·.1 ≠ 0) with
  | [(-1, dual)] => pure ((true, k) :: path.map (false, ·) ++ [(true, dual)])
  | _ => throw "the lowest weight is not the negative of a fundamental weight"

/-- The case of the cup state of a minuscule fundamental weight, from its name: `D4_w1` is the
type `D₄` and the weight `ω₁`. Its complex is computed over `ℤ`. The rank is at most `30`, at
least `4` in type `D` (`KLRW.Certificate.dynkinD` is the Dynkin diagram from there on), and
`6`, `7` or `8` in type `E`. -/
def ExportCase.ofCupName? (name : String) : Except String ExportCase := do
  let (type, rank) ← exportTypeAndRank? name
  unless rank ≤ 30 do throw s!"the rank {rank} is too large: at most 30"
  if type == 'D' && rank < 4 then throw s!"type D needs the rank 4 or more, not {rank}"
  if type == 'E' && (rank < 6 || 8 < rank) then
    throw s!"type E needs the rank 6, 7 or 8, not {rank}"
  let some k := (List.range rank).find? fun k => name == s!"{type}{rank}_w{k + 1}"
    | throw s!"the name of a case is like A3_w2 or D4_w1, with a vertex of the diagram, \
        not {name}"
  return { name, type, rank, strands := ← cupStrands? type rank k, integral := true }

/-- `klrw_case? "export.json" in "Dir"` suggests the Lean text of the case of the export
`export.json`, of `klrw_project` or of the command `klrw_complex` (the file name is relative to
the Lean file): the definition of the KLRW structure, the command `klrw_certificate`, the
definition `cupState` of the state of the first summand, and the command `klrw_resolve` with
the data folder `Dir`.

The command declares nothing. The suggested structure is read off the export, which is not
trusted, and it is the statement of the theorems of the other commands: read it before
accepting it. The text is meant for a namespace under `KLRW.Certificate`, in a file that imports
`KLRW.Certificate.Command` and the file of the Dynkin diagram (`KLRW.Certificate.TypeA`,
`KLRW.Certificate.TypeD` or `KLRW.Certificate.TypeE`), each with `public import` and with
`meta import`. The command `klrw_resolve` of the text starts the solver when the data folder has
no data, which can take long. -/
elab (name := klrwCase) "klrw_case? " file:str " in " dir:str : command => do
  let case ← ofReadResult file.getString (ExportCase.ofString? (← readDataFile file.getString))
  let text ← ofReadResult file.getString (case.text? file.getString dir.getString)
  liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion (← getRef) (text : String)
    (footer := "\n\nThis is the statement, as read off the export: check that it is the case \
      you mean. Its last command starts the solver if the data folder has no data.")

/-- `klrw_cup_case? "D4_w1" in "Dir"` suggests the Lean text of the case of a simply-laced type
(`A`, `D` or `E`) and a minuscule fundamental weight, here `D₄` and `ω₁`: the command
`klrw_complex`, which computes the complex of the cup state (`cupStrands?`) in the file
`Dir/complex.json`, and then the text of `klrw_case?`. The options `with families`,
`with reductions`, `with modules` and `using n` are passed on to `klrw_resolve`.

The command declares nothing and proves nothing. The suggested structure and state are the
statement of the theorems, written by code that nothing checks: read them. The text is meant for
the same place as that of `klrw_case?`. If the script has only its slow general method for the
case, a note under the text says so (`ExportCase.generalMethodReason?`). -/
syntax (name := klrwCupCase)
  "klrw_cup_case? " str " in " str (" with " klrwSolver)? (" using " num)? : command

@[inherit_doc klrwCupCase]
elab_rules : command
  | `(klrw_cup_case? $case in $dir $[with $solver:klrwSolver]? $[using $jobs]?) => do
  let cupCase ← ofReadResult case.getString (ExportCase.ofCupName? case.getString)
  let text ← ofReadResult case.getString
    (cupCase.computedText? dir.getString (jobs.map (·.getNat)) (Solver.ofSyntax solver))
  let footer := match cupCase.generalMethodReason? with
    | some reason => s!"\n\nThis is the statement: check that it is the case you mean. The \
      fast method of the scripts does not apply ({reason}), so its first command computes \
      the complex by the general method unless the file is there. That method is slow: for \
      a case of this size, do not expect it to finish."
    | none => "\n\nThis is the statement: check that it is the case you mean. Its first \
      command computes the complex if the file is missing, and its last command starts the \
      solver if the data folder has no data."
  liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion (← getRef) (text : String)
    (footer := footer)

/-- The number of errors among the messages of the current command so far. -/
def errorCount : CommandElabM ℕ :=
  return ((← get).messages.toList.filter (·.severity == .error)).length

/-- Elaborate the commands of `text` in place of the current command: every message and every
declaration of these commands is located at the current command. It stops with an error after
the first of these commands that reports an error, without running the others. For this the
commands are elaborated with `Elab.async false`: otherwise the error of a proof, such as a
check that fails, is reported only later. -/
partial def elabCommandsOfText (text : String) : CommandElabM Unit := do
  let ref ← getRef
  let inputCtx := Parser.mkInputContext text "<generated commands>"
  let rec loop (parserState : Parser.ModuleParserState) : CommandElabM Unit := do
    let scope := (← get).scopes.head!
    let moduleCtx : Parser.ParserModuleContext :=
      { env := (← getEnv), options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, parserState, messages) := Parser.parseCommand inputCtx moduleCtx parserState {}
    if messages.hasErrors then
      let errors ← messages.toList.mapM (·.toString)
      throwError "cannot parse the generated commands: {"; ".intercalate errors}\n{text}"
    unless Parser.isTerminalCommand cmd do
      let errorsBefore ← errorCount
      elabCommand (cmd.rewriteBottomUp (·.setInfo (SourceInfo.fromRef ref)))
      unless (← errorCount) == errorsBefore do
        throwError "a generated command failed (see the other errors): the commands after \
          it were not run"
      loop parserState
  let async := Elab.async.get (← getOptions)
  modifyScope fun scope => { scope with opts := Elab.async.set scope.opts false }
  try loop {}
  finally modifyScope fun scope => { scope with opts := Elab.async.set scope.opts async }

/-- `klrw_cup_case "D4_w1" in "Dir"` runs the commands that `klrw_cup_case? "D4_w1" in "Dir"`
suggests, with the same options: `klrw_complex`, the definitions of the structure (`structureD4`:
the type and the rank) and of the state `cupState`, `klrw_certificate` and `klrw_resolve`. Missing
data files are computed. The result is `exists_projectiveResolution` (see `klrw_resolution`). If
one of these commands reports an error, the commands after it are not run. For a case that needs
the general method of the script of the complex, such as those of type `E`, the computation is
slow and does not finish for a large case: `klrw_cup_case?` says whether this method is used.

`with modules` is for large cases. The command then checks the complex only, and the solver
writes Lean modules for the other checks into `Dir`, which must have the name of the Lean file;
the theorems are those of the module `Resolution` (see `klrw_resolve`).

The structure and the state are the statement of the theorems, and are written by code that
nothing checks: look at them with `klrw_cup_case?`, or state them after the command (as
`KLRW/Certificate/Sl2Omega1.lean` does). **The checks are compiled evaluations**
(`native_decide`). The command is meant for a namespace under `KLRW.Certificate`, in a file with
the imports that `klrw_case?` names. -/
syntax (name := klrwCupCaseRun)
  "klrw_cup_case " str " in " str (" with " klrwSolver)? (" using " num)? : command

@[inherit_doc klrwCupCaseRun]
elab_rules : command
  | `(klrw_cup_case $case in $dir $[with $solver:klrwSolver]? $[using $jobs]?) => do
  let cupCase ← ofReadResult case.getString (ExportCase.ofCupName? case.getString)
  elabCommandsOfText (← ofReadResult case.getString
    (cupCase.computedText? dir.getString (jobs.map (·.getNat)) (Solver.ofSyntax solver)))

end KLRW.Certificate
