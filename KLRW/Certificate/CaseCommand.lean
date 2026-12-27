/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CaseText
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

`docs/commands.md` has examples of all three. `KLRW/Certificate/CaseText.lean` writes the text, and
`KLRW/Certificate/CupState.lean` computes the cup states.

**The structure and the first state are not checked.** They are the statement of the theorems,
and they come from the export or from the code of these files. If the checks pass, the theorems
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
