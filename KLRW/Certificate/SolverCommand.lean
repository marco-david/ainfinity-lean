/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ResolutionCommand
public import KLRW.Certificate.WitnessCommand
public meta import Lean.Elab.Command

/-! # Commands that run the scripts of the repository

* `klrw_complex "complex.json" for "A2_w1" at "W1 V1 V2 W2"`: compute a complex if the file is
  missing (`scripts/klrw_complex.py`);
* `klrw_resolve for hc at st in "Dir" from "complex.json"`: run a solver
  (`scripts/klrw_families.py` or `scripts/klrw_homotopy.py`) if the folder `Dir` has no data, and
  then `klrw_families`, `klrw_witnesses` and `klrw_resolution`.

No script is trusted: what it writes is data for the checks of the other commands.
`KLRW/Certificate/Command.lean` is an overview of all commands, with the imports that a module needs
to use them.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command Meta KLRW.Straightening CategoryTheory

/-- The script `scripts/name` in the directory `dir` or one of its parents. -/
partial def findScript (name : String) (dir : System.FilePath) : IO System.FilePath := do
  let script := dir / "scripts" / name
  if ← script.pathExists then return script
  match dir.parent with
  | some parent => if parent != dir then return ← findScript name parent
  | none => pure ()
  throw (IO.userError s!"cannot find scripts/{name} in a parent directory")

/-- Run the script `scripts/name` of the repository, found from the directory `dir`, with
`python3`, the arguments `args` and the changes `env` of the environment variables, and return what
it prints. It is an error if the script fails; what a script that succeeds writes to its standard
error is shown as a message. The script is stopped if the elaboration is interrupted. No script is
trusted: what it writes is data for the checks. -/
def runScriptWithEnv (name : String) (dir : System.FilePath) (args : Array String)
    (env : Array (String × Option String)) : CommandElabM String := do
  let script ← findScript name (← IO.FS.realPath dir)
  let args := #["-I", script.toString] ++ args
  let child ← IO.Process.spawn
    { cmd := "python3", args, env, stdin := .null, stdout := .piped, stderr := .piped,
      setsid := true }
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  let exitCode ← IO.mkRef (none : Option UInt32)
  try
    while (← exitCode.get).isNone do
      liftCoreM Core.checkInterrupted
      IO.sleep 200
      exitCode.set (← child.tryWait)
    if (← exitCode.get) != some 0 then
      throwError "the script {name} failed:\n{← IO.ofExcept err.get}"
    let notes ← IO.ofExcept err.get
    unless notes.trimAscii.isEmpty do logInfo m!"{name}: {notes}"
    IO.ofExcept out.get
  finally
    if (← exitCode.get).isNone then
      child.kill
      discard child.wait

/-- Run the script `scripts/name` of the repository, found from the directory `dir`, with the
arguments `args`, and return what it prints: `runScriptWithEnv` with the environment variables of
this process. -/
def runScript (name : String) (dir : System.FilePath) (args : Array String) :
    CommandElabM String :=
  runScriptWithEnv name dir args #[]

/-- The files `stemNNN.json` in a list of file names, in order, for three digits `NNN`. A file with
a longer number is left out, so a folder can have at most 1000 files of one kind
(`checkFileNumbers`). -/
def numberedFiles (stem : String) (names : Array String) : Array String :=
  (names.filter fun f => f.length == stem.length + 8 && f.startsWith stem &&
    f.endsWith ".json" && ((f.toList.drop stem.length).take 3).all Char.isDigit).qsort (· < ·)

/-- The files `states_NNN.json` in a list of file names, in order. -/
def witnessFiles (names : Array String) : Array String := numberedFiles "states_" names

/-- The files `families_NNN.json` in a list of file names, in order. -/
def familyFiles (names : Array String) : Array String := numberedFiles "families_" names

/-- Throw an error if a list of file names has a data file `states_N.json` or `families_N.json`
whose number `N` has more than three digits: `witnessFiles` and `familyFiles` leave it out. The
scripts write such a name after 1000 files of one kind. -/
def checkFileNumbers (names : Array String) : CommandElabM Unit := do
  for stem in ["states_", "families_"] do
    for f in names do
      let number := (f.toList.drop stem.length).takeWhile Char.isDigit
      if 3 < number.length && f == stem ++ String.ofList number ++ ".json" then
        throwError "the data file {f} would not be read: the commands read at most 1000 files \
          {stem}NNN.json, with three digits"

/-- The solver that `klrw_resolve` runs when the data folder has no data, and where the data
is checked.

* `families`, the default, is `scripts/klrw_families.py`: one contracting homotopy for each
  family of states of a covering (`KLRW/Certificate/Family.lean`).
* `reductions` is `scripts/klrw_homotopy.py`: witnesses at base states and reductions of the
  other states to these.
* `modules` is the solver of `families`, and the data is not checked by the command: the
  command has the script write one Lean module for each data file and a module `Resolution`
  with the theorems, in the data folder, for Lake to build in parallel
  (`resolveAsModules`). This is for the cases whose witnesses are too large for one process:
  10 strands, and 9 with little memory. -/
syntax klrwSolver := &"families" <|> &"reductions" <|> &"modules"

/-- The choice of a solver of `klrw_resolve`: see `klrwSolver`. -/
inductive Solver where
  /-- Family witnesses, checked by the command. -/
  | families
  /-- Witnesses at base states and reductions, checked by the command. -/
  | reductions
  /-- Family witnesses, checked by generated Lean modules. -/
  | modules
  deriving DecidableEq

/-- The solver that a command names; without a name it is the solver of family witnesses. -/
def Solver.ofSyntax : Option (TSyntax ``klrwSolver) → Solver
  | some s => match s with
    | `(klrwSolver| reductions) => .reductions
    | `(klrwSolver| modules) => .modules
    | _ => .families
  | none => .families

/-- The words that choose a solver in a command, such as `with reductions`; none for the
default. -/
def Solver.clause : Solver → Option String
  | .families => none
  | .reductions => some "with reductions"
  | .modules => some "with modules"

/-- Run a solver (see `klrwSolver`) on the export `source`, and put the witnesses, the reductions
and the factorizations into the folder `dir`. The solver writes into a new folder inside `dir`;
when it has finished, its files are moved to `dir`, `reductions.json` last, which is the sign that
the data is complete. If another run has put its data there in the meantime, that data is kept, and
the new data is dropped. The solver is stopped if the elaboration is interrupted; its temporary
files are in the new folder too, which is removed in every case. -/
def runSolver (source dir : System.FilePath) (jobs : ℕ) (solver : Solver) :
    CommandElabM String := do
  let tmp := dir / s!".klrw-solver-{← IO.Process.getPID}-{← IO.monoMsNow}"
  IO.FS.createDirAll tmp
  let env := #[("TMPDIR", some (← IO.FS.realPath tmp).toString)]
  try
    let out ← match solver with
      | .reductions =>
        runScriptWithEnv "klrw_homotopy.py" dir (env := env)
          #[source.toString, "--all", "--reduce", "--jobs", toString jobs, "--json-dir",
            tmp.toString, "--chunk", "15", "--mod-dots"]
      | _ =>
        runScriptWithEnv "klrw_families.py" dir (env := env) <|
          #[source.toString, "--jobs", toString jobs, "--json-dir", tmp.toString] ++
            if solver == .modules then #["--chunk", "1"] else #[]
    let names := (← tmp.readDir).map (·.fileName)
    unless names.contains "reductions.json" && names.contains "factorizations.json" do
      throwError "the solver wrote no reductions or no factorizations"
    checkFileNumbers names
    if ← (dir / "reductions.json").pathExists then
      return out ++ "\nThe folder has data from another run in the meantime: that data is kept."
    let old := (← dir.readDir).map (·.fileName)
    for f in witnessFiles old ++ familyFiles old do IO.FS.removeFile (dir / f)
    for f in witnessFiles names ++ familyFiles names ++
        #["factorizations.json", "reductions.json"] do
      IO.FS.rename (tmp / f) (dir / f)
    return out
  finally
    try IO.FS.removeDirAll tmp catch _ => pure ()

/-- The name of the constant that a term names, for the generated modules of
`resolveAsModules`, which refer to it. -/
def constName (what : String) (t : Term) : CommandElabM Name :=
  match t with
  | `($id:ident) => liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
  | _ => throwError "with `modules`, {what} must be the name of a declaration: the generated \
      modules refer to it"

/-- The data of the directory `path`, for `klrw_resolve`: if it has no file
`reductions.json`, run the solver on the export `source`, next to the Lean file (in the
directory `srcDir`). -/
def ensureData (source : Option StrLit) (srcDir path : System.FilePath) (jobs : ℕ)
    (solver : Solver) : CommandElabM Unit := do
  unless ← (path / "reductions.json").pathExists do
    let some source := source | throwError "no data in {path}: give the export with `from`"
    IO.FS.createDirAll path
    logInfo (← runSolver (srcDir / source.getString) path jobs solver)

/-- `klrw_resolve ... with modules`: have the solver write the data into the folder `dir` (the
path `path`), if there is none, and have the script write one Lean module for each data file and
the module `Resolution` with the theorems, unless `Resolution.lean` is there. These are modules
below the current one, so the folder must have the name of the Lean file. They import the current
module and refer to `hc` and `st` by name. The command itself declares nothing. Existing modules
are not rewritten: to compute the data again, delete `Resolution.lean` too. -/
def resolveAsModules (hc st : Term) (source : Option StrLit) (srcDir path : System.FilePath)
    (dir : String) (jobs : ℕ) : CommandElabM Unit := do
  let main ← getMainModule
  let ns ← getCurrNamespace
  unless main.components.getLast? == some (.mkSimple dir) do
    throwError "with `modules` the data folder must have the name of the Lean file, \
      {main.components.getLast?.getD .anonymous}, not {dir}: its Lean files are the modules \
      below this one"
  if ns.isAnonymous then throwError "with `modules` the command must be in a namespace"
  let check ← constName "the proof of the check" hc
  let state ← constName "the first state" st
  let numVertices := (← liftTermElabM (CheckSyntax.ofProof hc)).numVertices
  ensureData source srcDir path jobs .modules
  unless ← (path / "Resolution.lean").pathExists do
    let some source := source
      | throwError "no Lean modules in {path}: give the export with `from`"
    logInfo (← runScript "klrw_families.py" path #[(srcDir / source.getString).toString,
      "--json-dir", path.toString, "--modules-only", "--lean-prefix", main.toString,
      "--lean-namespace", ns.toString, "--lean-check", check.toString, "--lean-state",
      state.toString, "--lean-vertices", toString numVertices])
  logInfo m!"The checks of this case are the Lean modules of the folder {dir}. Build the \
    module {main}.Resolution (after this one) for the theorem \
    {ns}.exists_projectiveResolution; for a large case with compiled modules: \
    lake -f lakefile.compiled.toml build {main}.Resolution"

/-- `klrw_resolve for hc at st in "Dir" from "export.json"` shows that the complex of the
certificate of `hc : cert.check θ P = true` is a projective resolution, where `st` is the state of
its first summand, from the data of the folder `Dir`, next to the Lean file.

If the folder has no file `reductions.json`, the command first runs a solver on `export.json`, the
export of the same complex (see `klrwSolver` for the choice `with ...`; `using n` gives it `n`
processes). This can take long. Without `from` it never starts a solver. No solver is trusted.

It then runs `klrw_families` for each file `families_NNN.json`, in the namespace `FamiliesNNN`,
`klrw_witnesses` for each `states_NNN.json`, in `StatesNNN`, and `klrw_resolution`: see there for
the declarations and for the `native_decide` axioms. With `with modules` it declares nothing and
writes Lean modules that do this (`resolveAsModules`); `hc` and `st` must then be names. -/
syntax (name := klrwResolve)
  "klrw_resolve " "for " term " at " term " in " str
    (" from " str (" with " klrwSolver)? (" using " num)?)? : command

@[inherit_doc klrwResolve]
elab_rules : command
  | `(klrw_resolve for $hc at $st in $dir
      $[from $source $[with $solver:klrwSolver]? $[using $jobs]?]?) => do
  let some srcDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot find the directory of the source file"
  if dir.getString.isEmpty then
    throwError "the data folder has no name: write \".\" for the folder of the Lean file"
  let path := srcDir / dir.getString
  let choice := Solver.ofSyntax solver.join
  let jobs := (jobs.join.map (·.getNat)).getD 1
  if choice == .modules then
    return ← resolveAsModules hc st source srcDir path dir.getString jobs
  ensureData source srcDir path jobs choice
  let names := (← path.readDir).map (·.fileName)
  checkFileNumbers names
  let chunkName (pre : String) (stem : String) (f : String) : Ident :=
    mkIdent (.mkSimple (pre ++ String.ofList ((f.toList.drop stem.length).take 3)))
  let mut chunks : Array Ident := #[]
  for f in familyFiles names do
    let c := chunkName "Families" "families_" f
    let file := Syntax.mkStrLit (dir.getString ++ "/" ++ f)
    elabCommand (← `(namespace $c klrw_families $file for $hc end $c))
    chunks := chunks.push c
  for f in witnessFiles names do
    let c := chunkName "States" "states_" f
    let file := Syntax.mkStrLit (dir.getString ++ "/" ++ f)
    elabCommand (← `(namespace $c klrw_witnesses $file for $hc end $c))
    chunks := chunks.push c
  let reductions := Syntax.mkStrLit (dir.getString ++ "/reductions.json")
  let factorizations := Syntax.mkStrLit (dir.getString ++ "/factorizations.json")
  elabCommand (← `(klrw_resolution for $hc at $st from [$chunks,*]
    with $reductions $factorizations))

/-- The name of the case and the state of the first summand of an export that is parsed. -/
def caseAndStateOfJson (j : Json) : Except String (String × String) := do
  let some first := (← (← j.getObjVal? "summands").getArr?)[0]?
    | throw "the complex has no summands"
  return (← (← j.getObjVal? "case").getStr?, ← (← first.getObjVal? "state").getStr?)

/-- The name of the case and the state of the first summand of an export. -/
def exportCaseAndState (text : String) : Except String (String × String) := do
  caseAndStateOfJson (← Json.parse text)

/-- `klrw_complex "complex.json" for "A2_w1" at "W1 V1 V2 W2"` makes sure that the file
`complex.json` exists: if it does not, the command runs `scripts/klrw_complex.py`, which computes
a complex of projective modules for the Dynkin diagram of the case `A2_w1` (type `A`, rank `2`)
with the state `W1 V1 V2 W2` in degree `0`. In a state, `Wc` is a red strand labeled by the
fundamental weight `ω_c`, and `Vc` a black strand of the colour `c`, counted from `1`. A file that
exists must be the complex of this case at this state, and is left as it is.

The script has a fast method for states in which every colour occurs at most twice, and a general
method for cup states of minuscule weights, which is slow and does not finish for large cases;
its docstring has the exact conditions. A state that neither method treats is an error.

The command proves nothing: `klrw_certificate` checks the file. The data of `klrw_resolve`
belongs to one complex: delete it if you replace the file. -/
elab (name := klrwComplex) "klrw_complex " file:str " for " case:str " at " state:str :
    command => do
  let some srcDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot find the directory of the source file"
  let path := srcDir / file.getString
  let words (s : String) := (s.splitOn " ").filter (· ≠ "")
  if ← path.pathExists then
    let (c, st) ← ofReadResult file.getString
      (exportCaseAndState (← readDataFile file.getString))
    unless c == case.getString && words st == words state.getString do
      throwError "{file.getString} is the complex of the case {c} at the state {st}: \
        delete it to compute the complex of {case.getString} at {state.getString}"
  else
    if let some dir := path.parent then IO.FS.createDirAll dir
    logInfo (← runScript "klrw_complex.py" srcDir
      #["--case", case.getString, "--state", state.getString, "--out", path.toString])

end KLRW.Certificate
