/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Display
public import KLRW.Certificate.Export
public import KLRW.Certificate.FamilyStates
public import KLRW.Certificate.GradedResolution
public import KLRW.Certificate.Minimal
public import KLRW.Certificate.ResolutionGeneric
public meta import KLRW.Certificate.Json
public meta import Lean.Elab.Command
public meta import Lean.PrettyPrinter

/-! # The input of the commands for certificates

Most commands of `KLRW/Certificate/Command.lean` take a proof `hc : cert.check θ P = true`, and all
take the names of data files or folders. This file has what they share:

* `KLRW.Certificate.CheckSyntax`: the parts of the type of `hc`, as syntax for the generated
  declarations, read by `CheckSyntax.ofProof`;
* `KLRW.Certificate.cupIdealSyntax`, `KLRW.Certificate.cupObjectDecls`: the module that a complex
  resolves, and the declarations of the object of its first summand;
* `KLRW.Certificate.termOfExpr`: syntax for an expression, tested by elaborating it again;
* `KLRW.Certificate.readDataFile`, `KLRW.Certificate.checkDataField`,
  `KLRW.Certificate.checkReader`: the text of a data file, the test that it has the list of its
  data, and the test that its reader accepts it, with errors that name the file;
* `KLRW.Certificate.joinCommands`, `KLRW.Certificate.elabCommandOrErrors`: several commands as
  one, and a command that may fail, with its errors as the result;
* `KLRW.Certificate.isDeclaredAs`: the test whether a declaration of a command exists already.

It imports the theorems and the readers that the generated declarations use, for all commands.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command Meta KLRW.Straightening CategoryTheory

/-- The parts of the type `cert.check θ P = true` of a proof, as syntax for the
declarations that the commands generate. -/
structure CheckSyntax where
  /-- The coefficient ring. -/
  ring : Term
  /-- The number `n` of vertices: the type of vertices is `Fin n`. -/
  numVertices : ℕ
  /-- The number of red strands. -/
  numRed : ℕ
  /-- The graph `Γ`. -/
  graph : Term
  /-- The parameters `θ`. -/
  params : Term
  /-- The KLRW structure `P`. -/
  struct : Term
  /-- The certificate. -/
  cert : Term
  /-- Whether the kernel can evaluate the certificate: not if it is read from a file
  (`certificateOfExport`), and not if its definition is not visible. -/
  kernelCert : Bool

/-- Syntax for an expression: a constant by its name, and any other expression printed with its
type, in full (`pp.all`) or, if that fails, as usual. The syntax is tested: it elaborates to
the expression again, up to definitional equality. -/
def termOfExpr (e : Expr) : TermElabM Term := do
  if let .const n _ := e then return mkCIdent n
  let type ← inferType e
  for full in [true, false] do
    let stx ← withOptions (·.setBool `pp.all full) do
      `(($(← PrettyPrinter.delab e) : $(← PrettyPrinter.delab type)))
    let same ← try withoutModifyingState <| Term.withoutErrToSorry do
        isDefEq (← Term.elabTermAndSynthesize stx none) e
      catch _ => pure false
    if same then return stx
  throwError "cannot write{indentExpr e}\nas syntax: define it as a constant, and use the constant"

/-- A natural number literal as a number. -/
def natOfExpr (e : Expr) : MetaM ℕ := do
  let e ← instantiateMVars e
  if let some n := e.nat? then return n
  let some n := (← whnf e).rawNatLit? | throwError "{e} is not a numeral"
  return n

/-- The number `n`, for a type of vertices `Fin n`. -/
def numVerticesOfType (V : Expr) : MetaM ℕ := do
  let some n := (← whnfR V).app1? ``Fin | throwError "the type {V} of vertices is not `Fin n`"
  natOfExpr n

/-- Whether a definition with the value `value` reads an export: it names `certificateOfExport`, the
reader of files, or a certificate (a constant of the type `RawCertificate`) whose definition does so
or is not visible. -/
partial def readsExport (value : Expr) : MetaM Bool :=
  value.getUsedConstants.anyM fun n => do
    if n == ``certificateOfExport then return true
    let info ← getConstInfo n
    unless info.type.getAppFn.isConstOf ``RawCertificate do return false
    match info.value? with
    | some value => readsExport value
    | none => return true

/-- Whether the kernel can evaluate a certificate: it is a constant whose definition is visible
and does not read an export, neither itself nor through the certificates that it names
(`readsExport`). A certificate that is made from the chunks of `componentsOfExport` is not
recognized. -/
def isKernelCertificate (cert : Expr) : MetaM Bool := do
  let .const n _ := cert | return false
  let some value := (← getConstInfo n).value? | return false
  return !(← readsExport value)

/-- Read the parts of the type of a proof of `cert.check θ P = true`. -/
def CheckSyntax.ofProof (hc : Term) : TermElabM CheckSyntax := do
  let e ← Term.elabTerm hc none
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars (← inferType e)
  let some (_, lhs, _) := type.eq? | throwError "{hc} does not prove an equation"
  let (``RawCertificate.check, #[S, V, numRed, _, _, Γ, _, _, _, θ, P, cert]) :=
    lhs.getAppFnArgs | throwError "{hc} does not prove `cert.check θ P = true`"
  return ⟨← termOfExpr S, ← numVerticesOfType V, ← natOfExpr numRed, ← termOfExpr Γ,
    ← termOfExpr θ, ← termOfExpr P, ← termOfExpr cert, ← isKernelCertificate cert⟩

/-- The complex of the certificate of the proof `hc`, as syntax. -/
def CheckSyntax.complex (ctx : CheckSyntax) (hc : Term) : CommandElabM Term :=
  `(RawCertificate.toIdempotentSumComplexOfCheck $(ctx.params) $(ctx.struct) $(ctx.cert) $hc)

/-- The number `n` of vertices and the number of red strands, as numerals. -/
def CheckSyntax.sizeLits (ctx : CheckSyntax) : NumLit × NumLit :=
  (Syntax.mkNatLit ctx.numVertices, Syntax.mkNatLit ctx.numRed)

/-- The left ideal generated by `e_X` in `A / A f A`, as syntax, for the KLRW algebra `A` of the
structure `P` with the parameters `θ`, the object `X = cupObject` and the violated idempotent
`f`. -/
def cupIdealSyntax (θ P : Term) : CommandElabM Term :=
  `(Submodule.span (KLRWAlg $θ $P)
    {(Submodule.Quotient.mk (idemMorph $θ $(mkIdent `cupObject)) :
      KLRWAlg $θ $P ⧸ (TwoSidedIdeal.span {violatedIdem $θ:term $P:term}).asIdeal)})

/-- The module `L = A e_X / A f A e_X` that the complex resolves, as syntax: `cupIdealSyntax` for
the parameters and the structure of the certificate. -/
def CheckSyntax.cupIdeal (ctx : CheckSyntax) : CommandElabM Term :=
  cupIdealSyntax ctx.params ctx.struct

/-- Several commands as one, which elaborates them in order. -/
def joinCommands (cmds : Array Command) : Command :=
  ⟨mkNullNode cmds⟩

/-- Elaborate a command that may fail, such as a statement that holds only for some certificates. If
the command has an error, it is undone, with its messages, and the result is the list of its error
messages. Otherwise the result is empty. The command is elaborated in this thread, so that its
errors are known when it returns. -/
def elabCommandOrErrors (cmd : Command) : CommandElabM (List MessageData) := do
  let saved ← get
  modify fun s => { s with messages := {} }
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand cmd)
  let messages := (← get).messages
  if messages.hasErrors then
    set saved
    return (messages.toList.filter (·.severity == .error)).map (·.data)
  modify fun s => { s with messages := saved.messages ++ s.messages }
  return []

/-- Whether the constant `name` of the current namespace is declared already with the type `type`,
and with the value `value` if one is given: then a command need not declare it. The types and the
values are compared up to reducible unfolding, so that no check is evaluated. It is an error if
there is a constant of this name with another type, or with a value that differs or is not visible
here. The proof of an existing theorem is not looked at. -/
def isDeclaredAs (name : Name) (type : Term) (value : Option Term := none) :
    CommandElabM Bool := do
  let name := (← getCurrNamespace) ++ name
  let some info := (← getEnv).find? name | return false
  liftTermElabM do
    let type ← Term.elabType type
    Term.synthesizeSyntheticMVarsNoPostponing
    unless ← withReducible (isDefEq info.type type) do
      throwError "`{name}` is declared already, with the type{indentExpr info.type}\n\
        but this command needs it with the type{indentExpr (← instantiateMVars type)}"
    let some value := value | return true
    let value ← Term.elabTermEnsuringType value type
    Term.synthesizeSyntheticMVarsNoPostponing
    let some old := info.value? | throwError "`{name}` is declared already, but its definition \
      is not visible here (mark it `@[expose]`)"
    unless ← withReducible (isDefEq old value) do
      withOptions (pp.mvars.set · false) <|
        throwError "`{name}` is declared already, with the value{indentExpr old}\n\
          but this command needs it with the value{indentExpr value}"
    return true

/-- The declarations `isValid_cupState` and `cupObject`: the object of the state `st` of the first
summand of the certificate. A declaration that exists already in the current namespace, for the
same structure and the same state, is left out (`isDeclaredAs`): a module without checks can
declare the object, for theorems that need no certificate. -/
def cupObjectDecls (ctx : CheckSyntax) (st : Term) : CommandElabM Command := do
  let P := ctx.struct
  let isValid := mkIdent `isValid_cupState
  let validType ← `(RawState.isValid $P $st = true)
  let objectType ← `(KLRWObject $P)
  let mut decls := #[]
  unless ← isDeclaredAs `isValid_cupState validType do
    decls := decls.push (← `(
      /-- The state of the first summand of the certificate is a state of the structure. -/
      theorem $isValid : $validType := by decide +kernel))
  unless ← isDeclaredAs `cupObject objectType (← `(KLRWObject.ofList $st _)) do
    decls := decls.push (← `(
      /-- The object of the first summand of the certificate. -/
      def $(mkIdent `cupObject) : $objectType := KLRWObject.ofList $st $isValid))
  return joinCommands decls

/-- The coefficient ring, the number `n` of vertices (the type of vertices is `Fin n`) and the
number of red strands of parameters `θ : KLRWParams S Γ` and a structure
`P : KLRWStructure Γ numRed`. -/
def ringAndSizes (θ P : Term) : TermElabM (Term × ℕ × ℕ) := do
  let eθ ← Term.elabTerm θ none
  let eP ← Term.elabTerm P none
  Term.synthesizeSyntheticMVarsNoPostponing
  let (``KLRWParams, #[_, S, _]) := (← whnfR (← instantiateMVars (← inferType eθ))).getAppFnArgs
    | throwError "{θ} is not of type `KLRWParams S Γ`"
  let (``KLRWStructure, #[V, _, numRed]) :=
    (← whnfR (← instantiateMVars (← inferType eP))).getAppFnArgs
    | throwError "{P} is not of type `KLRWStructure Γ numRed`"
  return (← termOfExpr S, ← numVerticesOfType V, ← natOfExpr numRed)

/-- The text of the file `file`, whose name is relative to the directory of the Lean file. -/
def readDataFile (file : String) : CommandElabM String := do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot find the directory of the source file"
  try IO.FS.readFile (dir / file) catch e => throwError "cannot read {file}: {e.toMessageData}"

/-- The result of reading the file `file`, or an error that names the file. -/
def ofReadResult {α : Type} (file : String) : Except String α → CommandElabM α
  | .ok a => pure a
  | .error e => throwError "{file}: {e}"

/-- The length of the list in the field `key` of a JSON file, or an error message if the text
is not JSON or has no such list. The readers of `KLRW/Certificate/Json.lean` give no data for
such a file, so the commands test for it first and report it by the name of the file. -/
def dataFieldSize (key text : String) : Except String ℕ := do
  return (← (← (← Json.parse text).getObjVal? key).getArr?).size

/-- Throw an error that names the file `file`, next to the Lean file, unless it is JSON with a
list in the field `key`. -/
def checkDataField (key : String) (file : StrLit) : CommandElabM Unit := do
  discard <| ofReadResult file.getString (dataFieldSize key (← readDataFile file.getString))

/-- Throw an error that names the file `file`, next to the Lean file, unless the reader `read`
accepts it. The readers that the generated declarations use give no data for a file that they
cannot read, without a message. So a command runs the version of its reader with error messages
(such as `witnessesOfString?`) first. This is done for the coefficient rings `ℤ` and `ℚ`; for
another ring `ring` nothing is tested here. -/
def checkReader (ring : Term) (file : StrLit)
    (read : (S : Type) → [FromJson S] → String → Except String Unit) : CommandElabM Unit := do
  let text ← readDataFile file.getString
  match ring.raw.getId.eraseMacroScopes with
  | ``Int => ofReadResult file.getString (read ℤ text)
  | ``Rat => ofReadResult file.getString (read ℚ text)
  | _ => pure ()

end KLRW.Certificate
