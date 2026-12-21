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
public import KLRW.Certificate.ResolutionRescaling
public meta import Lean.Elab.Command
public meta import Lean.PrettyPrinter

/-! # Commands that assemble the projective resolution of a certificate

A certificate of a resolution consists of a complex, exported by `klrw_project` or computed by
`scripts/klrw_complex.py`, and of data files written by untrusted code
(`scripts/klrw_homotopy.py`, `scripts/klrw_families.py`): witnesses of exactness at the base
states or for families of states, reductions of the other states, and factorizations of the
differential in degree `0`.
The commands of this file read these files and state and prove the theorems that
`KLRW/Certificate/Resolution.lean` and `KLRW/Certificate/StateReduction.lean` need. The type of
vertices is `Fin n` throughout.

* `klrw_complex "complex.json" for "A2_w1" at "W1 V1 V2 W2"` computes a complex, in the format
  of the exports, if the file does not exist yet (`scripts/klrw_complex.py`: a fast method for
  states in which every colour occurs at most twice, and otherwise a general method for the
  cup states of minuscule weights, which is slow). It declares nothing.
* `klrw_certificate "export.json" for P with θ` reads the complex. It defines `cert` and proves
  `check_cert : cert.check θ P = true`.

The other commands take such a proof `hc`, and read the certificate, the parameters, the
and the structure from its type.

* `klrw_resolve for hc at st in "Dir" from "export.json"` does everything else: it runs a
  solver if the directory `Dir` has no data yet (the solver of family witnesses, or with
  `with reductions` after the export the solver of witnesses at base states and reductions),
  and then uses the next three commands. Its result is the theorem
  `exists_projectiveResolution`: the complex of projective left modules of the certificate is
  a projective resolution.
* `klrw_witnesses "states.json" for hc` reads a file of witnesses. It defines `witnesses`, the
  lists `states` and `acyclic` of their states, and proves
  `hasWitnessesAtStates : cert.HasWitnessesAtStates hc states acyclic`.
* `klrw_families "families.json" for hc` reads a file of family witnesses, each one contracting
  homotopy for a family of states (`KLRW/Certificate/Family.lean`). It defines `families`,
  their blocks and states `shapes`, and the same lists and theorem as `klrw_witnesses`, for the
  states of the families.
* `klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"`
  takes the namespaces `Mᵢ` of `k` uses of `klrw_witnesses` or `klrw_families` and the state
  `st` of the first summand. It defines, among others, `isExactAt_cert`, `projectiveResolution`,
  `exists_projectiveResolution` and, for every other ring of coefficients,
  `exists_projectiveResolution_baseChange`. It also states what follows for the case from the
  general theorems, without a new computation on the witnesses: the resolution for all
  parameters that are units (`exists_projectiveResolution_of_isUnit`), the grading of the
  resolution (`isGradedComplex`, and `isGradedComplex_deg` or `isGradedComplex_stateOffset`
  for the degrees of the generators), and its minimality (`comp_leftDRestrict_eq_zero`).

For a minuscule fundamental weight of type `A` or `D`, the command `klrw_cup_case`
(`KLRW/Certificate/CaseCommand.lean`) runs `klrw_complex`, `klrw_certificate` and `klrw_resolve`
for the cup state, with the definitions that they need: its input is the type and the weight.

A small case needs `klrw_resolve` only (`KLRW/Certificate/Sl4Omega2/Resolution.lean`). For a
large one, each file of witnesses gets a module of its own with `klrw_witnesses` or
`klrw_families`, so that Lake checks them in parallel, each in a process of its own, and a
last module uses `klrw_resolution`. `klrw_resolve ... with modules`, and `klrw_cup_case ...
with modules`, have the solver write these modules into the data folder
(`KLRW/Certificate/Sl3Omega1Modules.lean` is an example); the theorems are then those of the
module `Resolution` of that folder. File names are relative to the Lean file.

The check of a witness at a single state also uses several cores: it is a conjunction over the
summands of the complex, and its parts are evaluated as tasks (`KLRW/Certificate/Parallel.lean`),
as many at a time as the Lean process has threads. The check of a family witness runs on one
core (`checkFamilyWitnessByState`), so the families of a large case use the cores as modules.

The commands declare their names in the current namespace, so each use needs a namespace of its
own.

To read the complex that a certificate describes, print it: `#eval IO.println cert.summary`
for the number of summands in each homological degree and with each grading shift, and
`#eval IO.println cert.describe` for every summand and every component of the differential
(`KLRW/Certificate/Display.lean`).

## What is trusted

Nothing about the files: every theorem is about the data that Lean read, and that data passes a
check whose soundness is proved. A file that cannot be read gives empty data, which fails a
check (for a certificate: `cert_summands_length`, which states the number of summands that the
command counted in the file).

**The checks are evaluated in compiled code** (`native_decide`): every theorem that these
commands prove, and every declaration that depends on one, depends on an axiom that
`native_decide` adds for it, that is, on the correctness of the Lean compiler. In the default
build the code of the checks is interpreted, which is slow from 8 strands on; the build of
`lake -f lakefile.compiled.toml build` compiles the modules of `KLRW` to native code, and the
same commands then run it (`data/README.md`, "Compiled checks").

## Imports

A module that uses the commands needs `meta import KLRW.Certificate.Command`, which makes the
compiled code of the checks available, and a `meta import` of every module that defines a
constant or an instance of its own that the checks evaluate: the Dynkin diagram and its
decidable adjacency (`KLRW.Certificate.TypeA`, `KLRW.Certificate.TypeD`), and the module of the
certificate and of the KLRW structure, if they are not defined in the same module. A missing
one shows as "... is not accessible here" or "could not find native implementation".

Lake does not track the data files: a module is rebuilt when its source changes, not when its
data does. The modules that the solver writes record a hash of their data for this reason.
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

/-- Whether the kernel can evaluate a certificate: it is a constant whose definition is visible
and does not read a file with `certificateOfExport`. -/
def isKernelCertificate (cert : Expr) : MetaM Bool := do
  let .const n _ := cert | return false
  let some value := (← getConstInfo n).value? | return false
  return (value.find? (·.isConstOf ``certificateOfExport)).isNone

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

/-- The module `L = A e_X / A f A e_X` that the complex resolves, as syntax: the left ideal
generated by `e_X` in `A / A f A`, for the object `X = cupObject` and the violated idempotent
`f`. -/
def CheckSyntax.cupIdeal (ctx : CheckSyntax) : CommandElabM Term :=
  let (θ, P) := (ctx.params, ctx.struct)
  `(Submodule.span (KLRWAlg $θ $P)
    {(Submodule.Quotient.mk (idemMorph $θ $(mkIdent `cupObject)) :
      KLRWAlg $θ $P ⧸ (TwoSidedIdeal.span {violatedIdem $θ:term $P:term}).asIdeal)})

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

/-- `klrw_certificate "export.json" for P with θ` reads the complex of the export
`export.json` of `klrw_project` (the file name is relative to the Lean file) as a certificate
for the KLRW structure `P` and the parameters `θ`, and checks it. The type of vertices must be
`Fin n`, and the coefficients of the export must lie in the ring of `θ`. It declares, in the
current namespace:

* `cert`: the certificate (`certificateOfExport`);
* `cert_summands_length`: the certificate has as many summands as the file. An export that
  cannot be read gives the empty certificate, which passes the check, so this theorem is what
  shows that the export was read;
* `check_cert : cert.check θ P = true`;
* `complex`: the chain complex of formal direct summands of the KLRW category.

The export gives the parameters of each term as a monomial, which is not read: the certificate
is the complex at the parameters `1` (`KLRW/Certificate/Export.lean`), and the check is
meaningful for `θ = KLRWParams.one S Γ`. The export does not say which structure it is for:
the check shows that the states of the summands are states of `P`.

The two theorems are compiled evaluations: each depends on an axiom that `native_decide` adds
for it, and so does `complex`. -/
elab "klrw_certificate " file:str " for " P:term " with " θ:term : command => do
  let (ring, numVertices, numRed) ← liftTermElabM (ringAndSizes θ P)
  let count ← ofReadResult file.getString
    (dataFieldSize "summands" (← readDataFile file.getString))
  let n := Syntax.mkNatLit numVertices
  let numRed := Syntax.mkNatLit numRed
  let cert := mkIdent `cert
  let check := mkIdent `check_cert
  elabCommand (← `(
    /-- The certificate: the complex of the export of `klrw_project`. -/
    def $cert : RawCertificate $ring (Fin $n) $numRed :=
      certificateOfExport (finOfNat? $n) (include_str $file)

    /-- The certificate has as many summands as the export, so the export was read. This is a
    compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
    theorem $(mkIdent `cert_summands_length) :
        ($cert).summands.length = $(Syntax.mkNatLit count) := by
      native_decide

    /-- The certificate passes the check: its summands are idempotents, its components are
    homogeneous morphisms between them, and the differential squares to zero. This is a
    compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
    theorem $check : RawCertificate.check $θ $P $cert = true := by native_decide

    /-- The complex of the certificate as a chain complex of formal direct summands of the KLRW
    category. It depends on the `native_decide` axiom of `check_cert`. -/
    noncomputable def $(mkIdent `complex) :
        ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat $θ $P))) ℕ :=
      RawCertificate.toChainComplexOfCheck $θ $P $cert $check))

/-- The states of the witnesses of a JSON file of witnesses (`KLRW/Certificate/Json.lean`), as
lists of integers, in the order of the file: the states of all witnesses, and the states of the
contracting homotopies (of the kinds `"homotopy"` and `"homotopy_mod_dots"`). -/
def witnessStrands (text : String) : Except String (List (List ℤ) × List (List ℤ)) := do
  let objects ← (← (← Json.parse text).getObjVal? "states").getArr?
  let states ← objects.toList.mapM fun o => do
    let strands : List ℤ ← fromJson? (← o.getObjVal? "strands")
    pure (← (← o.getObjVal? "kind").getStr?, strands)
  return (states.map (·.2),
    (states.filter fun s => s.1 == "homotopy" || s.1 == "homotopy_mod_dots").map (·.2))

/-- Syntax for a state of `numRed` red strands and black strands labeled in `Fin n`, a list of
integers: `i ≥ 0` is the black strand labeled by the vertex `i`, and `-(m + 1)` is the red
strand `m`. -/
def stateTerm (n numRed : ℕ) (st : List ℤ) : CommandElabM Term := do
  let strand (i : ℤ) : CommandElabM Term := do
    if 0 ≤ i then
      unless i.toNat < n do throwError "the data has a black strand labeled {i}, not in `Fin {n}`"
      `(StrandData.black $(Syntax.mkNatLit i.toNat))
    else
      unless (-i - 1).toNat < numRed do throwError "the data has the red strand {-i - 1}"
      `(StrandData.red $(Syntax.mkNatLit (-i - 1).toNat))
  `([$(← st.toArray.mapM strand),*])

/-- Syntax for a list of states, each a list of integers as for `stateTerm`. -/
def stateListTerm (n numRed : ℕ) (states : List (List ℤ)) : CommandElabM Term := do
  `([$(← states.toArray.mapM (stateTerm n numRed)),*])

/-- The blocks and the states of the family witnesses of a JSON file of family witnesses
(`KLRW/Certificate/Json.lean`), in the order of the file; the states are lists of integers. -/
def familyShapes (text : String) : Except String (List (List ℕ × List ℤ)) := do
  let objects ← (← (← Json.parse text).getObjVal? "families").getArr?
  objects.toList.mapM fun o => do
    pure (← fromJson? (← o.getObjVal? "blocks"), ← fromJson? (← o.getObjVal? "strands"))

/-- `klrw_witnesses "states.json" for hc` reads the witnesses of exactness of the JSON file
`states.json`, next to the Lean file, for the certificate of the proof
`hc : cert.check θ P = true`. It declares, in the current namespace:

* `witnesses`: the witnesses of the file. The definition is not compiled (`noncomputable`), so
  that a module that imports this one does not read the data file again when it loads the
  compiled code of this one; the check reads the file where it is evaluated;
* `states`, `acyclic`: the states of the witnesses, and the states of those that are
  contracting homotopies, as explicit lists;
* `hasWitnessesAtStates : cert.HasWitnessesAtStates hc states acyclic`.

The theorem evaluates `checkStateWitnesses` in compiled code: it depends on an axiom that
`native_decide` adds for it. This check includes that the two explicit lists are the lists of
states of `witnesses`. -/
elab "klrw_witnesses " file:str " for " hc:term : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  let (all, homotopies) ←
    ofReadResult file.getString (witnessStrands (← readDataFile file.getString))
  let ring := ctx.ring
  let n := Syntax.mkNatLit ctx.numVertices
  let numRed := Syntax.mkNatLit ctx.numRed
  let witnesses := mkIdent `witnesses
  let states := mkIdent `states
  let acyclic := mkIdent `acyclic
  elabCommand (← `(
    /-- The witnesses of exactness of the data file. This definition is not compiled: the
    compiled code of this module would otherwise read the data file again whenever a module
    that imports this one loads it. -/
    noncomputable def $witnesses : List (RawStateWitness $ring (Fin $n) $numRed) :=
      witnessesOfString (finOfNat? $n) (include_str $file)

    /-- The states of the witnesses. -/
    def $states : List (List (StrandData (Fin $n) $numRed)) :=
      $(← stateListTerm ctx.numVertices ctx.numRed all)

    /-- The states of the witnesses that are contracting homotopies. -/
    def $acyclic : List (List (StrandData (Fin $n) $numRed)) :=
      $(← stateListTerm ctx.numVertices ctx.numRed homotopies)

    /-- The states of the witnesses have witnesses of exactness of the complexes of morphisms.
    The check of the witnesses is a compiled evaluation: this depends on an axiom that
    `native_decide` adds for it. -/
    theorem $(mkIdent `hasWitnessesAtStates) :
        RawCertificate.HasWitnessesAtStates _ $hc $states $acyclic :=
      RawCertificate.hasWitnessesAtStates_of_checkStateWitnesses $hc (ws := $witnesses)
        (by unfold $witnesses; native_decide)))

/-- `klrw_families "families.json" for hc` reads the family witnesses of the JSON file
`families.json`, next to the Lean file, for the certificate of the proof
`hc : cert.check θ P = true`: each is one contracting homotopy for all states that have
the same strands in each block of positions (`KLRW/Certificate/Family.lean`). It declares, in
the current namespace:

* `families`: the family witnesses of the file (not compiled, like `witnesses`);
* `shapes`: the same witnesses without their entries, written out by the command: the blocks
  and one state of each family;
* `states`, `acyclic`: the states of the families, twice (`familyStates shapes`). The lists are
  computed from the blocks and the states, not written out, and not from the witnesses: a
  module that imports this one for these lists does not read the data file;
* `hasWitnessesAtStates : cert.HasWitnessesAtStates hc states acyclic`.

These are the declarations of `klrw_witnesses`, so `klrw_resolution` takes the namespaces of
both commands. The theorem evaluates `checkFamilyWitnessesWithShapes` in compiled code: it
depends on an axiom that `native_decide` adds for it. This check includes that `shapes` has the
blocks and the states of `families`. A file that is not JSON, or whose list `"families"` lacks
the blocks or the state of a family, is an error of the command. -/
elab "klrw_families " file:str " for " hc:term : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  let shapeData ← ofReadResult file.getString (familyShapes (← readDataFile file.getString))
  let shapeTerms ← shapeData.toArray.mapM fun (blocks, st) => do
    `({ blocks := [$(blocks.toArray.map Syntax.mkNatLit),*],
        state := $(← stateTerm ctx.numVertices ctx.numRed st), entries := [] })
  let ring := ctx.ring
  let n := Syntax.mkNatLit ctx.numVertices
  let numRed := Syntax.mkNatLit ctx.numRed
  let families := mkIdent `families
  let shapes := mkIdent `shapes
  let states := mkIdent `states
  let acyclic := mkIdent `acyclic
  elabCommand (← `(
    /-- The family witnesses of the data file. This definition is not compiled: the compiled
    code of this module would otherwise read the data file again whenever a module that imports
    this one loads it. -/
    noncomputable def $families : List (RawFamilyWitness $ring (Fin $n) $numRed) :=
      familiesOfString (finOfNat? $n) (include_str $file)

    /-- The family witnesses of the data file without their entries: the blocks and one state
    of each family, written out. -/
    def $shapes : List (RawFamilyWitness $ring (Fin $n) $numRed) := [$shapeTerms,*]

    /-- The states of the families. -/
    def $states : List (List (StrandData (Fin $n) $numRed)) := familyStates $shapes

    /-- The states with a contracting homotopy: the states of the families. -/
    def $acyclic : List (List (StrandData (Fin $n) $numRed)) := familyStates $shapes

    /-- The states of the families have witnesses of exactness of the complexes of morphisms:
    contracting homotopies. The check of the family witnesses is a compiled evaluation: this
    depends on an axiom that `native_decide` adds for it. This check includes that `shapes` has
    the blocks and the states of `families`. -/
    theorem $(mkIdent `hasWitnessesAtStates) :
        RawCertificate.HasWitnessesAtStates _ $hc $states $acyclic :=
      RawCertificate.hasWitnessesAtStates_of_checkFamilyWitnessesWithShapes $hc
        (fams := $families) (shapes := $shapes) (by unfold $families; native_decide)))

/-- The declarations of `klrw_resolution` up to exactness: the object of the first summand, the
check in degree `0`, the reductions, and exactness of the complexes of morphisms. -/
def resolutionExactness (ctx : CheckSyntax) (hc st : Term) (chunks : Array Ident)
    (reductionFile factorizationFile : StrLit) : CommandElabM Command := do
  let (ring, θ, P, cert) := (ctx.ring, ctx.params, ctx.struct, ctx.cert)
  let n := Syntax.mkNatLit ctx.numVertices
  let numRed := Syntax.mkNatLit ctx.numRed
  let field (c : Ident) (x : Name) : Ident := mkIdentFrom c (c.getId ++ x)
  let pairs ← chunks.mapM fun c => `(($(field c `states), $(field c `acyclic)))
  let exact ← chunks.foldrM (init := ← `(fun _ h => nomatch h)) fun c proof =>
    `(List.forall_mem_cons.2 ⟨$(field c `hasWitnessesAtStates), $proof⟩)
  let isValid := mkIdent `isValid_cupState
  let factorizations := mkIdent `factorizations
  let reductions := mkIdent `reductions
  let baseChunks := mkIdent `baseChunks
  let baseStates := mkIdent `baseStates
  let acyclicBaseStates := mkIdent `acyclicBaseStates
  let hasWitnesses := mkIdent `hasWitnessesAtStates_baseStates
  let checkChain := mkIdent `checkStateReductionChain_reductions
  let covers := mkIdent `coversAllStates_baseStates_reductions
  `(
    /-- The state of the first summand of the certificate is a state of the structure. -/
    theorem $isValid : RawState.isValid $P $st = true := by decide +kernel

    /-- The object of the first summand of the certificate. -/
    def $(mkIdent `cupObject) : KLRWObject $P := KLRWObject.ofList $st $isValid

    /-- The factorizations through violated states of the entries of the differential from
    degree `1` to degree `0`, read from the data file. -/
    def $factorizations : List (RawElt $ring (Fin $n) $numRed) :=
      factorizationsOfString (finOfNat? $n) (include_str $factorizationFile)

    /-- The certificate passes `checkDegreeZero`. This is a compiled evaluation: it depends on
    an axiom that `native_decide` adds for it. -/
    theorem $(mkIdent `checkDegreeZero_cert) :
        checkDegreeZero $θ $P $cert $factorizations = true := by
      native_decide

    /-- The reductions of the other states to the base states, read from the data file. -/
    def $reductions : List (RawStateReduction $ring (Fin $n) $numRed) :=
      reductionsOfString (finOfNat? $n) (include_str $reductionFile)

    /-- The lists of states of the modules of witnesses: for each module, the states of its
    witnesses and the states of its contracting homotopies. -/
    def $baseChunks : List (List (List (StrandData (Fin $n) $numRed)) ×
        List (List (StrandData (Fin $n) $numRed))) :=
      [$pairs,*]

    /-- The base states: the states of the witnesses. -/
    def $baseStates : List (List (StrandData (Fin $n) $numRed)) := ($baseChunks).flatMap (·.1)

    /-- The base states with a contracting homotopy. -/
    def $acyclicBaseStates : List (List (StrandData (Fin $n) $numRed)) :=
      ($baseChunks).flatMap (·.2)

    /-- The base states have witnesses of exactness of the complexes of morphisms. This
    depends on the `native_decide` axioms of the modules of witnesses. -/
    theorem $hasWitnesses :
        RawCertificate.HasWitnessesAtStates _ $hc $baseStates $acyclicBaseStates :=
      RawCertificate.HasWitnessesAtStates.flatMap (chunks := $baseChunks) $exact

    /-- The chain of reductions passes `checkStateReductionChain`, starting from the base
    states. This is a compiled evaluation: it depends on an axiom that `native_decide` adds for
    it. -/
    theorem $checkChain :
        checkStateReductionChain $θ $P (Std.HashSet.ofList $acyclicBaseStates)
          (Std.HashSet.ofList $baseStates) $reductions = true := by
      native_decide

    /-- Every state with the strands of the first summand is a base state or has a reduction.
    This is a compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
    theorem $covers :
        coversAllStates $P $st ($baseStates ++ ($reductions).map (·.state)) = true := by
      native_decide

    /-- The complexes of morphisms from all objects into the complex of the certificate are
    exact in positive degrees, and in degree `0` at the violated objects. This depends on
    `native_decide` axioms: those of the witnesses, of the chain of reductions and of the test
    that all states are covered. -/
    theorem $(mkIdent `isExactAt_cert) (Y : KLRWObject $P) :
        IsExactAt (RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc) Y :=
      RawCertificate.isExactAt_of_checkStateReductions $hasWitnesses $checkChain $isValid
        $covers Y

    /-- The same over every commutative ring `T` with a homomorphism `f` from the ring of the
    checks: the complexes of morphisms from all objects into the base change of the complex of
    the certificate are exact. No check is evaluated again: this depends on the
    `native_decide` axioms of `isExactAt_cert`. -/
    theorem $(mkIdent `isExactAt_cert_baseChange) {T : Type*} [CommRing T] (f : $ring →+* T)
        (Y : KLRWObject $P) :
        IsExactAt ((RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc).map
          (KLRWCat.baseChange f $θ)) Y :=
      RawCertificate.isExactAt_map_of_checkStateReductions f $hasWitnesses $checkChain
        $isValid $covers Y)

/-- The declaration `cupObject_toList` of `klrw_resolution`: the first summand of the
certificate sits at the state of `cupObject`. The kernel evaluates this if it can evaluate the
certificate. -/
def resolutionFirstSummand (ctx : CheckSyntax) : CommandElabM Command := do
  let name := mkIdent `cupObject_toList
  let cupObject := mkIdent `cupObject
  let statement ← `(($cupObject).toList = (($(ctx.cert)).summands[0]'(length_pos_of_checkDegreeZero
    $(mkIdent `checkDegreeZero_cert))).state)
  if ctx.kernelCert then `(
    /-- The first summand of the certificate sits at the state of `cupObject`. The kernel
    evaluates the equation; the statement names the proof `checkDegreeZero_cert`, so the theorem
    also depends on the axiom of that proof. -/
    theorem $name : $statement := by
      rw [$cupObject:ident, KLRWObject.toList_ofList]
      decide +kernel)
  else `(
    /-- The first summand of the certificate sits at the state of `cupObject`. The kernel cannot
    evaluate this certificate, so this is a compiled evaluation: it depends on an axiom that
    `native_decide` adds for it. -/
    theorem $name : $statement := by
      rw [$cupObject:ident, KLRWObject.toList_ofList]
      native_decide)

/-- The last declarations of `klrw_resolution`: the projective resolution, and the theorem that
the complex of the certificate is a projective resolution. -/
def resolutionStatement (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert, ring) := (ctx.params, ctx.struct, ctx.cert, ctx.ring)
  let checkDegreeZero := mkIdent `checkDegreeZero_cert
  let isExactAt := mkIdent `isExactAt_cert
  let resolution := mkIdent `projectiveResolution
  let complex := mkIdent `projectiveResolution_complex
  let module ← `(ModuleCat.of (KLRWAlg $θ $P) $(← ctx.cupIdeal))
  let leftComplex ←
    `(leftChainComplex (RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc))
  `(
    /-- A projective resolution of the left ideal generated by `e_X` in `A / A f A`, for the
    object `X = cupObject` and the violated idempotent `f`, whose complex is the complex of
    projective left modules of the certificate (`projectiveResolution_complex`). Its type alone
    says little, since every module has a projective resolution: the result is
    `exists_projectiveResolution`. This depends on `native_decide` axioms: see there. -/
    noncomputable def $resolution : ProjectiveResolution $module :=
      RawCertificate.projectiveResolutionAt $hc $checkDegreeZero $isExactAt
        $(mkIdent `cupObject_toList)

    /-- The complex of `projectiveResolution` is the complex of projective left modules of the
    certificate. -/
    theorem $complex : ($resolution).complex = $leftComplex :=
      RawCertificate.projectiveResolutionAt_complex $hc $checkDegreeZero $isExactAt _

    /-- **The complex of the certificate is a projective resolution.** The complex of
    projective left modules of the certificate is the complex of a projective resolution of
    the left ideal generated by `e_X` in `A / A f A`, for the object `X = cupObject` and the
    violated idempotent `f`. This depends on `native_decide` axioms: those of `isExactAt_cert`
    and of `checkDegreeZero_cert`, and those of `cupObject_toList` and of the check of the
    certificate, if they have any. -/
    theorem $(mkIdent `exists_projectiveResolution) :
        ∃ R : ProjectiveResolution $module, R.complex = $leftComplex :=
      RawCertificate.exists_projectiveResolution $hc $checkDegreeZero $isExactAt
        $(mkIdent `cupObject_toList)

    /-- **The complex of the certificate is a projective resolution over every ring of
    coefficients.** For a commutative ring `T` with a homomorphism `f` from the ring of the
    checks, let `A` be the KLRW algebra over `T` with the parameters `θ.map f`. The base change
    along `f` of the complex of the certificate gives a complex of projective left `A`-modules,
    and this is the complex of a projective resolution of the left ideal generated by `e_X` in
    the quotient of `A` by the two-sided ideal of the violated idempotent, for the object
    `X = cupObject`. No check is evaluated again: this depends on the `native_decide` axioms of
    `exists_projectiveResolution`. -/
    theorem $(mkIdent `exists_projectiveResolution_baseChange) {T : Type*} [CommRing T]
        (f : $ring →+* T) :
        ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg (KLRWParams.map f $θ) $P)
            (Submodule.span (KLRWAlg (KLRWParams.map f $θ) $P)
              {(Submodule.Quotient.mk (idemMorph (KLRWParams.map f $θ) $(mkIdent `cupObject)) :
                KLRWAlg (KLRWParams.map f $θ) $P ⧸ (TwoSidedIdeal.span
                  {violatedIdem (KLRWParams.map f $θ) $P:term}).asIdeal)})),
          R.complex = leftChainComplex
            ((RawCertificate.toIdempotentSumComplexOfCheck $θ $P $cert $hc).map
              (KLRWCat.baseChange f $θ)) :=
      RawCertificate.exists_projectiveResolution_baseChange f $hc $checkDegreeZero
        ($(mkIdent `isExactAt_cert_baseChange) f) $(mkIdent `cupObject_toList))

/-- Elaborate a command that holds only for some certificates. If the command has an error, it
is undone, with its messages, and the result is `false`. The command is elaborated in this
thread, so that its errors are known when it returns. -/
def elabCommandIfValid (cmd : Command) : CommandElabM Bool := do
  let saved ← get
  modify fun s => { s with messages := {} }
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand cmd)
  if (← get).messages.hasErrors then
    set saved
    return false
  modify fun s => { s with messages := saved.messages ++ s.messages }
  return true

/-- The declaration `isGradedComplex` of `klrw_resolution`: the complex of the certificate is
graded, with the shifts of the certificate. It holds for every checked certificate. -/
def resolutionGrading (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  `(
    /-- **The complex of the certificate is graded**, with the generator of the summand `a` in
    the degree `h_a + o_a`, its homological degree plus its offset (`RawCertificate.shift`):
    every projective left module `P_n` of the complex is a graded module over the graded KLRW
    algebra, and the differential has degree `0` (`KLRW/Certificate/GradedResolution.lean`). No
    check is evaluated for this: it depends on the axioms of the check of the certificate. -/
    theorem $(mkIdent `isGradedComplex) :
        IsGradedComplex $(← ctx.complex hc) (RawCertificate.shift $(ctx.cert)) :=
      RawCertificate.isGradedComplex $hc)

/-- The declarations `offset_eq_zero` and `isGradedComplex_deg` of `klrw_resolution`: the
resolution is linear. They hold if all offsets of the certificate are `0`. -/
def resolutionLinear (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let complex ← ctx.complex hc
  let (s, a) := (mkIdent `s, mkIdent `a)
  let offsetEqZero := mkIdent `offset_eq_zero
  `(
    /-- Every summand of the certificate has offset `0`. This is a compiled evaluation: it
    depends on an axiom that `native_decide` adds for it. -/
    theorem $offsetEqZero : ∀ $s:ident ∈ RawCertificate.summands $(ctx.cert), ($s).offset = 0 := by
      native_decide

    /-- **The resolution is linear.** The complex of the certificate is graded with the
    generator of every summand in its homological degree: the projective left module `P_n` is a
    graded module over the graded KLRW algebra generated in degree `n`, and the differential has
    degree `0`. This depends on the `native_decide` axiom of `offset_eq_zero` and on the axioms
    of the check of the certificate. -/
    theorem $(mkIdent `isGradedComplex_deg) :
        IsGradedComplex $complex fun $a:ident => (($complex).deg $a : ℤ) :=
      RawCertificate.isGradedComplex_deg $hc $offsetEqZero)

/-- The declarations `offset_eq_stateOffset` and `isGradedComplex_stateOffset` of
`klrw_resolution`: the resolution is linear with the self-dual shifts. They hold if the offset
of every summand of the certificate is `stateOffset` of its state. -/
def resolutionStateOffset (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let complex ← ctx.complex hc
  let (s, a) := (mkIdent `s, mkIdent `a)
  let offsetEq := mkIdent `offset_eq_stateOffset
  `(
    /-- The offset of every summand of the certificate is `stateOffset` of its state: the sum,
    over the maximal runs of `k` neighbouring black strands of the same colour, of
    `k (k - 1) / 2`. This is a compiled evaluation: it depends on an axiom that `native_decide`
    adds for it. -/
    theorem $offsetEq :
        ∀ $s:ident ∈ RawCertificate.summands $(ctx.cert), ($s).offset = stateOffset ($s).state := by
      native_decide

    /-- **The resolution is linear, with the self-dual shifts.** The complex of the certificate
    is graded with the generator of the summand `a` in the degree `h_a + stateOffset`: the
    projective left module `P_n` is a graded module over the graded KLRW algebra generated in
    the degrees `n + stateOffset`, and the differential has degree `0`. Where no two
    neighbouring black strands have the same colour, `stateOffset` is `0`. This depends on the
    `native_decide` axiom of `offset_eq_stateOffset` and on the axioms of the check of the
    certificate. -/
    theorem $(mkIdent `isGradedComplex_stateOffset) :
        IsGradedComplex $complex fun $a:ident => (($complex).deg $a : ℤ) +
          stateOffset (RawCertificate.summands $(ctx.cert))[($a).1].state :=
      RawCertificate.isGradedComplex_stateOffset $hc $offsetEq)

/-- The declarations `offset_getElem_zero` and `projectiveResolution_π_f_zero_mem_grading` of
`klrw_resolution`: the augmentation of the resolution has degree `0`. They hold if the offset
of the first summand of the certificate is `0`. -/
def resolutionAugmentation (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert) := (ctx.params, ctx.struct, ctx.cert)
  let complex ← ctx.complex hc
  let (j, x, hx) := (mkIdent `j, mkIdent `x, mkIdent `hx)
  let checkDegreeZero := mkIdent `checkDegreeZero_cert
  let offsetZero := mkIdent `offset_getElem_zero
  let evaluate ← if ctx.kernelCert then `(tactic| decide +kernel) else `(tactic| native_decide)
  let module ← ctx.cupIdeal
  `(
    /-- The first summand of the certificate has offset `0`. The kernel evaluates this if it
    can evaluate the certificate; otherwise it is a compiled evaluation, which depends on an
    axiom that `native_decide` adds for it. The statement names the proof
    `checkDegreeZero_cert`, so the theorem also depends on the axiom of that proof. -/
    theorem $offsetZero : ((RawCertificate.summands $cert)[0]'(length_pos_of_checkDegreeZero
        $checkDegreeZero)).offset = 0 := by
      $evaluate:tactic

    /-- **The augmentation of the resolution has degree `0`.** It maps the elements of degree
    `j` of `P_0` to elements of degree `j` of the module `A e_X / A f A e_X`, graded as a
    submodule of the graded module `A / A f A`. This depends on the `native_decide` axioms of
    `projectiveResolution`, and on that of `offset_getElem_zero`, if it has one. -/
    theorem $(mkIdent `projectiveResolution_π_f_zero_mem_grading) {$j:ident : ℤ}
        {$x:ident : leftModule $complex 0}
        ($hx:ident : $x ∈ leftGrading $complex (RawCertificate.shift $cert) 0 $j) :
        (show $module from
          (($(mkIdent `projectiveResolution)).π.f 0).hom $x) ∈
          ($module).inducedGrading
            ((TwoSidedIdeal.span {violatedIdem $θ:term $P:term}).asIdeal.quotientGrading
              (KLRWAlg.grading $θ $P)) $j :=
      RawCertificate.projectiveResolutionAt_π_f_zero_mem_grading_of_offset_eq_zero $hc
        $checkDegreeZero $(mkIdent `isExactAt_cert) $(mkIdent `cupObject_toList) $offsetZero $hx)

/-- The declaration `exists_projectiveResolution_of_isUnit` of `klrw_resolution`: the complex of
the certificate is a projective resolution for all parameters that are units. It holds if the
parameters of the certificate are `KLRWParams.one` and the graph is a path or a Dynkin diagram
of type `D` or `E` of this project, which are acyclic. -/
def resolutionOfIsUnit (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (ring, Γ, P, cert) := (ctx.ring, ctx.graph, ctx.struct, ctx.cert)
  let (T, f, θ', i, d) := (mkIdent `T, mkIdent `f, mkIdent `θ', mkIdent `i, mkIdent `d)
  let (hr, ht, hu) := (mkIdent `hr, mkIdent `ht, mkIdent `hu)
  let (ρ, ρ', hρ, R) := (mkIdent `ρ, mkIdent `ρ', mkIdent `hρ, mkIdent `R)
  `(
    /-- **The complex of the certificate is a projective resolution for all parameters that are
    units.** For a commutative ring `T` with a homomorphism `f` from the ring of the checks, and
    parameters `θ'` over `T` whose values are units, there is a rescaling `ρ` of the generators,
    with inverse scalars `ρ'`, from the parameters `1` to `θ'`, such that the complex of the
    certificate, after base change along `f` and the rescaling, is the complex of a projective
    resolution of the left ideal generated by `e_X` in `A / A f A`, where `A` is the KLRW
    algebra over `T` with the parameters `θ'`, `X = cupObject` and `f` is the violated
    idempotent (`KLRW/Certificate/ResolutionRescaling.lean`: the graph is acyclic, so the
    algebras for all unit parameters are isomorphic). No check is evaluated again: this depends
    on the `native_decide` axioms of `exists_projectiveResolution`. -/
    theorem $(mkIdent `exists_projectiveResolution_of_isUnit) {$T:ident : Type*} [CommRing $T]
        ($f:ident : $ring →+* $T) {$θ':ident : KLRWParams $T $Γ}
        ($hr:ident : ∀ $i:ident, IsUnit (($θ').r $i))
        ($ht:ident : ∀ $d:ident, IsUnit (($θ').t $d))
        ($hu:ident : ∀ $i:ident, IsUnit (($θ').u $i)) :
        ∃ ($ρ:ident $ρ':ident : KLRWRescaling $T $Γ)
          ($hρ:ident : ($ρ).IsCompatible (KLRWParams.map $f (KLRWParams.one $ring $Γ)) $θ'),
          ($ρ).IsInverse $ρ' ∧
          ∃ $R:ident : ProjectiveResolution (ModuleCat.of (KLRWAlg $θ' $P)
              (Submodule.span (KLRWAlg $θ' $P)
                {(Submodule.Quotient.mk (idemMorph $θ' $(mkIdent `cupObject)) :
                  KLRWAlg $θ' $P ⧸ (TwoSidedIdeal.span {violatedIdem $θ':term $P:term}).asIdeal)})),
            ($R).complex = leftChainComplex
              (((RawCertificate.toIdempotentSumComplexOfCheck (KLRWParams.one $ring $Γ) $P $cert
                $hc).map (KLRWCat.baseChange $f (KLRWParams.one $ring $Γ))).map
                  (KLRWCat.rescale $hρ)) :=
      RawCertificate.exists_projectiveResolution_of_isUnit $f
        (by first
          | exact SimpleGraph.isAcyclic_pathGraph _
          | exact isAcyclic_dynkinD (by decide)
          | exact isAcyclic_dynkinE (by decide))
        $hc $(mkIdent `checkDegreeZero_cert) ($(mkIdent `isExactAt_cert_baseChange) $f)
        $(mkIdent `cupObject_toList) $hr $ht $hu)

/-- The declarations `checkMinimal_cert`, `comp_leftDRestrict_eq_zero`,
`projectiveResolution_d_comp_eq_zero` and `projectiveResolution_extMk_bijective` of
`klrw_resolution`: the resolution is minimal. They hold if the certificate passes
`checkMinimal` at the non-acyclic states of its witnesses and reductions. The composition of
morphisms is written without the notation `≫`, which is scoped: the namespace `CategoryTheory`
need not be open where the command is used. -/
def resolutionMinimal (ctx : CheckSyntax) (hc : Term) : CommandElabM Command := do
  let (θ, P, cert) := (ctx.params, ctx.struct, ctx.cert)
  let complex ← ctx.complex hc
  let ideal ← ctx.cupIdeal
  let (n, i, j, f, φ) := (mkIdent `n, mkIdent `i, mkIdent `j, mkIdent `f, mkIdent `φ)
  let resolution := mkIdent `projectiveResolution
  let checkMinimal := mkIdent `checkMinimal_cert
  let dComp := mkIdent `projectiveResolution_d_comp_eq_zero
  let checks : Array Term := #[hc, mkIdent `checkDegreeZero_cert,
    mkIdent `hasWitnessesAtStates_baseStates, mkIdent `checkStateReductionChain_reductions,
    mkIdent `isValid_cupState, mkIdent `coversAllStates_baseStates_reductions, checkMinimal,
    mkIdent `cupObject_toList]
  `(
    /-- The certificate passes `checkMinimal` at the non-acyclic states of its witnesses and
    reductions: every component of the differential between two summands at such states passes
    through a violated state, or straightens to zero. This is a compiled evaluation: it depends
    on an axiom that `native_decide` adds for it. -/
    theorem $checkMinimal : checkMinimal $θ $P $cert (nonAcyclicStates $(mkIdent `baseStates)
        $(mkIdent `acyclicBaseStates) $(mkIdent `reductions)) = true := by
      native_decide

    /-- **The resolution is minimal.** Every `A`-linear map `φ` from the projective left
    module `P_n` of the complex of the certificate to `L = A e_X / A f A e_X` vanishes on the
    boundaries: the complex `Hom_A(P_•, L)` has zero differential
    (`KLRW/Certificate/Minimal.lean`). This depends on the `native_decide` axioms of
    `isExactAt_cert` and of `checkMinimal_cert`. -/
    theorem $(mkIdent `comp_leftDRestrict_eq_zero) {$n:ident : ℕ}
        ($φ:ident : leftModule $complex $n →ₗ[KLRWAlg $θ $P] $ideal) :
        $φ ∘ₗ leftDRestrict $complex $n = 0 :=
      RawCertificate.comp_leftDRestrict_eq_zero $checks* $φ

    /-- **The resolution is minimal**, for the complex of `projectiveResolution`: its
    differential, followed by any morphism to `L = A e_X / A f A e_X`, is zero. This depends on
    the `native_decide` axioms of `projectiveResolution` and of `checkMinimal_cert`. -/
    theorem $dComp ($i:ident $j:ident : ℕ)
        ($f:ident : ($resolution).complex.X $j ⟶ ModuleCat.of (KLRWAlg $θ $P) $ideal) :
        CategoryStruct.comp (($resolution).complex.d $i $j) $f = 0 :=
      RawCertificate.projectiveResolutionAt_d_comp_eq_zero $checks*
        $(mkIdent `isExactAt_cert) $i $j $f

    /-- **`Ext^n_A(L, L)` is `Hom_A(P_n, L)`**, for `L = A e_X / A f A e_X`: every morphism
    from the term of degree `n` of `projectiveResolution` to `L` is a cocycle, and its class
    (`ProjectiveResolution.extMk`) is a bijection onto `Ext^n_A(L, L)`. This depends on the
    `native_decide` axioms of `projectiveResolution` and of `checkMinimal_cert`. -/
    theorem $(mkIdent `projectiveResolution_extMk_bijective) ($n:ident : ℕ) :
        Function.Bijective fun $f:ident :
            ($resolution).complex.X $n ⟶ ModuleCat.of (KLRWAlg $θ $P) $ideal =>
          ($resolution).extMk $f ($n + 1) rfl ($dComp _ _ $f) :=
      RawCertificate.projectiveResolutionAt_extMk_bijective $checks*
        $(mkIdent `isExactAt_cert) $n)

/-- The declarations of `klrw_resolution` after the resolution: the grading of the complex, and
the statements that hold only for some certificates, each of them tried: linearity, the
self-dual shifts, the degree of the augmentation, minimality, and the resolution for all
parameters that are units. A statement that does not hold is left out; a message names it,
except for `isGradedComplex_deg`, which fails in every case with a repeated colour. -/
def resolutionCorollaries (ctx : CheckSyntax) (hc : Term) : CommandElabM Unit := do
  elabCommand (← resolutionGrading ctx hc)
  discard <| elabCommandIfValid (← resolutionLinear ctx hc)
  unless ← elabCommandIfValid (← resolutionStateOffset ctx hc) do
    logInfo "klrw_resolution: `isGradedComplex_stateOffset` is not stated, since the offsets \
      of the certificate are not the values of `stateOffset`"
  unless ← elabCommandIfValid (← resolutionAugmentation ctx hc) do
    logInfo "klrw_resolution: `projectiveResolution_π_f_zero_mem_grading` is not stated, since \
      the offset of the first summand is not `0`"
  unless ← elabCommandIfValid (← resolutionMinimal ctx hc) do
    logInfo "klrw_resolution: minimality (`comp_leftDRestrict_eq_zero`) is not stated, since \
      the certificate does not pass `checkMinimal`"
  unless ← elabCommandIfValid (← resolutionOfIsUnit ctx hc) do
    logInfo "klrw_resolution: `exists_projectiveResolution_of_isUnit` is not stated, since the \
      parameters are not `KLRWParams.one`, or the graph is not known to be acyclic"

/-- `klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"`
shows that the complex of the certificate of the proof `hc : cert.check θ P = true` is a
projective resolution. Here `st` is the state of the first summand of the certificate, the `Mᵢ`
are the namespaces of uses of `klrw_witnesses` or `klrw_families`, and the two JSON files, next
to the Lean file,
hold the reductions of the other states and the factorizations of the differential in degree
`0` (a file that is not JSON, or has no list `"reductions"` or `"factorizations"`, is an error
of the command). It declares, in the current namespace:

* `cupObject`: the object of the state `st`, and `cupObject_toList`: it is the object of the
  first summand;
* `factorizations`, `reductions`: the data of the two files;
* `baseStates`, `acyclicBaseStates`: the states of all witnesses;
* `isExactAt_cert`: the complexes of morphisms from all objects are exact;
* `exists_projectiveResolution`: the complex of projective left modules of the certificate is
  the complex of a projective resolution of the left ideal generated by `e_X` in `A / A f A`,
  where `X` is `cupObject` and `f` is the violated idempotent. This is the result. The
  resolution itself is `projectiveResolution`, with `projectiveResolution_complex`;
* `isExactAt_cert_baseChange`, `exists_projectiveResolution_baseChange`: the same over every
  commutative ring `T` with a homomorphism from the ring of the checks, for the KLRW algebra
  over `T` (`KLRW/Certificate/ResolutionBaseChange.lean`). No check is evaluated again;
* `isGradedComplex`: the complex is graded, with the generator of a summand in the degree
  "homological degree plus offset" (`KLRW/Certificate/GradedResolution.lean`).

The following statements hold only for some certificates. The command tries each of them, and
leaves out, with a message, those whose evaluation fails (no message for the first, which
fails for every certificate with a repeated colour):

* `offset_eq_zero`, `isGradedComplex_deg`: all offsets are `0`, so the module `P_n` of the
  complex is generated in degree `n`: the resolution is linear;
* `offset_eq_stateOffset`, `isGradedComplex_stateOffset`: the offset of every summand is
  `stateOffset` of its state, so `P_n` is generated in the degrees `n + stateOffset`;
* `offset_getElem_zero`, `projectiveResolution_π_f_zero_mem_grading`: the first summand has
  offset `0`, so the augmentation of `projectiveResolution` has degree `0`;
* `checkMinimal_cert`, `comp_leftDRestrict_eq_zero`, `projectiveResolution_d_comp_eq_zero`,
  `projectiveResolution_extMk_bijective`: the certificate passes `checkMinimal` at the
  non-acyclic states of its witnesses and reductions, so the resolution is minimal: every
  `A`-linear map from `P_n` to `L = A e_X / A f A e_X` vanishes on the boundaries, and
  `Ext^n_A(L, L)` is `Hom_A(P_n, L)` (`KLRW/Certificate/Minimal.lean`);
* `exists_projectiveResolution_of_isUnit`: the resolution over every commutative ring `T` with
  a homomorphism from the ring of the checks, for all parameters over `T` whose values are
  units (`KLRW/Certificate/ResolutionRescaling.lean`). This needs the parameters
  `KLRWParams.one` in the certificate and a graph that is `SimpleGraph.pathGraph n`,
  `dynkinD n` or `dynkinE n`. No check is evaluated again.

The checks `checkDegreeZero`, `checkStateReductionChain` and `coversAllStates` are evaluated in
compiled code: the theorems depend on the axioms that `native_decide` adds for them, and on
those of the witnesses. So is `cupObject_toList`, unless the kernel can evaluate the
certificate. The three statements on offsets and `checkMinimal_cert` are compiled evaluations
too (`offset_getElem_zero` unless the kernel can evaluate the certificate), and the statements
on the grading and on minimality depend on their axioms. -/
elab "klrw_resolution " "for " hc:term " at " st:term " from " "[" chunks:ident,* "]"
    " with " reductionFile:str factorizationFile:str : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  checkDataField "reductions" reductionFile
  checkDataField "factorizations" factorizationFile
  elabCommand (← resolutionExactness ctx hc st chunks.getElems reductionFile factorizationFile)
  elabCommand (← resolutionFirstSummand ctx)
  elabCommand (← resolutionStatement ctx hc)
  resolutionCorollaries ctx hc

/-- The script `scripts/name` in the directory `dir` or one of its parents. -/
partial def findScript (name : String) (dir : System.FilePath) : IO System.FilePath := do
  let script := dir / "scripts" / name
  if ← script.pathExists then return script
  match dir.parent with
  | some parent => if parent != dir then return ← findScript name parent
  | none => pure ()
  throw (IO.userError s!"cannot find scripts/{name} in a parent directory")

/-- Run the script `scripts/name` of the repository, found from the directory `dir`, with
`python3` and the arguments `args`, and return what it prints. It is an error if the script
fails, and the script is stopped if the elaboration is interrupted. No script is trusted: what
it writes is data for the checks. -/
def runScript (name : String) (dir : System.FilePath) (args : Array String) :
    CommandElabM String := do
  let script ← findScript name (← IO.FS.realPath dir)
  let args := #["-I", script.toString] ++ args
  let child ← IO.Process.spawn
    { cmd := "python3", args, stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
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
    IO.ofExcept out.get
  finally
    if (← exitCode.get).isNone then
      child.kill
      discard child.wait

/-- The files `stemNNN.json` in a list of file names, in order, for three digits `NNN`. -/
def numberedFiles (stem : String) (names : Array String) : Array String :=
  (names.filter fun f => f.length == stem.length + 8 && f.startsWith stem &&
    f.endsWith ".json" && ((f.toList.drop stem.length).take 3).all Char.isDigit).qsort (· < ·)

/-- The files `states_NNN.json` in a list of file names, in order. -/
def witnessFiles (names : Array String) : Array String := numberedFiles "states_" names

/-- The files `families_NNN.json` in a list of file names, in order. -/
def familyFiles (names : Array String) : Array String := numberedFiles "families_" names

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

/-- Run a solver on the export `source` of a complex, for the data directory `dir`: the
witnesses of exactness, the reductions and the factorizations. No solver is trusted: its output
is data for the checks.

For `families` and `modules` this is `scripts/klrw_families.py`: one witness for each family
of a covering of the states outside the cup class (`KLRW/Certificate/Family.lean`), a
comparison with the Koszul complex at the cup state, and reductions of the other states of the
cup class to the cup state; for `modules` with one family in each file. For `reductions` this
is `scripts/klrw_homotopy.py`: witnesses at base
states and reductions of the other states to these. The contracting homotopies are then
written modulo the dots (the option `--mod-dots` of the solver,
`KLRW/Certificate/HomotopyModDots.lean`), which makes the files several times smaller.

The solver writes into a new directory inside `dir`. Only when it has finished are its files
moved to `dir`, `reductions.json` last: `klrw_resolve` takes that file as the sign that the
data is complete. The solver is stopped if the elaboration is interrupted. -/
def runSolver (source dir : System.FilePath) (jobs : ℕ) (solver : Solver) :
    CommandElabM String := do
  let tmp := dir / s!".klrw-solver-{← IO.Process.getPID}-{← IO.monoMsNow}"
  IO.FS.createDirAll tmp
  try
    let out ← match solver with
      | .reductions =>
        runScript "klrw_homotopy.py" dir #[source.toString, "--all", "--reduce", "--jobs",
          toString jobs, "--json-dir", tmp.toString, "--chunk", "15", "--mod-dots"]
      | _ =>
        runScript "klrw_families.py" dir <| #[source.toString, "--jobs", toString jobs,
          "--json-dir", tmp.toString] ++ if solver == .modules then #["--chunk", "1"] else #[]
    let names := (← tmp.readDir).map (·.fileName)
    unless names.contains "reductions.json" && names.contains "factorizations.json" do
      throwError "the solver wrote no reductions or no factorizations"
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

/-- `klrw_resolve ... with modules`, for the data folder `dir` (the path `path`): have the
solver write the data, if there is none, and then have `scripts/klrw_families.py` write one
Lean module for each data file (`FamiliesNNN.lean`
with the command `klrw_families`, `StatesNNN.lean` with `klrw_witnesses`) and the module
`Resolution.lean` with the command `klrw_resolution`, unless `Resolution.lean` is there. These
are the modules below the current one, so the data folder must have the name of the Lean file.
They import the current module and use its declarations `hc` (the proof of the check of the
certificate) and `st` (the first state), and they declare in the current namespace what
`klrw_resolve` would. The command itself declares nothing: the theorems are those of the module
`Resolution`, which Lake builds after this one, with the checks of the data files in parallel
and each in a process of its own. -/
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
certificate of the proof `hc : cert.check θ P = true` is a projective resolution, where
`st` is the state of its first summand, from the data of the directory `Dir`, next to the Lean
file.

If the directory has no file `reductions.json`, the command first runs the solver
`scripts/klrw_families.py` (with `python3`) on `export.json`, the export of the same complex:
it writes one witness for each family of states of a covering
(`KLRW/Certificate/Family.lean`). This can take long, and `from "export.json" using n` lets it
use `n` processes. With `from "export.json" with reductions` (before `using n`) the command
runs the solver `scripts/klrw_homotopy.py` instead, which writes witnesses at base states and
reductions of the other states; its files are larger and its checks take longer.
`with families` names the default. The part `from "export.json"` can be left out when the data
exist, and then the command never starts a solver: it reads the files of both kinds that the
directory holds. No solver is trusted.

With `from "export.json" with modules` the command checks no witness and declares nothing: it
has the solver of family witnesses write the data, if there is none, and then one Lean module
for each data file and the module `Resolution` with the theorems, in the directory `Dir`,
which must have the name of the Lean file (`resolveAsModules`). Lake then checks the data files
in parallel, each in a process of its own, when it builds `Resolution`. This is the way for a
case whose witnesses are too large for one process (10 strands). `hc` and `st` must then be
names of declarations.

The command then uses `klrw_witnesses` for each file `states_NNN.json` of the directory, in the
namespace `StatesNNN`, `klrw_families` for each file `families_NNN.json`, in the namespace
`FamiliesNNN`, and `klrw_resolution`: see there for the declarations, of which
`exists_projectiveResolution` is the result, and for the `native_decide` axioms that they
depend on. -/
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

/-- The name of the case and the state of the first summand of an export. -/
def exportCaseAndState (text : String) : Except String (String × String) := do
  let j ← Json.parse text
  let some first := (← (← j.getObjVal? "summands").getArr?)[0]?
    | throw "the complex has no summands"
  return (← (← j.getObjVal? "case").getStr?, ← (← first.getObjVal? "state").getStr?)

/-- `klrw_complex "complex.json" for "A2_w1" at "W1 V1 V2 W2"` makes sure that the file
`complex.json` (the name is relative to the Lean file) exists: if it does not, the command
runs the script `scripts/klrw_complex.py` (with `python3`), which computes a complex of
projective modules for the Dynkin diagram of the case `A2_w1` (type `A`, rank `2`; the types
`A`, `D` and `E` are known) and the state `W1 V1 V2 W2` of the summand in degree `0`, and writes it
in the format of the exports of `klrw_project`. In a state, `Wc` is a red strand labeled by the
fundamental weight `ω_c`, and `Vc` is a black strand of the colour `c`, counted from `1`. If
the file exists, it must be the complex of this case at this state, and it is left as it is.

The script chooses between two methods. The fast one (the linear strand, with divided-power
idempotents) treats states in which every colour occurs at most twice, and not all of them:
not a state with two neighbouring strands of the same colour, for example, and not a state
whose strands have more than 250000 arrangements (2000000 if no colour is repeated), which
leaves all such states with at most 8 strands, the cup states with 9, and the three cup states
with 10 in which no colour occurs three times. For every other state the script uses its
general method (`scripts/klrw_brane.py`, after `standard_ebranes` of `klrw_project`): the state
must then be the cup state of a minuscule fundamental weight (a red strand `ω`, black strands
along a path from `ω` to the lowest weight, a red strand labeled by the dual weight), and the
complex
has `dim V(ω) · 2 ^ n` summands `A e_Y` for `n` black strands. **The general method is slow**,
and this command waits for it: it took under a second for `sl₄` and `ω₂` and a minute for
`so₈` and `ω₁` (512 summands), and it did not get past its first steps for `sl₆` and `ω₃`
(10240 summands) in half an hour. For type `E` it will not finish. A state that neither method
treats stops the script, and its message is the error of this command.

The command declares nothing and proves nothing, and the script is not trusted: the file is
read and checked by `klrw_certificate`, and that its complex is a projective resolution is
what `klrw_resolve` proves, or fails to. The command `klrw_case?`
(`KLRW/Certificate/CaseCommand.lean`) writes the statement of the case from the file. The data
that `klrw_resolve` keeps in its folder belongs to one complex: if the file is deleted and the
script writes a different one, delete that data too. -/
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
