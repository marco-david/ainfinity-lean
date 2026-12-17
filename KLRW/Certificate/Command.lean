/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Export
public import Lean.Elab.Command
public import Lean.Elab.BuiltinNotation
public import Lean.PrettyPrinter

/-! # Commands that assemble the projective resolution of a certificate

A certificate of a resolution consists of a complex, exported by `klrw_project`, and of data
files written by untrusted code (`scripts/klrw_homotopy.py`): witnesses of exactness at the base
states, reductions of the other states, and factorizations of the differential in degree `0`.
The commands of this file read these files and state and prove the theorems that
`KLRW/Certificate/Resolution.lean` and `KLRW/Certificate/StateReduction.lean` need. The type of
vertices is `Fin n` throughout.

* `klrw_certificate "export.json" for P with θ` reads the complex. It defines `cert` and proves
  `check_cert : cert.check θ P fuel = true`.

The other commands take such a proof `hc`, and read the certificate, the parameters, the
structure and the fuel from its type.

* `klrw_resolve for hc at st in "Dir" from "export.json"` does everything else: it runs the
  solver if the directory `Dir` has no data yet, and then uses the next two commands. It
  defines the projective resolution `projectiveResolution`.
* `klrw_witnesses "states.json" for hc` reads a file of witnesses. It defines `witnesses`, the
  lists `states` and `acyclic` of their states, and proves
  `isExactAtStates : cert.IsExactAtStates hc states acyclic`.
* `klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"`
  takes the namespaces `Mᵢ` of `k` uses of `klrw_witnesses` and the state `st` of the first
  summand. It defines, among others, `isExactAt_cert` and `projectiveResolution`.

A small case needs `klrw_resolve` only (`KLRW/Certificate/Sl4Omega2/Resolution.lean`). For a
large one, each file of witnesses gets a module of its own with `klrw_witnesses`, so that Lake
checks them in parallel, and a last module uses `klrw_resolution`; the solver writes these
modules (`--lean-prefix`). File names are relative to the Lean file.

The commands declare their names in the current namespace, so each use needs a namespace of its
own.

**The checks are evaluated in compiled code** (`native_decide`): every theorem that these
commands prove, and every declaration that depends on one, depends on an axiom that
`native_decide` adds for it, that is, on the correctness of the Lean compiler. The module that
uses the commands needs `meta import`s of this file and of the files that define the
certificate, the parameters and the structure.

Lake does not track the data files: a module is rebuilt when its source changes, not when its
data does. The modules that the solver writes record a hash of their data for this reason.
-/

public section

namespace KLRW.Certificate

open Lean Elab Command Meta KLRW.Straightening CategoryTheory

/-- The parts of the type `cert.check θ P fuel = true` of a proof, as syntax for the
declarations that the commands generate. -/
meta structure CheckSyntax where
  /-- The coefficient ring. -/
  ring : Term
  /-- The number `n` of vertices: the type of vertices is `Fin n`. -/
  numVertices : ℕ
  /-- The number of red strands. -/
  numRed : ℕ
  /-- The parameters `θ`. -/
  params : Term
  /-- The KLRW structure `P`. -/
  struct : Term
  /-- The fuel of the straightening. -/
  fuel : Term
  /-- The certificate. -/
  cert : Term

/-- Syntax for an expression: a constant by its name, and any other expression with its type,
so that the syntax elaborates to the expression again. -/
meta def termOfExpr (e : Expr) : MetaM Term := do
  if let .const n _ := e then return mkCIdent n
  `(($(← PrettyPrinter.delab e) : $(← PrettyPrinter.delab (← inferType e))))

/-- A natural number literal as a number. -/
meta def natOfExpr (e : Expr) : MetaM ℕ := do
  let e ← instantiateMVars e
  if let some n := e.nat? then return n
  let some n := (← whnf e).rawNatLit? | throwError "{e} is not a numeral"
  return n

/-- Read the parts of the type of a proof of `cert.check θ P fuel = true`. -/
meta def CheckSyntax.ofProof (hc : Term) : TermElabM CheckSyntax := do
  let e ← Term.elabTerm hc none
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars (← inferType e)
  let some (_, lhs, _) := type.eq? | throwError "{hc} does not prove an equation"
  let (``RawCertificate.check, #[S, V, numRed, _, _, _, _, _, _, θ, P, fuel, cert]) :=
    lhs.getAppFnArgs | throwError "{hc} does not prove `cert.check θ P fuel = true`"
  let some n := (← whnfR V).app1? ``Fin | throwError "the type {V} of vertices is not `Fin n`"
  let numVertices ← natOfExpr n
  let numRed ← natOfExpr numRed
  return ⟨← PrettyPrinter.delab S, numVertices, numRed, ← termOfExpr θ, ← termOfExpr P,
    ← termOfExpr fuel, ← termOfExpr cert⟩

/-- The coefficient ring, the number `n` of vertices (the type of vertices is `Fin n`) and the
number of red strands of parameters `θ : KLRWParams S Γ` and a structure
`P : KLRWStructure Γ numRed`. -/
meta def ringAndSizes (θ P : Term) : TermElabM (Term × ℕ × ℕ) := do
  let eθ ← Term.elabTerm θ none
  let eP ← Term.elabTerm P none
  Term.synthesizeSyntheticMVarsNoPostponing
  let (``KLRWParams, #[_, S, _]) := (← whnfR (← instantiateMVars (← inferType eθ))).getAppFnArgs
    | throwError "{θ} is not of type `KLRWParams S Γ`"
  let (``KLRWStructure, #[V, _, numRed]) :=
    (← whnfR (← instantiateMVars (← inferType eP))).getAppFnArgs
    | throwError "{P} is not of type `KLRWStructure Γ numRed`"
  let some n := (← whnfR V).app1? ``Fin | throwError "the type {V} of vertices is not `Fin n`"
  return (← PrettyPrinter.delab S, ← natOfExpr n, ← natOfExpr numRed)

/-- The number of summands of the complex of an export of `klrw_project`. -/
meta def exportSummandCount (text : String) : Except String ℕ := do
  return (← (← (← Json.parse text).getObjVal? "summands").getArr?).size

/-- `klrw_certificate "export.json" for P with θ` reads the complex of the export
`export.json` of `klrw_project` (the file name is relative to the Lean file) as a certificate
for the KLRW structure `P` and the parameters `θ`, and checks it. The type of vertices must be
`Fin n`, and the coefficients of the export must lie in the ring of `θ`. It declares, in the
current namespace:

* `cert`: the certificate (`certificateOfExport`), and `fuel`, the fuel of the straightening;
* `cert_summands_length`: the number of summands of the certificate;
* `check_cert : cert.check θ P fuel = true`;
* `complex`: the chain complex of formal direct summands of the KLRW category.

The two theorems are compiled evaluations: each depends on an axiom that `native_decide` adds
for it, and so does `complex`. -/
elab "klrw_certificate " file:str " for " P:term " with " θ:term : command => do
  let (ring, numVertices, numRed) ← liftTermElabM (ringAndSizes θ P)
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot find the directory of the source file"
  let count ← IO.ofExcept (exportSummandCount (← IO.FS.readFile (dir / file.getString)))
  let n := Syntax.mkNatLit numVertices
  let numRed := Syntax.mkNatLit numRed
  let cert := mkIdent `cert
  let fuel := mkIdent `fuel
  let check := mkIdent `check_cert
  elabCommand (← `(
    /-- The certificate: the complex of the export of `klrw_project`. -/
    def $cert : RawCertificate $ring (Fin $n) $numRed :=
      certificateOfExport (finOfNat? $n) (include_str $file)

    /-- The fuel for each straightening. -/
    def $fuel : ℕ := 100000

    /-- The number of summands of the certificate. This is a compiled evaluation: it depends on
    an axiom that `native_decide` adds for it. -/
    theorem $(mkIdent `cert_summands_length) :
        ($cert).summands.length = $(Syntax.mkNatLit count) := by
      native_decide

    /-- The certificate passes the check: its summands are idempotents, its components are
    homogeneous morphisms between them, and the differential squares to zero. This is a
    compiled evaluation: it depends on an axiom that `native_decide` adds for it. -/
    theorem $check : RawCertificate.check $θ $P $fuel $cert = true := by native_decide

    /-- The complex of the certificate as a chain complex of formal direct summands of the KLRW
    category. It depends on the `native_decide` axiom of `check_cert`. -/
    noncomputable def $(mkIdent `complex) :
        ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat $θ $P))) ℕ :=
      RawCertificate.toChainComplexOfCheck $θ $P $fuel $cert $check))

/-- The states of the witnesses of a JSON file of witnesses (`KLRW/Certificate/Json.lean`), as
lists of integers: the states of the contracting homotopies, and the states of the comparisons
with the Koszul complex. -/
meta def witnessStrands (text : String) : Except String (List (List ℤ) × List (List ℤ)) := do
  let objects ← (← (← Json.parse text).getObjVal? "states").getArr?
  let strands (kind : String) : Except String (List (List ℤ)) :=
    (objects.toList.filter fun o => (o.getObjVal? "kind" >>= Json.getStr?) == .ok kind).mapM
      fun o => do (← (← o.getObjVal? "strands").getArr?).toList.mapM Json.getInt?
  return (← strands "homotopy", ← strands "comparison")

/-- Syntax for a list of states, each a list of integers: `i ≥ 0` is the black strand labeled by
the vertex `i`, and `-(m + 1)` is the red strand `m`. -/
meta def stateListTerm (states : List (List ℤ)) : CommandElabM Term := do
  let strand (i : ℤ) : CommandElabM Term :=
    if 0 ≤ i then `(StrandData.black $(Syntax.mkNatLit i.toNat))
    else `(StrandData.red $(Syntax.mkNatLit (-i - 1).toNat))
  let states ← states.toArray.mapM fun st => do `([$(← st.toArray.mapM strand),*])
  `([$states,*])

/-- `klrw_witnesses "states.json" for hc` reads the witnesses of exactness of the JSON file
`states.json`, next to the Lean file, for the certificate of the proof
`hc : cert.check θ P fuel = true`. It declares, in the current namespace:

* `witnesses`: the witnesses of the file;
* `states`, `acyclic`: the states of the witnesses, and the states of those that are
  contracting homotopies, as explicit lists;
* `isExactAtStates : cert.IsExactAtStates hc states acyclic`.

The theorem evaluates `checkStateWitnesses` in compiled code: it depends on an axiom that
`native_decide` adds for it. -/
elab "klrw_witnesses " file:str " for " hc:term : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot find the directory of the source file"
  let (homotopies, comparisons) ←
    IO.ofExcept (witnessStrands (← IO.FS.readFile (dir / file.getString)))
  let ring := ctx.ring
  let n := Syntax.mkNatLit ctx.numVertices
  let numRed := Syntax.mkNatLit ctx.numRed
  let witnesses := mkIdent `witnesses
  let states := mkIdent `states
  let acyclic := mkIdent `acyclic
  elabCommand (← `(
    /-- The witnesses of exactness of the data file. -/
    def $witnesses : List (RawStateWitness $ring (Fin $n) $numRed) :=
      witnessesOfString (finOfNat? $n) (include_str $file)

    /-- The states of the witnesses. -/
    def $states : List (List (StrandData (Fin $n) $numRed)) :=
      $(← stateListTerm (homotopies ++ comparisons))

    /-- The states of the witnesses that are contracting homotopies. -/
    def $acyclic : List (List (StrandData (Fin $n) $numRed)) := $(← stateListTerm homotopies)

    /-- The complexes of morphisms are exact at the states of the witnesses. The check of the
    witnesses is a compiled evaluation: this depends on an axiom that `native_decide` adds for
    it. -/
    theorem $(mkIdent `isExactAtStates) :
        RawCertificate.IsExactAtStates _ $hc $states $acyclic :=
      RawCertificate.isExactAtStates_of_checkStateWitnesses $hc (ws := $witnesses)
        (by native_decide)))

/-- `klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"`
assembles the projective resolution of the certificate of the proof
`hc : cert.check θ P fuel = true`. Here `st` is the state of the first summand of the
certificate, the `Mᵢ` are the namespaces of uses of `klrw_witnesses`, and the two JSON files,
next to the Lean file, hold the reductions of the other states and the factorizations of the
differential in degree `0`. It declares, in the current namespace:

* `cupObject`: the object of the state `st`, and `cupObject_toList`: it is the object of the
  first summand;
* `factorizations`, `reductions`: the data of the two files;
* `baseStates`, `acyclicBaseStates`: the states of all witnesses;
* `isExactAt_cert`: the complexes of morphisms from all objects are exact;
* `projectiveResolution`: the complex of projective left modules of the certificate is a
  projective resolution of the left ideal generated by `e_X` in `A / A f A`, where `X` is
  `cupObject` and `f` is the violated idempotent; and `projectiveResolution_complex`.

The checks `checkDegreeZero`, `checkStateReductionChain` and `coversAllStates` are evaluated in
compiled code: the theorems depend on the axioms that `native_decide` adds for them, and on
those of the witnesses. -/
elab "klrw_resolution " "for " hc:term " at " st:term " from " "[" chunks:ident,* "]"
    " with " reductionFile:str factorizationFile:str : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  let (ring, θ, P, fuel, cert) := (ctx.ring, ctx.params, ctx.struct, ctx.fuel, ctx.cert)
  let n := Syntax.mkNatLit ctx.numVertices
  let numRed := Syntax.mkNatLit ctx.numRed
  let field (c : Ident) (x : Name) : Ident := mkIdentFrom c (c.getId ++ x)
  let pairs ← chunks.getElems.mapM fun c => `(($(field c `states), $(field c `acyclic)))
  let exact ← chunks.getElems.foldrM (init := ← `(fun _ h => nomatch h)) fun c proof =>
    `(List.forall_mem_cons.2 ⟨$(field c `isExactAtStates), $proof⟩)
  let isValid := mkIdent `isValid_cupState
  let cupObject := mkIdent `cupObject
  let factorizations := mkIdent `factorizations
  let reductions := mkIdent `reductions
  let baseChunks := mkIdent `baseChunks
  let baseStates := mkIdent `baseStates
  let acyclicBaseStates := mkIdent `acyclicBaseStates
  let checkDegreeZero := mkIdent `checkDegreeZero_cert
  let isExactAtStates := mkIdent `isExactAtStates_baseStates
  let checkChain := mkIdent `checkStateReductionChain_reductions
  let covers := mkIdent `coversAllStates_baseStates_reductions
  let isExactAt := mkIdent `isExactAt_cert
  let toList := mkIdent `cupObject_toList
  let resolution := mkIdent `projectiveResolution
  elabCommand (← `(
    /-- The state of the first summand of the certificate is a state of the structure. -/
    theorem $isValid : RawState.IsValid $P $st = true := by decide +kernel

    /-- The object of the first summand of the certificate. -/
    def $cupObject : KLRWObject $P := KLRWObject.ofList $st $isValid

    /-- The factorizations through violated states of the entries of the differential from
    degree `1` to degree `0`, read from the data file. -/
    def $factorizations : List (RawElt $ring (Fin $n) $numRed) :=
      factorizationsOfString (finOfNat? $n) (include_str $factorizationFile)

    /-- The certificate passes `checkDegreeZero`. This is a compiled evaluation: it depends on
    an axiom that `native_decide` adds for it. -/
    theorem $checkDegreeZero : checkDegreeZero $θ $P $fuel $cert $factorizations = true := by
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

    /-- The complexes of morphisms are exact at the base states. This depends on the
    `native_decide` axioms of the modules of witnesses. -/
    theorem $isExactAtStates :
        RawCertificate.IsExactAtStates _ $hc $baseStates $acyclicBaseStates :=
      RawCertificate.IsExactAtStates.flatMap (chunks := $baseChunks) $exact

    /-- The chain of reductions passes `checkStateReductionChain`, starting from the base
    states. This is a compiled evaluation: it depends on an axiom that `native_decide` adds for
    it. -/
    theorem $checkChain :
        checkStateReductionChain $θ $P $fuel (Std.HashSet.ofList $acyclicBaseStates)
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
    theorem $isExactAt (Y : KLRWObject $P) : RawCertificate.IsExactAt $hc Y :=
      isExactAt_of_checkStateReductions $isExactAtStates $checkChain $isValid $covers Y

    /-- The first summand of the certificate sits at the state `st`. If the kernel cannot
    evaluate the certificate (one that is read from a file), this is a compiled evaluation, and
    depends on an axiom that `native_decide` adds for it. -/
    theorem $toList : ($cupObject).toList =
        (($cert).summands[0]'(length_pos_of_checkDegreeZero $checkDegreeZero)).state := by
      rw [$cupObject:ident, KLRWObject.toList_ofList]
      first | decide +kernel | native_decide

    /-- **The projective resolution of the certificate.** The complex of projective left
    modules of the certificate is a projective resolution of the left ideal generated by `e_X`
    in `A / A f A`, for the object `X = cupObject` and the violated idempotent `f`. This depends
    on `native_decide` axioms: those of `isExactAt_cert` and of `checkDegreeZero_cert`, and
    those of `cupObject_toList` and of the check of the certificate, if they have any. -/
    noncomputable def $resolution :
        ProjectiveResolution (ModuleCat.of (KLRWAlg $θ $P)
          (Submodule.span (KLRWAlg $θ $P)
            {(Submodule.Quotient.mk (idemMorph $θ $cupObject) :
              KLRWAlg $θ $P ⧸ (TwoSidedIdeal.span {violatedIdem $θ:term $P:term}).asIdeal)})) :=
      RawCertificate.projectiveResolutionAt $hc $checkDegreeZero $isExactAt $toList

    /-- The complex of `projectiveResolution` is the complex of projective left modules of the
    certificate. -/
    theorem $(mkIdent `projectiveResolution_complex) : ($resolution).complex =
        leftChainComplex (RawCertificate.toIdempotentSumComplexOfCheck $θ $P $fuel $cert $hc) :=
      RawCertificate.projectiveResolutionAt_complex $hc $checkDegreeZero $isExactAt _))

/-- The script of the solver, `scripts/klrw_homotopy.py`, in the directory `dir` or one of its
parents. -/
meta partial def findSolver (dir : System.FilePath) : IO System.FilePath := do
  let script := dir / "scripts" / "klrw_homotopy.py"
  if ← script.pathExists then return script
  match dir.parent with
  | some parent => if parent == dir then throw (.userError "no solver") else findSolver parent
  | none => throw (IO.userError "cannot find scripts/klrw_homotopy.py")

/-- Run the solver `scripts/klrw_homotopy.py` on the export `source` of a complex. It writes the
witnesses at the base states, the reductions and the factorizations into the directory `dir`.
The solver is not trusted: its output is data for the checks. -/
meta def runSolver (source dir : System.FilePath) (jobs : ℕ) : IO String := do
  let script ← findSolver (← IO.FS.realPath (dir.parent.getD "."))
  let out ← IO.Process.output { cmd := "python3", args := #["-I", script.toString,
    source.toString, "--all", "--reduce", "--jobs", toString jobs, "--json-dir", dir.toString,
    "--chunk", "15"] }
  if out.exitCode != 0 then
    throw (IO.userError s!"the solver failed with exit code {out.exitCode}:\n{out.stderr}")
  return out.stdout

/-- The files `states_NNN.json` of a directory, in order. -/
meta def witnessFiles (dir : System.FilePath) : IO (Array String) := do
  let names := (← dir.readDir).map (·.fileName)
  return (names.filter fun f => f.startsWith "states_" && f.endsWith ".json").qsort (· < ·)

/-- `klrw_resolve for hc at st in "Dir" from "export.json"` produces the projective resolution of
the certificate of the proof `hc : cert.check θ P fuel = true`, where `st` is the state of its
first summand, from the data of the directory `Dir`, next to the Lean file.

If the directory has no file `reductions.json`, the command first runs the solver
`scripts/klrw_homotopy.py` (with `python3`) on `export.json`, the export of the same complex
by `klrw_project`; this can take long, and `from "export.json" using n` lets it use `n`
processes. The part `from "export.json"` can be left out when the data exist. The solver is not
trusted.

The command then uses `klrw_witnesses` for each file `states_NNN.json` of the directory, in the
namespace `StatesNNN`, and `klrw_resolution`: see there for the declarations and for the
`native_decide` axioms that they depend on. -/
syntax "klrw_resolve " "for " term " at " term " in " str (" from " str (" using " num)?)? :
  command

@[inherit_doc commandKlrw_resolveFor_At_In_From_Using_]
elab_rules : command
  | `(klrw_resolve for $hc at $st in $dir $[from $source $[using $jobs]?]?) => do
  let some srcDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "cannot find the directory of the source file"
  let path := srcDir / dir.getString
  unless ← (path / "reductions.json").pathExists do
    let some source := source | throwError "no data in {path}: give the export with `from`"
    IO.FS.createDirAll path
    let jobs := ((jobs.getD none).map (·.getNat)).getD 1
    logInfo (← runSolver (srcDir / source.getString) path jobs)
  let files ← witnessFiles path
  let chunks := files.map fun f =>
    mkIdent (.mkSimple ("States" ++ String.ofList ((f.toList.drop 7).take 3)))
  for f in files, c in chunks do
    let file := Syntax.mkStrLit (dir.getString ++ "/" ++ f)
    elabCommand (← `(namespace $c klrw_witnesses $file for $hc end $c))
  let reductions := Syntax.mkStrLit (dir.getString ++ "/reductions.json")
  let factorizations := Syntax.mkStrLit (dir.getString ++ "/factorizations.json")
  elabCommand (← `(klrw_resolution for $hc at $st from [$chunks,*]
    with $reductions $factorizations))

end KLRW.Certificate
