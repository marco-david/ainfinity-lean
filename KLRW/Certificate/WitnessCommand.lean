/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CommandSyntax
public meta import KLRW.Certificate.Export
public meta import Lean.Elab.Command

/-! # Commands that read and check a certificate and witnesses of exactness

* `klrw_certificate "complex.json" for P with θ`: read a complex as `cert`, and prove
  `check_cert : cert.check θ P = true`;
* `klrw_witnesses "states.json" for hc`: check witnesses of exactness at single states;
* `klrw_families "families.json" for hc`: check contracting homotopies for families of states.

The checks are compiled evaluations: the theorems that the commands declare depend on axioms that
`native_decide` adds for them. `KLRW/Certificate/Command.lean` is an overview of all commands, with
the imports that a module needs to use them.
-/

public meta section

namespace KLRW.Certificate

open Lean Elab Command Meta KLRW.Straightening CategoryTheory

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

The certificate is the complex at the parameters `1`: the monomials in the parameters that the
export gives are not read (`KLRW/Certificate/Export.lean`). So `θ` is meant to be
`KLRWParams.one S Γ`. The export does not say which structure it is for: the check shows that the
states of the summands are states of `P`.

The two theorems are compiled evaluations: each depends on an axiom that `native_decide` adds
for it, and so does `complex`. -/
elab "klrw_certificate " file:str " for " P:term " with " θ:term : command => do
  let (ring, numVertices, numRed) ← liftTermElabM (ringAndSizes θ P)
  let count ← ofReadResult file.getString
    (dataFieldSize "summands" (← readDataFile file.getString))
  checkReader ring file fun S _ text =>
    discard (certificateOfExport? (S := S) (numRed := numRed) (finOfNat? numVertices) text)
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
  checkReader ctx.ring file fun S _ text =>
    discard (witnessesOfString? (S := S) (numRed := ctx.numRed) (finOfNat? ctx.numVertices) text)
  let ring := ctx.ring
  let (n, numRed) := ctx.sizeLits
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

The check `checkFamilyWitnessesWithShapes` is a compiled evaluation: the theorem depends on an
axiom that `native_decide` adds for it. -/
elab "klrw_families " file:str " for " hc:term : command => do
  let ctx ← liftTermElabM (CheckSyntax.ofProof hc)
  let shapeData ← ofReadResult file.getString (familyShapes (← readDataFile file.getString))
  checkReader ctx.ring file fun S _ text =>
    discard (familiesOfString? (S := S) (numRed := ctx.numRed) (finOfNat? ctx.numVertices) text)
  let shapeTerms ← shapeData.toArray.mapM fun (blocks, st) => do
    `({ blocks := [$(blocks.toArray.map Syntax.mkNatLit),*],
        state := $(← stateTerm ctx.numVertices ctx.numRed st), entries := [] })
  let ring := ctx.ring
  let (n, numRed) := ctx.sizeLits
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

end KLRW.Certificate
