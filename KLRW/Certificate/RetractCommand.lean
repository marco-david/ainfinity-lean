/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Retract

/-! # Reading the maps of a retraction of certificate complexes

`klrw_retraction "maps.json" from certM to certT` reads two raw matrices `f` and `g`, written by
untrusted code (`scripts/klrw_retract.py`), between the summands of two certificates. The
tests of `KLRW/Certificate/Retract.lean` are about the matrices that were read, so nothing is proved
about the reader.

## Format of the file

An object with the fields `"f"` and `"g"`, two lists of objects with the fields `"src"`, `"tgt"` and
`"element"`. The numbers `"src"` and `"tgt"` are the indices of summands, counted from `0`, in the
lists of the certificates: from `certM` to `certT` for `"f"`, and from `certT` to `certM` for `"g"`.
An element has the format of an element of an export (`KLRW/Certificate/Export.lean`), and its words
start at the state of the summand `"src"`. The monomial `"laurent"` in the parameters is not read,
as for the components of the differential.

A module that uses the command needs `meta import KLRW.Certificate.RetractCommand`, the
`meta import`s that `klrw_certificate` needs, and a `meta import` of the module of each
certificate that it does not declare itself: the command evaluates both certificates.
-/

public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

variable {S V : Type} [FromJson S] [DecidableEq V] {numRed : ℕ}

/-- Read the raw matrix in the field `key` of a JSON file, whose sources are the summands of `cert`,
or an error message. -/
def rawMatrixOfExport? (decV : ℕ → Option V) (cert : RawCertificate S V numRed) (key s : String) :
    Except String (RawMatrix S V numRed) := do
  (← (← (← Json.parse s).getObjVal? key).getArr?).toList.mapM fun x => do
    let src ← (← x.getObjVal? "src").getNat?
    let some summand := cert.summands[src]? | throw s!"there is no summand {src}"
    let terms ← exportEltOfJson? (numRed := numRed) decV (← x.getObjVal? "element")
    pure ⟨src, ← (← x.getObjVal? "tgt").getNat?, rawEltOfTerms id summand.state terms⟩

/-- The raw matrix in the field `key` of a JSON file, whose sources are the summands of `cert`. A
file that cannot be read gives the matrix `[]`, which does not pass `checkRetraction` for a complex
that is not zero. -/
def rawMatrixOfExport (decV : ℕ → Option V) (cert : RawCertificate S V numRed) (key s : String) :
    RawMatrix S V numRed :=
  (rawMatrixOfExport? decV cert key s).toOption.getD []

end KLRW.Certificate

end

public meta section

namespace KLRW.Certificate

open Lean Elab Command

/-- `klrw_retraction "maps.json" from certM to certT` reads the two raw matrices of the JSON file
`maps.json` (the file name is relative to the Lean file). It declares, in the current namespace:

* `f`: the raw matrix from the summands of `certM` to those of `certT`;
* `g`: the raw matrix from the summands of `certT` to those of `certM`.

It proves nothing about them: `checkRetraction θ P certM certT f g` is the test that `certM` is a
retract of `certT` by `f` and `g`. A file that cannot be read is an error. -/
elab "klrw_retraction " file:str " from " certM:term " to " certT:term : command => do
  checkDataField "f" file
  checkDataField "g" file
  let (ring, n, numRed) ← liftTermElabM do
    let type ← instantiateMVars (← Meta.inferType (← Term.elabTermAndSynthesize certM none))
    let (``RawCertificate, #[S, V, numRed]) := (← Meta.whnfR type).getAppFnArgs
      | throwError "{certM} is not a certificate"
    return (← termOfExpr S, Syntax.mkNatLit (← numVerticesOfType V),
      Syntax.mkNatLit (← natOfExpr numRed))
  for (key, cert) in [("f", certM), ("g", certT)] do
    -- the reader needs the certificate itself, so this evaluates a command, unlike `checkReader`
    let errors ← elabCommandOrErrors (← `(#eval show IO Unit from IO.ofExcept <|
      ((rawMatrixOfExport? (finOfNat? $n) $cert $(Syntax.mkStrLit key) (include_str $file) :
        Except String (RawMatrix $ring (Fin $n) $numRed)).map fun _ => ()).mapError fun e =>
          $(Syntax.mkStrLit s!"{file.getString}: ") ++ e))
    unless errors.isEmpty do throwError MessageData.joinSep errors "\n"
  elabCommand (← `(
    /-- The map from the first certificate to the second one, read from the field `"f"` of the data
    file. -/
    def $(mkIdent `f) : RawMatrix $ring (Fin $n) $numRed :=
      rawMatrixOfExport (finOfNat? $n) $certM "f" (include_str $file)

    /-- The map from the second certificate to the first one, read from the field `"g"` of the data
    file. -/
    def $(mkIdent `g) : RawMatrix $ring (Fin $n) $numRed :=
      rawMatrixOfExport (finOfNat? $n) $certT "g" (include_str $file)))

end KLRW.Certificate
