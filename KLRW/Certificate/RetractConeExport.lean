/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RetractCommand
public import KLRW.Certificate.RetractCone

/-! # Reading the blocks of a cone over retracts of cubes

`retractBlockOfExport` reads the four raw matrices of a block (`KLRW.Certificate.RetractBlock`) from
a JSON file written by untrusted code. The tests of `KLRW/Certificate/RetractCone.lean` are about
the matrices that were read, so nothing is proved about the reader.

## Format of the file

An object with the fields `"inclusion"`, `"retraction"`, `"homotopy"` and `"leading"`, four lists of
components in the format of `KLRW/Certificate/RetractCommand.lean`. The sources of `"inclusion"` and
`"leading"` and the targets of `"retraction"` are indices of summands of the complex; the other
sources and targets are indices of summands of the cube (`KLRW.Certificate.RetractBlock`).

**Errors of the reader.** A field that is missing or cannot be read gives the matrix `[]`, without a
message. For `"inclusion"` and `"retraction"` the tests of the block then fail, unless the
idempotents of the block are zero and the idempotent of the state is a boundary of the cube, that
is, unless the standard module is zero. For `"homotopy"` and `"leading"` the tests can still
succeed, namely if no witness is needed. If they fail, `rawMatrixOfExport?` gives the message of the
reader.
-/

@[expose] public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

variable {S₀ S V : Type} [FromJson S] [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ 2}

/-- The block of the complex `cert` with the summands `lo, …, hi - 1`, as a retract of the cube
`cube` of the state `state`: the four matrices are read from the JSON text `s`. -/
def retractBlockOfExport (decV : ℕ → Option V) (φ : S₀ → S) (cert : RawCertificate S V 2)
    (cube : RawCertificate S₀ V 2) (state : KLRWObject P) (lo hi : ℕ) (s : String) :
    RetractBlock S₀ S P where
  state := state
  cube := cube
  lo := lo
  hi := hi
  inclusion := rawMatrixOfExport decV cert "inclusion" s
  retraction := rawMatrixOfExport decV (cube.mapCoeff φ) "retraction" s
  homotopy := rawMatrixOfExport decV (cube.mapCoeff φ) "homotopy" s
  leading := rawMatrixOfExport decV cert "leading" s

end KLRW.Certificate
