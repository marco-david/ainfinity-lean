/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ExportChunks

/-! # The case `A3, w2, cone of cubes` in chunks: components of the block 4

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components are functions, so that compiled code reads a file only when a test asks for its
chunk. A file that cannot be read gives no components.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:
`3c8660182a8104e2dbb05c97d2fadfcf1d23776e147f5ef75f7b7461e5e2276a`
`05e5b007e9e88a740753a00b153f92dbeff965f313db7825a2be4a6c124839db`
`e83fbfd50aa2aeb649d98a9dddc360e78c17c6ebb0d15cfe4d88b284d25f0adc`
`185fb538fe31c3adf3b0680c01c9fc2ee194acc1e0d4ed473d5273569ee7d892`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components from the summands with the label 8 of the block 4,
inside the block (number: 12). -/
def chunk04In0008 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_in0008.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 8 of the block 4,
to other blocks (number: 29). -/
def chunk04Out0008 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_out0008.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 9 of the block 4,
inside the block (number: 20). -/
def chunk04In0009 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_in0009.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 9 of the block 4,
to other blocks (number: 28). -/
def chunk04Out0009 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_out0009.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
