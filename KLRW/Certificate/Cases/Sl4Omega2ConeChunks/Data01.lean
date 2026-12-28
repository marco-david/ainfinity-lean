/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ExportChunks

/-! # The case `A3, w2, cone of cubes` in chunks: components of the block 1

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components are functions, so that compiled code reads a file only when a test asks for its
chunk. A file that cannot be read gives no components.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:
`0ae5e7efb5a3fb4fd9e3007326fe9b03dcbab2c6e01b936f50106bd17adae58d`
`05479aaa33e84a3b82c51082f67a6595b96386867f1801b63c68e0209223f0fc`
`8e0adfbed0613a8c9d1aaf82902c6d2c417997654b175e1b1ed9df20938bc034`
`a206178f9213117b4bd059628588350c16f27a98703f750cf19d5acc9542191d`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components from the summands with the label 2 of the block 1,
inside the block (number: 12). -/
def chunk01In0002 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_in0002.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 2 of the block 1,
to other blocks (number: 8). -/
def chunk01Out0002 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_out0002.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 3 of the block 1,
inside the block (number: 20). -/
def chunk01In0003 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_in0003.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 3 of the block 1,
to other blocks (number: 21). -/
def chunk01Out0003 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_out0003.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
