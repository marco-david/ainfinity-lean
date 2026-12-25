/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ExportChunks

/-! # The case `A3, w2, cone of cubes` in chunks: components of the block 3

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components are functions, so that compiled code reads a file only when a test asks for its
chunk. A file that cannot be read gives no components.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:
`1a1c190a30aada3cf2ee3f399798709ecaabf5d0c1e224db6247611c8898dc06`
`3f51e0541ef0313f8be549d10fae1dddb9437bb641a5bc6410d9f50d4051766f`
`ed185f59dd253f0e181a10045209c2021ac4e215ffd1bf612b97277bcb08e5cd`
`313e85c0d9778b545c8b31a14f9a481df1c47c656d2a62fe1efa9ea063b497c3`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components from the summands with the label 6 of the block 3,
inside the block (number: 12). -/
def chunk03In0006 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_in0006.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 6 of the block 3,
to other blocks (number: 26). -/
def chunk03Out0006 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_out0006.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 7 of the block 3,
inside the block (number: 20). -/
def chunk03In0007 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_in0007.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 7 of the block 3,
to other blocks (number: 19). -/
def chunk03Out0007 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_out0007.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
