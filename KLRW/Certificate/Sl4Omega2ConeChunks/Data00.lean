/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ExportChunks

/-! # The case `A3, w2, cone of cubes` in chunks: components of the block 0

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components are functions, so that compiled code reads a file only when a test asks for its
chunk. A file that cannot be read gives no components.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:
`527c068ecd7aa7f6d5c0dfe827dd2bde2ed6ca578da9d9d589ab5d95db38d7db`
`ca53f6df10d24d81d5aea886dec2b61105187873859aabc6bb457bd09c520517`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components from the summands with the label 0 of the block 0,
inside the block (number: 12). -/
def chunk00In0000 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block00_in0000.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 1 of the block 0,
inside the block (number: 24). -/
def chunk00In0001 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block00_in0001.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
