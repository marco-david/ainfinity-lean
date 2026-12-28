/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ExportChunks

/-! # The case `A3, w2, cone of cubes` in chunks: components of the block 2

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components are functions, so that compiled code reads a file only when a test asks for its
chunk. A file that cannot be read gives no components.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:
`304bcc0a175af8879b2c0ff8806319b43f92c7aaf42bdb96d03e6178eff8c9e3`
`58664fd3846aa6985ea3655fc48965662f08c5b131456f5cd8627ef323751765`
`f5870edd575a5edef274f6e4c17b4e5976e8b6a5d87375d539a478f88c7f2403`
`7bd61e25afe67696c79723d7f65ae6081214cc332a293af73d40c5411792e87c`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components from the summands with the label 4 of the block 2,
inside the block (number: 12). -/
def chunk02In0004 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_in0004.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 4 of the block 2,
to other blocks (number: 23). -/
def chunk02Out0004 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_out0004.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 5 of the block 2,
inside the block (number: 20). -/
def chunk02In0005 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_in0005.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 5 of the block 2,
to other blocks (number: 20). -/
def chunk02Out0005 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_out0005.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
