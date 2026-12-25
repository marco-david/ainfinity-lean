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
`5c43a6f62772b7f3fb94f14c95f71fd06440f84dbabf481cd69b431917b0e12e`
`534aad62f52339f51ab6dea4c1dd696b562a80f1e6df24a75e72f0274392bcab`
`8c8fe4617e5280851b082d939f988816c5133cc8f93d46cacf69e5f3d75ca334`
`f6538fdd560a23645a05fb0260d9e14c6722c474efb4f726f3d3b477d409bb47`
`3725a90ae8b2e1f56b3867e75c74be5f0381730d25e64675614a7ecfeb4274a9`
`daf76c574245844af046ad0caeb1034720f992ec0438a51b805d7d81d57ec308`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components inside the block 4 (number: 32). -/
def chunk04 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 3 of the block 4 to other blocks (number: 4). -/
def chunk04Deg03 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_deg03.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 4 of the block 4 to other blocks (number: 16). -/
def chunk04Deg04 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_deg04.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 5 of the block 4 to other blocks (number: 23). -/
def chunk04Deg05 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_deg05.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 6 of the block 4 to other blocks (number: 12). -/
def chunk04Deg06 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_deg06.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 7 of the block 4 to other blocks (number: 2). -/
def chunk04Deg07 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block04_deg07.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
