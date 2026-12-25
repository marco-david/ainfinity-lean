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
`24f332a988fefa9fbf75d4ae6bf8677fc433dbe3a229cb4f2673eb00e1fc75e9`
`b9ef7f4663128d83ea5b232935ee1db2f37cce00d2ffe712135951e38ed39b47`
`8f72d22e57b0b4312fbd560dadabce76bc6d1a6b1978b03132a94d11c85f703c`
`a561ce92e753d64decaee172f38707d5db4223db8b93b2ecf6e11887f12f0a0c`
`74a615010195825945570a840c1c951ec7ed117aa081cdaaac8a8dbab34a6687`
`92ec521b49927fb25b742952ac0fd9bc9f5fd712b85f83829f2794a575d072ca`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components inside the block 2 (number: 32). -/
def chunk02 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 2 of the block 2 to other blocks (number: 3). -/
def chunk02Deg02 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_deg02.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 3 of the block 2 to other blocks (number: 14). -/
def chunk02Deg03 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_deg03.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 4 of the block 2 to other blocks (number: 17). -/
def chunk02Deg04 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_deg04.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 5 of the block 2 to other blocks (number: 8). -/
def chunk02Deg05 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_deg05.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 6 of the block 2 to other blocks (number: 1). -/
def chunk02Deg06 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block02_deg06.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
