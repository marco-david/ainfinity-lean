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
`50dba9315f7b2cfd6180fc0da7e8eb3b15b143b9dc6fcfb26ff4e843f4276365`
`69faa88eb662537caac43bd0d69015b334755fbe8c57241e9c0f3550690b7ba5`
`6be7cec36b9466c41a0ec3a563ed418a99ae13d223d65a09fc22e72ee59318dc`
`8489600adc8a6870bd69653f6b38954eb9c2318f3fc77a0ac0ac3cf7f812a65f`
`175b30b8c614bde1593350ce878e3c70da73f06ee1f31095a57294911d169406`
`dd1d6b011ed2de1c79d3e42e85aecfacacd2bd5610676b659bcf7f1f293c8466`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components inside the block 3 (number: 32). -/
def chunk03 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 2 of the block 3 to other blocks (number: 3). -/
def chunk03Deg02 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_deg02.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 3 of the block 3 to other blocks (number: 14). -/
def chunk03Deg03 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_deg03.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 4 of the block 3 to other blocks (number: 19). -/
def chunk03Deg04 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_deg04.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 5 of the block 3 to other blocks (number: 8). -/
def chunk03Deg05 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_deg05.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 6 of the block 3 to other blocks (number: 1). -/
def chunk03Deg06 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block03_deg06.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
