/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ExportChunks

/-! # The case `A3, w2, cone of cubes` in chunks: components of the block 5

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The components are functions, so that compiled code reads a file only when a test asks for its
chunk. A file that cannot be read gives no components.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated:
`57b6afbf4abb7f2b176b9280222c31475971e7b049b6ed6476423a4bbbd23b62`
`fd2b7a12be2634224fff0983a0f94e73bc421e0d72ce59d29ac201913fc0681d`
`edacf33382d4d48cf5916396b49430eabea5fa134bdadd8d419ed575cc0a50c3`
`27c169e3f59dfec7ce769405d561d9a895c5659a52f40456c971b5bb8c5ec5de`
`0565e05b88a32a6f13904b32c6793b52845cf7812e075c05c995305e65238162`
`bdfcd4c6326c1f0444a593a81b3288e4337b4a03bd6632c18959a14809f57cb9`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components inside the block 5 (number: 36). -/
def chunk05 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 4 of the block 5 to other blocks (number: 6). -/
def chunk05Deg04 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_deg04.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 5 of the block 5 to other blocks (number: 26). -/
def chunk05Deg05 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_deg05.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 6 of the block 5 to other blocks (number: 32). -/
def chunk05Deg06 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_deg06.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 7 of the block 5 to other blocks (number: 12). -/
def chunk05Deg07 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_deg07.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 8 of the block 5 to other blocks (number: 1). -/
def chunk05Deg08 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_deg08.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
