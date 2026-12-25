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
`a46f55720f67f3e552926bef1f2708f41c3a48bed3e1761581b2b903c9a1a069`
`75366f27e28a1b15dbb02ff3f2d2bd9421670f30d0b2b88a0f96d1774630d42f`
`de4b3d2c9fc349f3feb50811f6c890c2980fea144ca072a0527ce3d5e5139239`
`96cf2784b55e8e3d919a61fd68b0e7539187612aa84bdb07a9e0272c147cd329`
`320930199146a4365e4f46a0d621a47d9d929264e3e799f7baa945f2e46c3c1a`
`21227d0dc25eb3c184a0bef422ef3c5110fbb49e6d8ef369ee6ef1535ee226b6`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components inside the block 1 (number: 32). -/
def chunk01 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 1 of the block 1 to other blocks (number: 1). -/
def chunk01Deg01 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_deg01.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 2 of the block 1 to other blocks (number: 7). -/
def chunk01Deg02 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_deg02.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 3 of the block 1 to other blocks (number: 12). -/
def chunk01Deg03 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_deg03.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 4 of the block 1 to other blocks (number: 8). -/
def chunk01Deg04 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_deg04.json")

set_option compiler.extract_closed false in
/-- The components from the summands of degree 5 of the block 1 to other blocks (number: 1). -/
def chunk01Deg05 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block01_deg05.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
