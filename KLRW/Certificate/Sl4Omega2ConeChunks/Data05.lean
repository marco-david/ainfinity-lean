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
`2e1670e81adb60e7fc6e8bd3665ac98eaf9cd6fc01f672de9ec279c58fb91f1f`
`fb4f2453a828394b9f160cac779fcc2408ae1f2f05404bf212fc69c6a39e765e`
`45d6fe378b45463dd47fe1357a30ee73559ecbaf81c0eeb72ebb5bda541eff70`
`82ef89582b42bffd178383cf24cfe5e7765fa92f91ea49ec13da3a7d44bcdbc3`
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

set_option compiler.extract_closed false in
/-- The components from the summands with the label 10 of the block 5,
inside the block (number: 12). -/
def chunk05In0010 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_in0010.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 10 of the block 5,
to other blocks (number: 47). -/
def chunk05Out0010 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_out0010.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 11 of the block 5,
inside the block (number: 24). -/
def chunk05In0011 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_in0011.json")

set_option compiler.extract_closed false in
/-- The components from the summands with the label 11 of the block 5,
to other blocks (number: 30). -/
def chunk05Out0011 (_ : Unit) : List (RawComponent ℤ (Fin 3) 2) :=
  componentsOfExport (finOfNat? 3) (include_str "block05_out0011.json")

end KLRW.Certificate.Sl4Omega2ConeChunks
