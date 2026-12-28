/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cases.Sl4Omega2
public import KLRW.Certificate.ConeChunks
public import KLRW.Certificate.ExportChunks
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.ConeChunks
meta import KLRW.Certificate.TypeA

/-! # The case `A3, w2, cone of cubes` in chunks: the summands, the named states and the parts

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The complex is a cone of cubes with 6 blocks, 96 summands and 451 components in
22 chunks. This module has its summands, the named states of the blocks, the keys of the
chunks, and the 6 parts `part000`, ... that the modules `Part000`, ... of this
folder test.

Lake does not track the data files. The SHA-256 hash of `summands.json` is recorded here, so that
this module is rebuilt when the data is regenerated:
`9572ef38fc2c11c21e6a57d9e9abdd838ae44148b6b13f36c64e4341eaf2ab6e`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

open Sl4Omega2

set_option compiler.extract_closed false in
/-- The summands of the complex, read from `Sl4Omega2ConeChunks/summands.json`.
This is a function, so that compiled code reads the file only when a test asks for the
summands. -/
@[no_expose] def summands (_ : Unit) : List (RawSummand ℤ (Fin 3) 2) :=
  (certificateOfExport (finOfNat? 3) (include_str "summands.json")).summands

/-- The 6 named states, in the order of the blocks of the complex. -/
def states : List (KLRWObject structureA3) :=
  [.ofList [.red 0, .black 1, .black 2, .black 0, .black 1, .red 1] (by decide +kernel),
    .ofList [.red 0, .black 1, .black 2, .black 0, .red 1, .black 1] (by decide +kernel),
    .ofList [.red 0, .black 1, .black 0, .red 1, .black 1, .black 2] (by decide +kernel),
    .ofList [.red 0, .black 1, .black 2, .red 1, .black 1, .black 0] (by decide +kernel),
    .ofList [.red 0, .black 1, .red 1, .black 1, .black 0, .black 2] (by decide +kernel),
    .ofList [.red 0, .red 1, .black 1, .black 0, .black 2, .black 1] (by decide +kernel)]

/-- The keys of the chunks: `(k, .inl l)` for the components from the summands with the label `l`
of the block `k` that stay inside the block, and `(k, .inr l)` for their components to other
blocks. The label of a summand is its number divided by 8. -/
def keys : List (ℕ × (ℕ ⊕ ℕ)) :=
  [(0, .inl 0), (0, .inl 1), (1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3),
    (2, .inl 4), (2, .inr 4), (2, .inl 5), (2, .inr 5), (3, .inl 6), (3, .inr 6),
    (3, .inl 7), (3, .inr 7), (4, .inl 8), (4, .inr 8), (4, .inl 9), (4, .inr 9),
    (5, .inl 10), (5, .inr 10), (5, .inl 11), (5, .inr 11)]

/-- The part 000 of the check: it tests all components and rows of the block 0. -/
def part000 : ConePart :=
  { load := [(0, .inl 0), (0, .inl 1)],
    chunks := [(0, .inl 0), (0, .inl 1)],
    maps := [0],
    moves := [0],
    n := 16,
    labels := [0, 1] }

/-- The part 001 of the check: it tests all components and rows of the block 1. -/
def part001 : ConePart :=
  { load := [(0, .inl 0), (0, .inl 1), (1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3)],
    chunks := [(1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3)],
    maps := [1],
    moves := [1],
    lo := 16,
    n := 16,
    labels := [2, 3] }

/-- The part 002 of the check: it tests all components and rows of the block 2. -/
def part002 : ConePart :=
  { load := [(0, .inl 0), (0, .inl 1), (1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3),
      (2, .inl 4), (2, .inr 4), (2, .inl 5), (2, .inr 5)],
    chunks := [(2, .inl 4), (2, .inr 4), (2, .inl 5), (2, .inr 5)],
    maps := [2],
    moves := [2],
    lo := 32,
    n := 16,
    labels := [4, 5] }

/-- The part 003 of the check: it tests all components and rows of the block 3. -/
def part003 : ConePart :=
  { load := [(0, .inl 0), (0, .inl 1), (1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3),
      (3, .inl 6), (3, .inr 6), (3, .inl 7), (3, .inr 7)],
    chunks := [(3, .inl 6), (3, .inr 6), (3, .inl 7), (3, .inr 7)],
    maps := [3],
    moves := [3],
    lo := 48,
    n := 16,
    labels := [6, 7] }

/-- The part 004 of the check: it tests all components and rows of the block 4. -/
def part004 : ConePart :=
  { load := [(0, .inl 1), (1, .inl 3), (1, .inr 3), (2, .inl 4), (2, .inr 4), (2, .inl 5),
      (2, .inr 5), (3, .inl 6), (3, .inr 6), (3, .inl 7), (3, .inr 7), (4, .inl 8),
      (4, .inr 8), (4, .inl 9), (4, .inr 9)],
    chunks := [(4, .inl 8), (4, .inr 8), (4, .inl 9), (4, .inr 9)],
    maps := [4],
    moves := [4],
    lo := 64,
    n := 16,
    labels := [8, 9] }

/-- The part 005 of the check: it tests all components and rows of the block 5. -/
def part005 : ConePart :=
  { load := [(1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3), (2, .inl 4), (2, .inr 4),
      (2, .inl 5), (2, .inr 5), (3, .inl 6), (3, .inr 6), (3, .inl 7), (3, .inr 7),
      (4, .inl 8), (4, .inr 8), (4, .inl 9), (4, .inr 9), (5, .inl 10), (5, .inr 10),
      (5, .inl 11), (5, .inr 11)],
    chunks := [(5, .inl 10), (5, .inr 10), (5, .inl 11), (5, .inr 11)],
    maps := [5],
    moves := [5],
    lo := 80,
    n := 16,
    labels := [10, 11] }

/-- The parts 000 to 005 of the check. -/
def parts00 : List ConePart :=
  [part000, part001, part002, part003, part004, part005]

/-- The parts of the check. -/
def parts : List ConePart :=
  [parts00].flatten

end KLRW.Certificate.Sl4Omega2ConeChunks
