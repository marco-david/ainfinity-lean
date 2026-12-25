/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ConeChunks
public import KLRW.Certificate.ExportChunks
public import KLRW.Certificate.Sl4Omega2
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.ConeChunks
meta import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.TypeA

/-! # The case `A3, w2, cone of cubes` in chunks: the summands, the named states and the parts

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The complex is a cone of cubes with 6 blocks, 96 summands and 451 components in
31 chunks. This module has its summands, the named states of the blocks, the keys of the
chunks, and the 6 parts that the modules `Part000`, ... of this folder test.

Lake does not track the data files. The SHA-256 hash of `summands.json` is recorded here, so that
this module is rebuilt when the data is regenerated:
`9572ef38fc2c11c21e6a57d9e9abdd838ae44148b6b13f36c64e4341eaf2ab6e`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

open Sl4Omega2

set_option compiler.extract_closed false in
/-- The summands of the complex, read from `Sl4Omega2ConeChunks/summands.json`. This is a function,
so that compiled code reads the file only when a test asks for the summands. -/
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

/-- The keys of the chunks: `(k, none)` for the components inside the block `k`, and `(k, some h)`
for the components from the summands of degree `h` of the block `k` to other blocks. -/
def keys : List (ℕ × Option ℕ) :=
  [(0, none), (1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4),
    (1, some 5), (2, none), (2, some 2), (2, some 3), (2, some 4), (2, some 5),
    (2, some 6), (3, none), (3, some 2), (3, some 3), (3, some 4), (3, some 5),
    (3, some 6), (4, none), (4, some 3), (4, some 4), (4, some 5), (4, some 6),
    (4, some 7), (5, none), (5, some 4), (5, some 5), (5, some 6), (5, some 7),
    (5, some 8)]

/-- The parts 000 to 005 of the check. -/
def parts00 : List ConePart :=
  [{ load := [(0, none)],
      chunks := [(0, none)],
      maps := [0],
      moves := [0],
      n := 16,
      labels := [0, 1, 2, 3, 4] },
    { load := [(0, none), (1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4),
        (1, some 5)],
      chunks := [(1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4), (1, some 5)],
      maps := [1],
      moves := [1],
      lo := 16,
      n := 16,
      labels := [1, 2, 3, 4, 5] },
    { load := [(0, none), (1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4),
        (1, some 5), (2, none), (2, some 2), (2, some 3), (2, some 4), (2, some 5),
        (2, some 6)],
      chunks := [(2, none), (2, some 2), (2, some 3), (2, some 4), (2, some 5), (2, some 6)],
      maps := [2],
      moves := [2],
      lo := 32,
      n := 16,
      labels := [2, 3, 4, 5, 6] },
    { load := [(0, none), (1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4),
        (1, some 5), (3, none), (3, some 2), (3, some 3), (3, some 4), (3, some 5),
        (3, some 6)],
      chunks := [(3, none), (3, some 2), (3, some 3), (3, some 4), (3, some 5), (3, some 6)],
      maps := [3],
      moves := [3],
      lo := 48,
      n := 16,
      labels := [2, 3, 4, 5, 6] },
    { load := [(0, none), (1, none), (1, some 3), (1, some 4), (2, none), (2, some 2),
        (2, some 3), (2, some 4), (2, some 5), (2, some 6), (3, none), (3, some 2),
        (3, some 3), (3, some 4), (3, some 5), (3, some 6), (4, none), (4, some 3),
        (4, some 4), (4, some 5), (4, some 6), (4, some 7)],
      chunks := [(4, none), (4, some 3), (4, some 4), (4, some 5), (4, some 6), (4, some 7)],
      maps := [4],
      moves := [4],
      lo := 64,
      n := 16,
      labels := [3, 4, 5, 6, 7] },
    { load := [(1, none), (1, some 3), (1, some 4), (1, some 5), (2, none), (2, some 3),
        (2, some 4), (2, some 5), (2, some 6), (3, none), (3, some 3), (3, some 4),
        (3, some 5), (3, some 6), (4, none), (4, some 3), (4, some 4), (4, some 5),
        (4, some 6), (4, some 7), (5, none), (5, some 4), (5, some 5), (5, some 6),
        (5, some 7), (5, some 8)],
      chunks := [(5, none), (5, some 4), (5, some 5), (5, some 6), (5, some 7), (5, some 8)],
      maps := [5],
      moves := [5],
      lo := 80,
      n := 16,
      labels := [4, 5, 6, 7, 8] }]

/-- The parts of the check. -/
def parts : List ConePart :=
  [parts00].flatten

end KLRW.Certificate.Sl4Omega2ConeChunks
