/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ConeChunks
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data00
public import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.ConeChunks
meta import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data00
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.TypeA

/-! # The case `A3, w2, cone of cubes` in chunks: part 000

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

This part tests all components and rows of the block 0.
It is a compiled evaluation: the theorem of this module depends on an axiom that `native_decide`
adds for it.
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

open Sl4Omega2

/-- The tests of the part 000 of `parts` succeed. This is a compiled evaluation: it depends on
an axiom that `native_decide` adds for it. -/
theorem check_part_000 : checkConePart
    (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)) structureA3 (summands ()) keys
    (chunkOf
      [((0, .inl 0), chunk00In0000), ((0, .inl 1), chunk00In0001)])
    states (· / 8)
    { load := [(0, .inl 0), (0, .inl 1)],
      chunks := [(0, .inl 0), (0, .inl 1)],
      maps := [0],
      moves := [0],
      n := 16,
      labels := [0, 1] } = true := by
  native_decide

end KLRW.Certificate.Sl4Omega2ConeChunks
