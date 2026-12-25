/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ConeChunks
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data00
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data01
public import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.ConeChunks
meta import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data00
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data01
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.TypeA

/-! # The case `A3, w2, cone of cubes` in chunks: part 001

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

This part tests all components and rows of the block 1.
It is a compiled evaluation: the theorem of this module depends on an axiom that `native_decide`
adds for it.
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

open Sl4Omega2

/-- The tests of the part 001 of `parts` succeed. This is a compiled evaluation: it depends on
an axiom that `native_decide` adds for it. -/
theorem check_part_001 : checkConePart
    (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)) structureA3 (summands ()) keys
    (chunkOf
      [((0, none), chunk00), ((1, none), chunk01), ((1, some 1), chunk01Deg01),
      ((1, some 2), chunk01Deg02), ((1, some 3), chunk01Deg03), ((1, some 4), chunk01Deg04),
      ((1, some 5), chunk01Deg05)])
    states (degreeFrom (summandDegrees (summands ())))
    { load := [(0, none), (1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4),
        (1, some 5)],
      chunks := [(1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4), (1, some 5)],
      maps := [1],
      moves := [1],
      lo := 16,
      n := 16,
      labels := [1, 2, 3, 4, 5] } = true := by
  native_decide

end KLRW.Certificate.Sl4Omega2ConeChunks
