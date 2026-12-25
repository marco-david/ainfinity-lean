/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ConeChunks
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data00
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data01
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data02
public import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.ConeChunks
meta import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data00
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data01
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data02
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.TypeA

/-! # The case `A3, w2, cone of cubes` in chunks: part 002

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

This part tests all components and rows of the block 2.
It is a compiled evaluation: the theorem of this module depends on an axiom that `native_decide`
adds for it.
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

open Sl4Omega2

/-- The tests of the part 002 of `parts` succeed. This is a compiled evaluation: it depends on
an axiom that `native_decide` adds for it. -/
theorem check_part_002 : checkConePart
    (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)) structureA3 (summands ()) keys
    (chunkOf
      [((0, none), chunk00), ((1, none), chunk01), ((1, some 1), chunk01Deg01),
      ((1, some 2), chunk01Deg02), ((1, some 3), chunk01Deg03), ((1, some 4), chunk01Deg04),
      ((1, some 5), chunk01Deg05), ((2, none), chunk02), ((2, some 2), chunk02Deg02),
      ((2, some 3), chunk02Deg03), ((2, some 4), chunk02Deg04), ((2, some 5), chunk02Deg05),
      ((2, some 6), chunk02Deg06)])
    states (degreeFrom (summandDegrees (summands ())))
    { load := [(0, none), (1, none), (1, some 1), (1, some 2), (1, some 3), (1, some 4),
        (1, some 5), (2, none), (2, some 2), (2, some 3), (2, some 4), (2, some 5),
        (2, some 6)],
      chunks := [(2, none), (2, some 2), (2, some 3), (2, some 4), (2, some 5), (2, some 6)],
      maps := [2],
      moves := [2],
      lo := 32,
      n := 16,
      labels := [2, 3, 4, 5, 6] } = true := by
  native_decide

end KLRW.Certificate.Sl4Omega2ConeChunks
