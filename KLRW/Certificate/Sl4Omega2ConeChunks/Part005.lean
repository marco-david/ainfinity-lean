/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ConeChunks
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data01
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data02
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data03
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data04
public import KLRW.Certificate.Sl4Omega2ConeChunks.Data05
public import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.ConeChunks
meta import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data01
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data02
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data03
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data04
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Data05
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.TypeA

/-! # The case `A3, w2, cone of cubes` in chunks: part 005

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

This part tests all components and rows of the block 5.
It is a compiled evaluation: the theorem of this module depends on an axiom that `native_decide`
adds for it.
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

open Sl4Omega2

/-- The tests of the part 005 of `parts` succeed. This is a compiled evaluation: it depends on
an axiom that `native_decide` adds for it. -/
theorem check_part_005 : checkConePart
    (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)) structureA3 (summands ()) keys
    (chunkOf
      [((1, none), chunk01), ((1, some 3), chunk01Deg03), ((1, some 4), chunk01Deg04),
      ((1, some 5), chunk01Deg05), ((2, none), chunk02), ((2, some 3), chunk02Deg03),
      ((2, some 4), chunk02Deg04), ((2, some 5), chunk02Deg05), ((2, some 6), chunk02Deg06),
      ((3, none), chunk03), ((3, some 3), chunk03Deg03), ((3, some 4), chunk03Deg04),
      ((3, some 5), chunk03Deg05), ((3, some 6), chunk03Deg06), ((4, none), chunk04),
      ((4, some 3), chunk04Deg03), ((4, some 4), chunk04Deg04), ((4, some 5), chunk04Deg05),
      ((4, some 6), chunk04Deg06), ((4, some 7), chunk04Deg07), ((5, none), chunk05),
      ((5, some 4), chunk05Deg04), ((5, some 5), chunk05Deg05), ((5, some 6), chunk05Deg06),
      ((5, some 7), chunk05Deg07), ((5, some 8), chunk05Deg08)])
    states (degreeFrom (summandDegrees (summands ())))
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
      labels := [4, 5, 6, 7, 8] } = true := by
  native_decide

end KLRW.Certificate.Sl4Omega2ConeChunks
