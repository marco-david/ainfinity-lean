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
      [((0, .inl 0), chunk00In0000), ((0, .inl 1), chunk00In0001), ((1, .inl 2), chunk01In0002),
      ((1, .inr 2), chunk01Out0002), ((1, .inl 3), chunk01In0003),
      ((1, .inr 3), chunk01Out0003), ((2, .inl 4), chunk02In0004),
      ((2, .inr 4), chunk02Out0004), ((2, .inl 5), chunk02In0005),
      ((2, .inr 5), chunk02Out0005)])
    states (· / 8)
    { load := [(0, .inl 0), (0, .inl 1), (1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3),
        (2, .inl 4), (2, .inr 4), (2, .inl 5), (2, .inr 5)],
      chunks := [(2, .inl 4), (2, .inr 4), (2, .inl 5), (2, .inr 5)],
      maps := [2],
      moves := [2],
      lo := 32,
      n := 16,
      labels := [4, 5] } = true := by
  native_decide

end KLRW.Certificate.Sl4Omega2ConeChunks
