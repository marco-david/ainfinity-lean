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
      [((1, .inl 2), chunk01In0002), ((1, .inr 2), chunk01Out0002),
      ((1, .inl 3), chunk01In0003), ((1, .inr 3), chunk01Out0003),
      ((2, .inl 4), chunk02In0004), ((2, .inr 4), chunk02Out0004),
      ((2, .inl 5), chunk02In0005), ((2, .inr 5), chunk02Out0005),
      ((3, .inl 6), chunk03In0006), ((3, .inr 6), chunk03Out0006),
      ((3, .inl 7), chunk03In0007), ((3, .inr 7), chunk03Out0007),
      ((4, .inl 8), chunk04In0008), ((4, .inr 8), chunk04Out0008),
      ((4, .inl 9), chunk04In0009), ((4, .inr 9), chunk04Out0009),
      ((5, .inl 10), chunk05In0010), ((5, .inr 10), chunk05Out0010),
      ((5, .inl 11), chunk05In0011), ((5, .inr 11), chunk05Out0011)])
    states (· / 8)
    { load := [(1, .inl 2), (1, .inr 2), (1, .inl 3), (1, .inr 3), (2, .inl 4), (2, .inr 4),
        (2, .inl 5), (2, .inr 5), (3, .inl 6), (3, .inr 6), (3, .inl 7), (3, .inr 7),
        (4, .inl 8), (4, .inr 8), (4, .inl 9), (4, .inr 9), (5, .inl 10),
        (5, .inr 10), (5, .inl 11), (5, .inr 11)],
      chunks := [(5, .inl 10), (5, .inr 10), (5, .inl 11), (5, .inr 11)],
      maps := [5],
      moves := [5],
      lo := 80,
      n := 16,
      labels := [10, 11] } = true := by
  native_decide

end KLRW.Certificate.Sl4Omega2ConeChunks
