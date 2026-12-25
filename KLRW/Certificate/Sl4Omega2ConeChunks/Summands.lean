/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ConeChunks
public import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.ConeChunks
meta import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.Sl4Omega2ConeChunks.Setup
meta import KLRW.Certificate.TypeA

/-! # The case `A3, w2, cone of cubes` in chunks: the summands

GENERATED FILE, do not edit: produced by `scripts/klrw_cone_chunks.py`.

The tests that need no component of the complex. They are compiled evaluations: the two theorems of
this module depend on the axioms that `native_decide` adds for them.
-/

public section

namespace KLRW.Certificate.Sl4Omega2ConeChunks

open Sl4Omega2

/-- The summands were read: the complex has 96 summands. This is a compiled evaluation: it
depends on an axiom that `native_decide` adds for it. -/
theorem length_summands : (summands ()).length = 96 := by
  native_decide

/-- The summands are those of the cubes of the named states, and the parts cover all work
(`checkConeSummands`). This is a compiled evaluation: it depends on an axiom that `native_decide`
adds for it. -/
theorem check_summands : checkConeSummands
    (KLRWParams.one ℤ (SimpleGraph.pathGraph 3)) structureA3 (summands ()) keys states
    (degreeFrom (summandDegrees (summands ()))) parts = true := by
  native_decide

end KLRW.Certificate.Sl4Omega2ConeChunks
