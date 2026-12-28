/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CaseCommand
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.CaseCommand
meta import KLRW.Certificate.TypeA

/-! # The cup module for `sl₂`, `ω₁`: a projective resolution

The KLRW algebra `A` of type `A₁` (the vertex `0` of `SimpleGraph.pathGraph 1` is the colour `1`
of the data), with one black strand `α₁` and two red strands labeled `ω₁`, over `ℤ` with all
parameters equal to `1`. Let `X` be the state `cupState` and `f` the violated idempotent.
`exists_projectiveResolution`: the complex of projective left modules of the certificate `cert`
is a projective resolution of `A e_X / A f A e_X`. The command also states this over other rings
and for all parameters that are units, and that the resolution is linear and minimal (see
`klrw_resolution` in `KLRW/Certificate/Command.lean`).

Everything is done by the one command `klrw_cup_case "A1_w1" in "Sl2Omega1" with reductions`
(`KLRW/Certificate/CaseCommand.lean`). It defines the structure `structureA1` and the state
`cupState` by code that nothing checks, so the two `example`s after the command state them again.

* The complex (`scripts/klrw_complex.py`, the linear strand) has 4 summands, `1, 2, 1` in the
  degrees `0` to `2`, and 4 components of the differential.
* The witnesses (`scripts/klrw_homotopy.py`) are given at all 3 states; there are no reductions.

The scripts are not trusted: the theorems are about the data that Lean read and checked. That the
complex is the linear strand is a property of the script, which Lean does not check.

**The checks are compiled evaluations** (`native_decide`): `complex`, `projectiveResolution` and
every theorem that the commands of this file state, except `isValid_cupState`, depend on the
axioms that `native_decide` adds, that is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`complex.json`, `states_000.json`, `factorizations.json`,
`reductions.json`):
`74a27883bbd2269cfbc5bd7e4b2a02e8a4a72826873f3052c98a8c575cc4a8f0`
`67a1ca05c608638a4ebe42e4f35a000769dfe5e66941e4a196b5b6a35d166ab9`
`6091b07628291050b6df0089e2f00d23fdcbb796076343e6be578858ea57a5de`
`b06f589b478db06ad1bdf28beef1d0f7839ee742f614d72144bbbd1ad934b6ca`
-/

@[expose] public section

namespace KLRW.Certificate.Sl2Omega1

open KLRW

klrw_cup_case "A1_w1" in "Sl2Omega1" with reductions

-- The statement that the command generated: the KLRW structure and the cup state.
example : structureA1 =
    { blackStrands := simpleRoot _ 0
      redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 0] } := rfl

example : cupState = [.red 0, .black 0, .red 1] := rfl

end KLRW.Certificate.Sl2Omega1
