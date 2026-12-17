/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeA

/-! # The cup module for `sl₂`, `ω₁`: a projective resolution computed in this repository

The KLRW algebra `A` of type `A₁` (the Dynkin diagram `SimpleGraph.pathGraph 1`, with the vertex `0`
for the colour `1` of the data), with one black strand `α₁` and two red strands, both labeled by the
fundamental weight `ω₁`, over `ℤ` with all parameters equal to `1`. Let `X` be the state `cupState`
and `f` the violated idempotent. The theorem `exists_projectiveResolution` of this file says: there
is a projective resolution of the left module `A e_X / A f A e_X` whose complex is the complex of
projective left modules of the certificate `cert`. The theorem
`exists_projectiveResolution_baseChange` says the same over every commutative ring.

Everything is done by the commands of `KLRW/Certificate/Command.lean`, from the type and the state
alone; no file of `klrw_project` is used.

* `klrw_complex` computes the complex, the file `Sl2Omega1/complex.json`, if it is missing
  (`scripts/klrw_complex.py`: the linear strand, 4 summands, `1, 2, 1` in the degrees `0` to `2`,
  and 4 components of the differential).
* `klrw_certificate` reads this file and checks that it is a complex of projective modules.
* `klrw_resolve` reads the other files of `Sl2Omega1/` and proves the theorems. These files are
  written by the solver `scripts/klrw_homotopy.py` if they are missing: witnesses of exactness at
  all 3 states (there are no reductions), and the factorizations in degree `0` (none is needed here:
  every summand of degree `1` sits at a violated state).

The definitions of the structure and of the state are the ones that `klrw_case?`
(`KLRW/Certificate/CaseCommand.lean`) suggests for the complex. Neither script is trusted: all
theorems are about the data that Lean read and checked. That the complex is the linear strand is a
property of the script, which Lean does not check.

**The checks are compiled evaluations** (`native_decide`): `cert_summands_length`, `check_cert`,
`complex`, `isExactAt_cert`, `projectiveResolution`, `exists_projectiveResolution` and their
versions over other rings depend on the axioms that `native_decide` adds for these evaluations, that
is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`complex.json`, `states_000.json`, `factorizations.json`,
`reductions.json`):
`74a27883bbd2269cfbc5bd7e4b2a02e8a4a72826873f3052c98a8c575cc4a8f0`
`e91d9df6dc52608d5e8cbe573c7cd72b062a08b8195db7a094ad8c5bb6db5e70`
`6091b07628291050b6df0089e2f00d23fdcbb796076343e6be578858ea57a5de`
`b06f589b478db06ad1bdf28beef1d0f7839ee742f614d72144bbbd1ad934b6ca`
-/

@[expose] public section

namespace KLRW.Certificate.Sl2Omega1

open KLRW

klrw_complex "Sl2Omega1/complex.json" for "A1_w1" at "W1 V1 W1"

/-- The KLRW structure of type `A₁` with one black strand `α₁` and two red strands
labeled `ω₁` and `ω₁`. -/
def structureA1 : KLRWStructure (SimpleGraph.pathGraph 1) 2 where
  blackStrands := simpleRoot _ 0
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 0]

klrw_certificate "Sl2Omega1/complex.json" for structureA1
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 1)

/-- The state of the first summand of the complex: the black strand `1` between the two
red strands. -/
def cupState : List (StrandData (Fin 1) 2) :=
  [.red 0, .black 0, .red 1]

klrw_resolve for check_cert at cupState in "Sl2Omega1" from "Sl2Omega1/complex.json"

end KLRW.Certificate.Sl2Omega1
