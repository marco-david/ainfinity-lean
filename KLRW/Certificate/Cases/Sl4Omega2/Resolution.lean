/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Cases.Sl4Omega2
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cases.Sl4Omega2

/-! # The projective resolution of the certificate for `sl₄`, `ω₂`

The certificate `cert` of `KLRW/Certificate/Cases/Sl4Omega2.lean`, the export of `klrw_project`, is
a complex of projective left modules over the KLRW algebra `A` (`check_cert`). Let `X` be the
object of its first summand (`cupObject`) and `f` the violated idempotent.
`exists_projectiveResolution`: this complex is the complex of a projective resolution
(`projectiveResolution`) of `A e_X / A f A e_X`.
`klrw_resolve` also states this over other rings and for all parameters that are units, and that the
resolution is graded and minimal (see `klrw_resolution` in `KLRW/Certificate/Command.lean`).

* There are 180 states. The witnesses of exactness (`scripts/klrw_homotopy.py`, from the export
  `data/kosz26_A3_w2.json`) are given at 28 of them, in `states_000.json` and
  `states_001.json`; `reductions.json` reduces the other 152 to these
  (`KLRW/Certificate/StateReduction.lean`).
* `factorizations.json` factors the differential from degree `1` to degree `0` through violated
  states.

The script is not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): `projectiveResolution` and every
theorem that the command states, except `isValid_cupState`, depend on axioms that
`native_decide` adds, most of them also on that of `Sl4Omega2.check_cert`, that is, on the
correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module
is rebuilt when the data is regenerated (`states_000.json`, `states_001.json`,
`factorizations.json`, `reductions.json`):
`1e6364a7412ac90da789becea8b9cf7c135f09464ac4f67d40943b9443306011`
`85f11a39b4a20c18daf7b69aa7922c47db97c66ff9f8f3ad2c28d59718fab3b8`
`3f5815cf78c3822d52113609051ee42a0b7e720b5458d9f03dbb6e97c56c6394`
`8cb587a8e4dcf4572f0b9e19a0aa7d31161006b03ed4bc2b0d5f4117ab349c74`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2

open KLRW

/-- The state of the first summand of the certificate. -/
def cupState : List (StrandData (Fin 3) 2) :=
  [.red 0, .black 1, .black 0, .black 2, .black 1, .red 1]

klrw_resolve for check_cert at cupState in "." from "../../../../data/kosz26_A3_w2.json"
  with reductions

end KLRW.Certificate.Sl4Omega2
