/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Cases.Sl3Omega1Modules
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cases.Sl3Omega1Modules

/-! # Exactness at the families of `families_004.json`

The certificate is that of Sl3Omega1Modules.

GENERATED FILE, do not edit: produced by `scripts/klrw_families.py`. The command
`klrw_families` (`KLRW/Certificate/Command.lean`) reads the family witnesses of the file
`families_004.json`, next to this file: one contracting homotopy for each family of states
(`KLRW/Certificate/Family.lean`). It lists the states of the families (`states`, `acyclic`) and
checks the witnesses in compiled code (`native_decide`): **the theorem `hasWitnessesAtStates`
of this file depends on an axiom that `native_decide` adds for it**, that is, on the
correctness of the Lean compiler.

Lake does not track the data file. Its SHA-256 hash at the time of generation is recorded here,
so that this module is rebuilt when the data is regenerated:
`6c48b5bf41b48101ba1a8a6d70373244182560fbdd23f1364a3c295b1b48f074`
-/

@[expose] public section

namespace KLRW.Certificate.Sl3Omega1Modules.Families004

klrw_families "families_004.json" for check_cert

end KLRW.Certificate.Sl3Omega1Modules.Families004
