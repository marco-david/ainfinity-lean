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

/-! # Exactness at the states of `states_000.json`

The certificate is that of Sl3Omega1Modules.

GENERATED FILE, do not edit: produced by `scripts/klrw_homotopy.py`. The command
`klrw_witnesses` (`KLRW/Certificate/Command.lean`) reads the witnesses of exactness at these
states (contracting homotopies, or comparisons with the Koszul complex) from the file
`states_000.json`, next to this file, lists their states (`states`, `acyclic`) and checks the
witnesses in compiled code (`native_decide`): **the theorem `hasWitnessesAtStates` of this
file depends on an axiom that `native_decide` adds for it**, that is, on the correctness of the
Lean compiler.

Lake does not track the data file. Its SHA-256 hash at the time of generation is recorded here,
so that this module is rebuilt when the data is regenerated:
`1ab3425ccdc2bbaf4e62fc1330eef3dd3d697a5d0a1f09cf66025337db0c1af1`
-/

@[expose] public section

namespace KLRW.Certificate.Sl3Omega1Modules.States000

klrw_witnesses "states_000.json" for check_cert

end KLRW.Certificate.Sl3Omega1Modules.States000
