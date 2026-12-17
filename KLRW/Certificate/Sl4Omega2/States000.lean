/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Json
public import KLRW.Certificate.Sl4Omega2
meta import KLRW.Certificate.Json
meta import KLRW.Certificate.Sl4Omega2

/-! # Exactness of the certificate for `sl₄`, `ω₂` at the states of `states_000.json`

GENERATED FILE, do not edit: produced by `scripts/klrw_homotopy.py`. The witnesses of exactness
at these states (contracting homotopies, or comparisons with the Koszul complex) are read from
the file `states_000.json`, next to this file, and checked in compiled code (`native_decide`): **the
theorem of this file depends on an axiom that `native_decide` adds for it**, that is, on the
correctness of the Lean compiler. The states of the witnesses are also listed here (`states`,
`acyclic`), so that the module `Resolution` does not have to read the data again.

Lake does not track the data file. Its SHA-256 hash at the time of generation is recorded here,
so that this module is rebuilt when the data is regenerated:
`1e6364a7412ac90da789becea8b9cf7c135f09464ac4f67d40943b9443306011`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2.States000

open KLRW

/-- The witnesses of exactness at the states of `states_000.json`. -/
def witnesses : List (RawStateWitness ℤ (Fin 3) 2) :=
  witnessesOfString (finOfNat? 3) (include_str "states_000.json")

/-- Every witness passes `checkStateWitness`. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem all_checkStateWitness_witnesses :
    witnesses.all (checkStateWitness paramsOne structureA3 fuel cert) = true := by
  native_decide

/-- The states of the witnesses. -/
def states : List (List (StrandData (Fin 3) 2)) :=
  [[.black 0, .black 1, .black 2, .black 1, .red 0, .red 1],
   [.black 0, .black 1, .black 2, .red 0, .black 1, .red 1],
   [.black 0, .black 1, .black 2, .red 0, .red 1, .black 1],
   [.black 0, .black 1, .red 0, .red 1, .black 1, .black 2],
   [.black 0, .black 2, .black 1, .red 0, .red 1, .black 1],
   [.black 0, .black 2, .red 0, .black 1, .red 1, .black 1],
   [.black 0, .red 0, .black 1, .black 2, .red 1, .black 1],
   [.black 0, .red 0, .black 1, .red 1, .black 1, .black 2],
   [.black 1, .black 0, .black 2, .black 1, .red 0, .red 1],
   [.black 1, .black 0, .black 2, .red 0, .black 1, .red 1],
   [.black 1, .black 0, .black 2, .red 0, .red 1, .black 1],
   [.black 1, .black 0, .red 0, .black 1, .black 2, .red 1],
   [.black 1, .black 0, .red 0, .red 1, .black 1, .black 2],
   [.black 1, .black 2, .black 1, .black 0, .red 0, .red 1],
   [.black 1, .black 2, .red 0, .black 1, .black 0, .red 1]]

/-- The states of the witnesses that are contracting homotopies. -/
def acyclic : List (List (StrandData (Fin 3) 2)) :=
  [[.black 0, .black 1, .black 2, .black 1, .red 0, .red 1],
   [.black 0, .black 1, .black 2, .red 0, .black 1, .red 1],
   [.black 0, .black 1, .black 2, .red 0, .red 1, .black 1],
   [.black 0, .black 1, .red 0, .red 1, .black 1, .black 2],
   [.black 0, .black 2, .black 1, .red 0, .red 1, .black 1],
   [.black 0, .black 2, .red 0, .black 1, .red 1, .black 1],
   [.black 0, .red 0, .black 1, .black 2, .red 1, .black 1],
   [.black 0, .red 0, .black 1, .red 1, .black 1, .black 2],
   [.black 1, .black 0, .black 2, .black 1, .red 0, .red 1],
   [.black 1, .black 0, .black 2, .red 0, .black 1, .red 1],
   [.black 1, .black 0, .black 2, .red 0, .red 1, .black 1],
   [.black 1, .black 0, .red 0, .black 1, .black 2, .red 1],
   [.black 1, .black 0, .red 0, .red 1, .black 1, .black 2],
   [.black 1, .black 2, .black 1, .black 0, .red 0, .red 1],
   [.black 1, .black 2, .red 0, .black 1, .black 0, .red 1]]

/-- The list `states` is the list of the states of the witnesses. This is a compiled
evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem map_state_witnesses : witnesses.map (·.state) = states := by native_decide

/-- The list `acyclic` is the list of the states of the witnesses that are contracting
homotopies. This is a compiled evaluation: it depends on an axiom that `native_decide` adds for
it. -/
theorem acyclicStates_witnesses : acyclicStates witnesses = acyclic := by native_decide

end KLRW.Certificate.Sl4Omega2.States000
