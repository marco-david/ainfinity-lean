/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Cases.Sl4Omega2ComputedCertificate
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cases.Sl4Omega2ComputedCertificate

/-! # The cup module for `sl₄`, `ω₂`: the resolution, proved from family witnesses

`KLRW/Certificate/Cases/Sl4Omega2Computed.lean` proves that the complex of its certificate `cert` is
a projective resolution, from witnesses of exactness at 28 base states and reductions of the other
152 states. This file proves the same statement, for the same certificate, from another kind of
data: one contracting homotopy for each *family* of states (`KLRW/Certificate/Family.lean`).

A family is the set of states that have given strands in each block of a cutting of the
positions into consecutive blocks. The complexes of morphisms from the states of a family have
one contracting homotopy that is linear over the diagrams inside the blocks, and its values on
the shuffles into the states of the summands are the witness. Here 10 families hold 178 of the
180 states (six have blocks of the sizes `5, 1` or `1, 5`, and four of the sizes `4, 1, 1` or
`1, 1, 4`), with 100 or 200 values each. Of the other two states, the cup state has a
comparison with a Koszul complex, as before, and the state with the strands of the colours `1`
and `3` exchanged is reduced to the cup state: the double crossing of these two strands is the
identity, which factors the identity of that state through the cup state.

The data is written by the solver `scripts/klrw_families.py`, the default of `klrw_resolve`,
from `Sl4Omega2Computed/complex.json`. It is not trusted: the theorems are about the data that
Lean read and checked.

* The colour `2` is repeated, and some summands have a non-zero offset
  (`exists_offset_ne_zero`): the offset of every summand is `stateOffset` of its state
  (`offset_eq_stateOffset`), so `P_n` is generated in the degrees `n + stateOffset`
  (`isGradedComplex_stateOffset`).
* The non-acyclic states are the cup state and the state reduced to it, and their summands are
  in the degrees `0`, `2`, `4`, `4`, `6`, `8`, so no component of the differential joins two of
  them: the resolution is minimal (`comp_leftDRestrict_eq_zero`).

**The checks are compiled evaluations** (`native_decide`): `projectiveResolution`,
`exists_offset_ne_zero` and every theorem that the command states, except `isValid_cupState`,
depend on axioms that `native_decide` adds, most of them also on that of
`Sl4Omega2Computed.check_cert`, that is, on the correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`families_000.json`, `families_001.json`,
`families_002.json`, `states_000.json`, `factorizations.json`, `reductions.json`):
`0cb3879e8715eca37f4e1cc673b35ab4e48c5c56aac1206dfd400fa9b56a2db4`
`519b3302b7343495fad33eb6a7eafbfade8aee60cfa197df10d7deed0ac829df`
`70c4515fef4fb0ad6bfba3da8f608a5474ae03ce2ea452aa400d45d7b24f9d2d`
`6d57e322a4e079e14fa139d3ee3c0d9be4bfd678721e5c71edeb59d5e41ea5c1`
`f620d512654b52b26ba9924acd842a0fd9cb53bf64535730cc8adb88754e3f02`
`bfb76ced215c6167bee703ed96661a40f32105e050ef8bffbdd7a664fb6f9dfc`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Families

open KLRW

klrw_resolve for Sl4Omega2Computed.check_cert at Sl4Omega2Computed.cupState
  in "Sl4Omega2Families" from "Sl4Omega2Computed/complex.json" with families

/-- Some summand has a non-zero offset, so the resolution is not generated in the homological
degrees alone: the command does not state `isGradedComplex_deg` here. This is a compiled
evaluation: it depends on an axiom that `native_decide` adds for it. -/
theorem exists_offset_ne_zero : ∃ s ∈ Sl4Omega2Computed.cert.summands, s.offset ≠ 0 := by
  native_decide

end KLRW.Certificate.Sl4Omega2Families
