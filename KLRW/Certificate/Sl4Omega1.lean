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

/-! # The cup module for `sl₄`, `ω₁`: a projective resolution computed in this repository

The KLRW algebra `A` of type `A₃` (the Dynkin diagram `SimpleGraph.pathGraph 3`, with the vertices
`0, 1, 2` for the colours `1, 2, 3` of the data), with black strands `α₁ + α₂ + α₃` and two red
strands, labeled by the fundamental weight `ω₁` and its dual `ω₃`, over `ℤ` with all parameters
equal to `1`. Let `X` be the state `cupState` and `f` the violated idempotent. The theorem
`exists_projectiveResolution` of this file says: there is a projective resolution of the left module
`A e_X / A f A e_X` whose complex is the complex of projective left modules of the certificate
`cert`. The theorem `exists_projectiveResolution_baseChange` says the same over every commutative
ring.

Everything is done by the commands of `KLRW/Certificate/Command.lean`, from the type and the state
alone; no file of `klrw_project` is used.

* `klrw_complex` computes the complex, the file `Sl4Omega1/complex.json`, if it is missing
  (`scripts/klrw_complex.py`: the linear strand, 32 summands, `1, 4, 7, 8, 7, 4, 1` in the degrees
  `0` to `6`, and 96 components of the differential).
* `klrw_certificate` reads this file and checks that it is a complex of projective modules.
* `klrw_resolve` reads the other files of `Sl4Omega1/` and proves the theorems. These files were
  written by the solver `scripts/klrw_homotopy.py`: witnesses of exactness at 15 base states,
  reductions of the other 45 of the 60 states to these, and the factorizations in degree `0`
  (none is needed here: every summand of degree `1` sits at a violated state).

In this case the contracting homotopies are stored in the smallest form: modulo the dots, and
without their boundaries, which the check computes itself
(`KLRW.Certificate.checkStateHomotopyModDotsAuto`, `KLRW/Certificate/HomotopyModDots.lean`). The
solver writes this form with the option `--mod-dots-images`:

```
python3 scripts/klrw_homotopy.py KLRW/Certificate/Sl4Omega1/complex.json --all --reduce \
  --json-dir KLRW/Certificate/Sl4Omega1 --chunk 15 --mod-dots-images
```

The command `klrw_resolve` is therefore used without `from`: it does not start the solver, which
it would have write the homotopies with their boundaries.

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
`73de180de11c0097f878dbc1e9359e29360a2df56adcc0a9e4513d5e02f267ca`
`a629854768822da14723f804104e7028a877644c417e9835dbc468ebaa5bf144`
`6091b07628291050b6df0089e2f00d23fdcbb796076343e6be578858ea57a5de`
`0b07384a39021530eb653221db29df8fefeb1e6d0fa757d191122a180d59ea6a`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega1

open KLRW

klrw_complex "Sl4Omega1/complex.json" for "A3_w1" at "W1 V1 V2 V3 W3"

/-- The KLRW structure of type `A₃` with black strands `α₁ + α₂ + α₃` and two red strands
labeled `ω₁` and `ω₃`. -/
def structureA3 : KLRWStructure (SimpleGraph.pathGraph 3) 2 where
  blackStrands := simpleRoot _ 0 + simpleRoot _ 1 + simpleRoot _ 2
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 2]

klrw_certificate "Sl4Omega1/complex.json" for structureA3
  with KLRWParams.one ℤ (SimpleGraph.pathGraph 3)

/-- The state of the first summand of the complex: the black strands `1, 2, 3` between the two
red strands. -/
def cupState : List (StrandData (Fin 3) 2) :=
  [.red 0, .black 0, .black 1, .black 2, .red 1]

klrw_resolve for check_cert at cupState in "Sl4Omega1"

end KLRW.Certificate.Sl4Omega1
