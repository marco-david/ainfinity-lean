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

/-! # The cup module for `sl₃`, `ω₁`: the case as a tree of modules

This is the case of `KLRW/Certificate/Cases/Sl3Omega1.lean`, done in the way that is meant for the
large cases: the one command `klrw_cup_case "A2_w1" in "Sl3Omega1Modules" with modules`
(`KLRW/Certificate/CaseCommand.lean`) computes the complex and the witnesses of exactness with
the scripts of this repository, and it checks the complex, but not the witnesses. In place of
that it has the solver write Lean modules into the data folder `Sl3Omega1Modules/`, one for
each data file, and the module `Resolution` there, which has the theorems:

* this file defines the KLRW structure `structureA2` and the cup state `cupState`, and reads
  and checks the complex (`cert`, `check_cert`);
* `Sl3Omega1Modules/FamiliesNNN.lean` checks the witness of one family of states
  (`klrw_families`), and `Sl3Omega1Modules/States000.lean` the comparison with the Koszul
  complex at the cup state (`klrw_witnesses`); five families hold the other 11 of the 12 states;
* `Sl3Omega1Modules/Resolution.lean` (`klrw_resolution`) has
  `exists_projectiveResolution`, in the namespace of this file: there is a projective
  resolution of the left module `A e_X / A f A e_X` whose complex is the complex of projective
  left modules of the certificate `cert`, where `A` is the KLRW algebra of type `A₂` with black
  strands `α₁ + α₂` and red strands `ω₁` and `ω₂`, over `ℤ` with all parameters `1`, `X` is the
  cup state and `f` is the violated idempotent.

Lake builds these modules in parallel, each in a process of its own, so no process holds more
than one file of witnesses. For this case that changes nothing; at 10 strands the witnesses
of one family take gigabytes of memory to check, and there are dozens of families. The
generated modules are written when the folder has no module `Resolution`; they import this
file, so they are built after it: `lake build KLRW.Certificate.Cases.Sl3Omega1Modules.Resolution`
(for a large case with compiled modules, `lake -f lakefile.compiled.toml build ...`).

The two `example`s state the structure and the cup state again, which the command wrote. No
script is trusted: all theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): `cert_summands_length`,
`check_cert`, `complex`, and the theorems of the generated modules depend on the axioms that
`native_decide` adds for these evaluations, that is, on the correctness of the Lean compiler.

Lake does not track the data files. The SHA-256 hash of `complex.json` is recorded here, so
that this module is rebuilt when the file is regenerated; the generated modules record the
hashes of their files:
`de1fc0e8c9937fa3653a4ad08cd9a66f4cc8fdd007d2a0ed0a4695e36e16f0cc`
-/

@[expose] public section

namespace KLRW.Certificate.Sl3Omega1Modules

open KLRW

klrw_cup_case "A2_w1" in "Sl3Omega1Modules" with modules

-- The statement that the command generated: the KLRW structure and the cup state.
example : structureA2 =
    { blackStrands := simpleRoot _ 0 + simpleRoot _ 1
      redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 1] } := rfl

example : cupState = [.red 0, .black 0, .black 1, .red 1] := rfl

end KLRW.Certificate.Sl3Omega1Modules
