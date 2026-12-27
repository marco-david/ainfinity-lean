/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CommandSyntax
public import KLRW.Certificate.Display
public import KLRW.Certificate.Export
public import KLRW.Certificate.FamilyStates
public import KLRW.Certificate.GradedResolution
public import KLRW.Certificate.Minimal
public import KLRW.Certificate.ResolutionCommand
public import KLRW.Certificate.ResolutionRescaling
public import KLRW.Certificate.SolverCommand
public import KLRW.Certificate.WitnessCommand
public meta import Lean.Elab.Command
public meta import Lean.PrettyPrinter

/-! # Commands that assemble the projective resolution of a certificate

These commands read a complex and data files written by untrusted scripts, check them, and state
and prove the theorems of a case. `docs/commands.md` is an overview with the files that each
command reads and writes.

* `klrw_complex "complex.json" for "A2_w1" at "W1 V1 V2 W2"`: compute a complex if the file is
  missing. It declares nothing.
* `klrw_certificate "complex.json" for P with θ`: read the complex as `cert`, and prove
  `check_cert : cert.check θ P = true`.
* `klrw_witnesses "states.json" for hc` and `klrw_families "families.json" for hc`: check
  witnesses of exactness at single states, or for families of states, where `hc` is a proof such
  as `check_cert`.
* `klrw_resolution for hc at st from [M₁, ..., Mₖ] with "reductions.json" "factorizations.json"`:
  assemble the witnesses of the namespaces `Mᵢ`. The result is `exists_projectiveResolution`:
  the complex of the certificate is a projective resolution. Its corollaries are stated too.
* `klrw_resolve for hc at st in "Dir" from "complex.json"`: run a solver if the folder `Dir` has
  no data, and then `klrw_families`, `klrw_witnesses` and `klrw_resolution`.

The command `klrw_cup_case` (`KLRW/Certificate/CaseCommand.lean`) runs all of them for the cup
state of a minuscule fundamental weight. The type of vertices is `Fin n`. File names are relative
to the Lean file. The commands declare fixed names in the current namespace, so each case needs a
namespace of its own.

The commands are defined in four files, which this file re-exports:
`KLRW/Certificate/CommandSyntax.lean` (what they share), `KLRW/Certificate/WitnessCommand.lean`,
`KLRW/Certificate/ResolutionCommand.lean` and `KLRW/Certificate/SolverCommand.lean`.

## What is trusted

No file and no script: every theorem is about the data that Lean read, and that data passes a
check whose soundness is proved. **The checks are evaluated in compiled code** (`native_decide`):
the theorems depend on the axioms that `native_decide` adds for them, that is, on the correctness
of the Lean compiler. The default build interprets the checks, which is slow from 8 strands on;
`lake -f lakefile.compiled.toml build` compiles them (`data/README.md`).

## Imports

A module that uses the commands needs `meta import KLRW.Certificate.Command`, and a `meta import`
of every module with a constant or an instance that the checks evaluate: the Dynkin diagram
(`KLRW.Certificate.TypeA`, `KLRW.Certificate.TypeD`, ...), the certificate and the KLRW structure.
A missing one shows as "... is not accessible here" or "could not find native implementation".

Lake does not track the data files: a module is rebuilt when its source changes, not when its
data does. The modules that the solver writes record a hash of their data for this reason.
-/
