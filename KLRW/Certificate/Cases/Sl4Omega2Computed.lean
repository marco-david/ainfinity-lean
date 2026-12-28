/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Command
public import KLRW.Certificate.Cases.Sl4Omega2ComputedCertificate
public import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.Cases.Sl4Omega2ComputedCertificate
meta import KLRW.Certificate.TypeA

/-! # The cup module for `sl₄`, `ω₂`: a projective resolution

The KLRW algebra `A` of type `A₃` (the vertices `0, 1, 2` of `SimpleGraph.pathGraph 3` are the
colours `1, 2, 3` of the data), with black strands `α₁ + 2α₂ + α₃` and two red strands labeled
`ω₂`, over `ℤ` with all parameters equal to `1`. Let `X` be the state `cupState` and `f` the
violated idempotent. `exists_projectiveResolution`: the complex of projective left modules of the
certificate `cert` is a projective resolution of `A e_X / A f A e_X`. The certificate, its check
and the state are in `KLRW/Certificate/Cases/Sl4Omega2ComputedCertificate.lean`.
`klrw_resolve` also states this over other rings and for all parameters that are units, and that the
resolution is graded and minimal (see `klrw_resolution` in `KLRW/Certificate/Command.lean`).

`KLRW/Certificate/Cases/Sl4Omega2/Resolution.lean` proves the same for the export of `klrw_project`;
here the complex is computed from the type and the state alone.

* The complex (`scripts/klrw_complex.py`) has 100 summands, `1, 6, 10, 24, 18, 24, 10, 6, 1` in
  the degrees `0` to `8`, and 435 components of the differential. The colour `2` occurs twice:
  60 summands are `A e_Y`, and the other 40 are `A g` for the idempotent `g` "a dot, then the
  crossing" at two neighbouring strands of colour `2`. The export of `klrw_project` has the same
  numbers of summands of both kinds in every degree.
* The witnesses (`scripts/klrw_homotopy.py`) are given at 28 of the 180 states; the other 152
  are reduced to these. One component from a summand of degree `1` starts at a state that is not
  violated; it has a factorization in degree `0`.

The scripts are not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): `projectiveResolution` and every theorem
that the command of this file states, except `isValid_cupState`, depend on the axioms that
`native_decide` adds, that is, on the correctness of the Lean compiler. So do the check and the
complex of the certificate.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`states_000.json`, `states_001.json`, `factorizations.json`,
`reductions.json`; the hash of `complex.json` is in the module of the certificate):
`72a73bdf7e39f140b9febdcd8cb2b5cf5e26d7d6ff548d3c158703f680bf5f71`
`9bb6116cdcd7e883ee1ddd5ef057f333d46c57ffa04ad84ad02227ca221bffd3`
`f620d512654b52b26ba9924acd842a0fd9cb53bf64535730cc8adb88754e3f02`
`8cb587a8e4dcf4572f0b9e19a0aa7d31161006b03ed4bc2b0d5f4117ab349c74`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Computed

open KLRW

klrw_resolve for check_cert at cupState in "Sl4Omega2Computed"
  from "Sl4Omega2Computed/complex.json" with reductions

end KLRW.Certificate.Sl4Omega2Computed
