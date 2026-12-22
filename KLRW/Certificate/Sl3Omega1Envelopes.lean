/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RigidityCommand
public import KLRW.Certificate.Sl3Omega1
meta import KLRW.Certificate.RigidityCommand
meta import KLRW.Certificate.Sl3Omega1
meta import KLRW.Certificate.TypeA

/-! # The stable envelopes for `sl₃`, `ω₁`: the corrected differential is unique

The KLRW algebra `A` of type `A₂` with black strands `α₁ + α₂` and two red strands labeled `ω₁` and
`ω₂`, as in `KLRW/Certificate/Sl3Omega1.lean`, but with all parameters equal to `0`
(`KLRWParams.zero`). The reference implementation `klrw_project` builds the complex of the cup state
from 3 *stable envelopes* (4 summands each), whose differentials it corrects order by order in the
parameters. For each of them this file has

* `EnvelopeN.cert`, `EnvelopeN.check_cert`: the stable envelope with its differential `d₀` at the
  parameters `0`, read from `Sl3Omega1Envelopes/envelope_N.json` and checked: `d₀` squares to zero.
* `EnvelopeN.check_rigidity`, `EnvelopeN.isRigid`: the envelope is rigid (`KLRW.IsRigid`): a graded
  endomorphism of homological degree `-1` that anticommutes with `d₀` is a commutator of `d₀` with a
  graded endomorphism of homological degree `0`. The witness is read from
  `Sl3Omega1Envelopes/rigidity_N.json` and checked by `checkRigidity`.
* `EnvelopeN.exists_gauge`: **the corrected differential is unique to every order.** For parameters
  `θ` in a polynomial ring `ℤ[x_i]` that vanish at the origin, for instance the universal parameters
  `KLRW.univParams ℤ Γ` (`KLRW.univParams_map_constantCoeff`), two deformations `D`, `D'` of `d₀`
  (`RawCertificate.IsDeformation`: graded differentials over `θ` that are `d₀` at the origin) are
  gauge equivalent to every order: for every `N` there is a graded endomorphism `H` of homological
  degree `0`, zero at the origin, with `D' * (1 + H) ≡ (1 + H) * D` modulo the `N`-th power of the
  ideal of the variables.

The statement is about uniqueness. It does not say that a deformation exists (the reference
implementation computes one), `H` depends on `N`, and it concerns the stable envelopes, not the
complex of the cup state that is built from them by cones.

The data files are written by `python3 -I scripts/klrw_rigidity.py A 2 1 "W1 V1 V2 W2" --out
KLRW/Certificate/Sl3Omega1Envelopes`. The script is not trusted: the theorems are about the data
that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): in every namespace `EnvelopeN`, the
declarations `cert_summands_length`, `check_cert`, `complex`, `check_rigidity`, `isRigid` and
`exists_gauge` depend on the axioms that `native_decide` adds for these evaluations, that is, on the
correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`envelope_0.json`, `rigidity_0.json`, `envelope_1.json`, ...):
`15ef4d9bc0e7a9695fd9de98983a32bc11ae977227b3f934127c9b4762f55706`
`5f1a4f40ced53207f70d733753a0032714cb6a6a5f8120cf2fb93ccee9a563e9`
`d90630f0cf3e1ec15ef94c1b7f558237bff0fa18f524395a2d5bd03fffffda71`
`2ef881d02a7face8c5d631f9e3e6a7bfffe837c9b38e50a90d45e12fb6ef9405`
`34353b157da36591259b138f05b8ff9ae126cb96129365d98e04e59f0dedc299`
`151e2f3f2bf531c9be54d9f2f96457d33f0cb58514499ea55c1ee5b1f2a5e61c`
-/

@[expose] public section

namespace KLRW.Certificate.Sl3Omega1Envelopes

open KLRW

namespace Envelope0

klrw_certificate "Sl3Omega1Envelopes/envelope_0.json" for Sl3Omega1.structureA2
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 2)

klrw_rigidity "Sl3Omega1Envelopes/rigidity_0.json" for check_cert

end Envelope0

namespace Envelope1

klrw_certificate "Sl3Omega1Envelopes/envelope_1.json" for Sl3Omega1.structureA2
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 2)

klrw_rigidity "Sl3Omega1Envelopes/rigidity_1.json" for check_cert

end Envelope1

namespace Envelope2

klrw_certificate "Sl3Omega1Envelopes/envelope_2.json" for Sl3Omega1.structureA2
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 2)

klrw_rigidity "Sl3Omega1Envelopes/rigidity_2.json" for check_cert

end Envelope2

end KLRW.Certificate.Sl3Omega1Envelopes
