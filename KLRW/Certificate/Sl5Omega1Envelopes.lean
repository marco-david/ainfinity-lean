/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RigidityCommand
public import KLRW.Certificate.Sl5Omega1
meta import KLRW.Certificate.RigidityCommand
meta import KLRW.Certificate.Sl5Omega1
meta import KLRW.Certificate.TypeA

/-! # The stable envelopes for `sl₅`, `ω₁`: the corrected differential is unique

The KLRW algebra `A` of type `A₄` with black strands `α₁ + α₂ + α₃ + α₄` and two red strands
labeled `ω₁` and `ω₄`, as in `KLRW/Certificate/Sl5Omega1.lean`, but with all parameters equal to `0`
(`KLRWParams.zero`). The reference implementation `klrw_project` builds the complex of the cup state
from 5 *stable envelopes* (16 summands each), whose differentials it corrects order by order in the
parameters. For each of them this file has

* `EnvelopeN.cert`, `EnvelopeN.check_cert`: the stable envelope with its differential `d₀` at the
  parameters `0`, read from `Sl5Omega1Envelopes/envelope_N.json` and checked: `d₀` squares to zero.
* `EnvelopeN.check_rigidity`, `EnvelopeN.isRigid`: the envelope is rigid (`KLRW.IsRigid`): a graded
  endomorphism of homological degree `-1` that anticommutes with `d₀` is a commutator of `d₀` with a
  graded endomorphism of homological degree `0`. The witness is read from
  `Sl5Omega1Envelopes/rigidity_N.json` and checked by `checkRigidity`.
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

For two deformations over the universal parameters that are also homogeneous for a total degree in
which all parameters have positive degrees, one `H` works exactly: apply
`RawCertificate.exists_gauge_eq_univParams` (`KLRW/Certificate/DeformationExact.lean`) to
`check_cert` and `check_rigidity`. That a deformation is homogeneous in this sense is a hypothesis,
which Lean does not check for the data.

The data files are written by `python3 -I scripts/klrw_rigidity.py A 4 1 "W1 V1 V2 V3 V4 W4" --out
KLRW/Certificate/Sl5Omega1Envelopes`. The script is not trusted: the theorems are about the data
that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): in every namespace `EnvelopeN`, the
declarations `cert_summands_length`, `check_cert`, `complex`, `check_rigidity`, `isRigid` and
`exists_gauge` depend on the axioms that `native_decide` adds for these evaluations, that is, on the
correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`envelope_0.json`, `rigidity_0.json`, `envelope_1.json`, ...):
`f566afb151388f9c9515678680a3f3df71eef0a045197a7156bf863389d87532`
`16e51116f422ee072e5ff54c0bb42c5074e8690e5c8e4690f15f5e3831cb5b74`
`8c86a50dfa2583cb658ca8d5fdf269dad6cea2b6660bfbb3c1879ab4930e129f`
`4029ce877c5e0c35b5ab414835d223bdc2beaca5806710979f5bd8b9533aed39`
`6c8a6c2f21c2c7dd6d49243cb22fd65b38e298a4aa914dc2672cc2d7896f5bed`
`e520331eb202d20d910afe9c36b4dcfe376848384c40c542c45453d49689634d`
`2857c36bbed01805c165b1288f8eb1b079712965a38e565f01d1c4cae282eb48`
`4bc706017ecfdae67cc7a00929151196acea098aa0ad345aecd57f32fd81bf0d`
`eaca7e054bc078e3311884fb6424ce6a1f186b620065ec8c862efde402155955`
`14ce0f51ea9a77870bf0fcb8efa2aac071737005fa74e799cecf59b0c9494986`
-/

@[expose] public section

namespace KLRW.Certificate.Sl5Omega1Envelopes

open KLRW

namespace Envelope0

klrw_certificate "Sl5Omega1Envelopes/envelope_0.json" for Sl5Omega1.structureA4
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 4)

klrw_rigidity "Sl5Omega1Envelopes/rigidity_0.json" for check_cert

end Envelope0

namespace Envelope1

klrw_certificate "Sl5Omega1Envelopes/envelope_1.json" for Sl5Omega1.structureA4
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 4)

klrw_rigidity "Sl5Omega1Envelopes/rigidity_1.json" for check_cert

end Envelope1

namespace Envelope2

klrw_certificate "Sl5Omega1Envelopes/envelope_2.json" for Sl5Omega1.structureA4
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 4)

klrw_rigidity "Sl5Omega1Envelopes/rigidity_2.json" for check_cert

end Envelope2

namespace Envelope3

klrw_certificate "Sl5Omega1Envelopes/envelope_3.json" for Sl5Omega1.structureA4
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 4)

klrw_rigidity "Sl5Omega1Envelopes/rigidity_3.json" for check_cert

end Envelope3

namespace Envelope4

klrw_certificate "Sl5Omega1Envelopes/envelope_4.json" for Sl5Omega1.structureA4
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 4)

klrw_rigidity "Sl5Omega1Envelopes/rigidity_4.json" for check_cert

end Envelope4

end KLRW.Certificate.Sl5Omega1Envelopes
