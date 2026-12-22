/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RigidityCommand
public import KLRW.Certificate.Sl4Omega2Computed
meta import KLRW.Certificate.RigidityCommand
meta import KLRW.Certificate.Sl4Omega2Computed
meta import KLRW.Certificate.TypeA

/-! # The stable envelopes for `sl₄`, `ω₂`: the corrected differential is unique

The KLRW algebra `A` of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands labeled
`ω₂`, as in `KLRW/Certificate/Sl4Omega2Computed.lean`, but with all parameters equal to `0`
(`KLRWParams.zero`). The reference implementation `klrw_project` builds the complex of the cup state
from 6 *stable envelopes* (16 summands each), whose differentials it corrects order by order in the
parameters. For each of them this file has

* `EnvelopeN.cert`, `EnvelopeN.check_cert`: the stable envelope with its differential `d₀` at the
  parameters `0`, read from `Sl4Omega2Envelopes/envelope_N.json` and checked: `d₀` squares to zero.
* `EnvelopeN.check_rigidity`, `EnvelopeN.isRigid`: the envelope is rigid (`KLRW.IsRigid`): a graded
  endomorphism of homological degree `-1` that anticommutes with `d₀` is a commutator of `d₀` with a
  graded endomorphism of homological degree `0`. The witness is read from
  `Sl4Omega2Envelopes/rigidity_N.json` and checked by `checkRigidity`.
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

The data files are written by `python3 -I scripts/klrw_rigidity.py A 3 2 "W2 V2 V1 V3 V2 W2" --out
KLRW/Certificate/Sl4Omega2Envelopes`. The script is not trusted: the theorems are about the data
that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): in every namespace `EnvelopeN`, the
declarations `cert_summands_length`, `check_cert`, `complex`, `check_rigidity`, `isRigid` and
`exists_gauge` depend on the axioms that `native_decide` adds for these evaluations, that is, on the
correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`envelope_0.json`, `rigidity_0.json`, `envelope_1.json`, ...):
`e1836c56c681042df0f147fbccfdcaeb7ef604f0df292c5bb764f88e4320fcb8`
`fb147d01825f96e69306aa792fbd535b3bbbc9cbd53617bc165113e02426cad4`
`bea55c0d6dc1284eb159370599e42b293b561f7448bb3eccb194278a941375e5`
`ca980e489860b45bdb646640d2c6c0c9316c3d3eb82fc97cfbbbe40bde3f0e98`
`f6c1cb0e69f28c1559d79fa4e966b85343c211a1fbec61de6f9ddca53e11168d`
`74e39abce6f3044ccbfe8f2d561cbd7578429b0971df75803d8673504d4319ce`
`d7ecf12ba7e3643821d15bf55c277ec64e025c494df3dd10c3cdcb31a5173ab1`
`cabdbc62888f760b112081e86ce87d5d95144b78aebad27f6cdcc473d31f0a08`
`23b3d3c94b3bdb192d9334760247bb66d002263565da85d356033dd9e212449a`
`f3950697c7bf6f839df105d2af10950474ccee873437d33ea2a550f3a02fa52d`
`c2102d8619b50b58aa8be0678a72f70e382ce3f61036dd3bda716f8691e160ff`
`190341dd5183622a140e9daf41dc88f9eb20dea1b7591fb4ea22e2900a3946c9`
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2Envelopes

open KLRW

namespace Envelope0

klrw_certificate "Sl4Omega2Envelopes/envelope_0.json" for Sl4Omega2Computed.structureA3
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 3)

klrw_rigidity "Sl4Omega2Envelopes/rigidity_0.json" for check_cert

end Envelope0

namespace Envelope1

klrw_certificate "Sl4Omega2Envelopes/envelope_1.json" for Sl4Omega2Computed.structureA3
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 3)

klrw_rigidity "Sl4Omega2Envelopes/rigidity_1.json" for check_cert

end Envelope1

namespace Envelope2

klrw_certificate "Sl4Omega2Envelopes/envelope_2.json" for Sl4Omega2Computed.structureA3
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 3)

klrw_rigidity "Sl4Omega2Envelopes/rigidity_2.json" for check_cert

end Envelope2

namespace Envelope3

klrw_certificate "Sl4Omega2Envelopes/envelope_3.json" for Sl4Omega2Computed.structureA3
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 3)

klrw_rigidity "Sl4Omega2Envelopes/rigidity_3.json" for check_cert

end Envelope3

namespace Envelope4

klrw_certificate "Sl4Omega2Envelopes/envelope_4.json" for Sl4Omega2Computed.structureA3
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 3)

klrw_rigidity "Sl4Omega2Envelopes/rigidity_4.json" for check_cert

end Envelope4

namespace Envelope5

klrw_certificate "Sl4Omega2Envelopes/envelope_5.json" for Sl4Omega2Computed.structureA3
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 3)

klrw_rigidity "Sl4Omega2Envelopes/rigidity_5.json" for check_cert

end Envelope5

end KLRW.Certificate.Sl4Omega2Envelopes
