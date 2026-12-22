/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.RigidityCommand
public import KLRW.Certificate.Sl2Omega1
meta import KLRW.Certificate.RigidityCommand
meta import KLRW.Certificate.Sl2Omega1
meta import KLRW.Certificate.TypeA

/-! # The stable envelopes for `sl₂`, `ω₁`: the corrected differential is unique

The KLRW algebra `A` of type `A₁` with the black strand `α₁` and two red strands labeled `ω₁`, as in
`KLRW/Certificate/Sl2Omega1.lean`, but with all parameters equal to `0` (`KLRWParams.zero`). The
reference implementation `klrw_project` builds the complex of the cup state from 2 *stable
envelopes* (2 summands each), whose differentials it corrects order by order in the parameters. For
each of them this file has

* `EnvelopeN.cert`, `EnvelopeN.check_cert`: the stable envelope with its differential `d₀` at the
  parameters `0`, read from `Sl2Omega1Envelopes/envelope_N.json` and checked: `d₀` squares to zero.
* `EnvelopeN.check_rigidity`, `EnvelopeN.isRigid`: the envelope is rigid (`KLRW.IsRigid`): a graded
  endomorphism of homological degree `-1` that anticommutes with `d₀` is a commutator of `d₀` with a
  graded endomorphism of homological degree `0`. The witness is read from
  `Sl2Omega1Envelopes/rigidity_N.json` and checked by `checkRigidity`.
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

The data files are written by `python3 -I scripts/klrw_rigidity.py A 1 1 "W1 V1 W1" --out
KLRW/Certificate/Sl2Omega1Envelopes`. The script is not trusted: the theorems are about the data
that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): in every namespace `EnvelopeN`, the
declarations `cert_summands_length`, `check_cert`, `complex`, `check_rigidity`, `isRigid` and
`exists_gauge` depend on the axioms that `native_decide` adds for these evaluations, that is, on the
correctness of the Lean compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module is
rebuilt when the data is regenerated (`envelope_0.json`, `rigidity_0.json`, `envelope_1.json`, ...):
`4af705669eb8a947113eafc941c518c1990e8d4c81a19d1a72dcd74fa53c72a9`
`73eb6acacc9152edb3bc096b04da56b79e17800e98bafe3e8d9695618eacf27e`
`c0d66e886d5f3eefbc1ff6425028d2429cc789d6c14152ef41b3b17191f20294`
`71cb6cb57f944cf91d4057b9dc3160a4c97a98196a8989e05693083036b1290b`
-/

@[expose] public section

namespace KLRW.Certificate.Sl2Omega1Envelopes

open KLRW

namespace Envelope0

klrw_certificate "Sl2Omega1Envelopes/envelope_0.json" for Sl2Omega1.structureA1
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 1)

klrw_rigidity "Sl2Omega1Envelopes/rigidity_0.json" for check_cert

end Envelope0

namespace Envelope1

klrw_certificate "Sl2Omega1Envelopes/envelope_1.json" for Sl2Omega1.structureA1
  with KLRWParams.zero ℤ (SimpleGraph.pathGraph 1)

klrw_rigidity "Sl2Omega1Envelopes/rigidity_1.json" for check_cert

end Envelope1

end KLRW.Certificate.Sl2Omega1Envelopes
