/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.Command
public import KLRW.Certificate.TypeA
meta import KLRW.BaseChange
meta import KLRW.Certificate.Basic
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeA

/-! # A certificate for `sl₅`, weight `ω₂`

The KLRW algebra of type `A₄` (the Dynkin diagram `SimpleGraph.pathGraph 4`, whose vertices
`0, 1, 2, 3` are the colours `1, 2, 3, 4` of the data) with black strands
`α₁ + 2α₂ + 2α₃ + α₄` and two red strands, labeled by the fundamental weight `ω₂` and its dual `ω₃`,
over `ℤ` with all parameters equal to `1`.

The command `klrw_certificate` (`KLRW/Certificate/Command.lean`) reads the certificate `cert`
from the export `data/kosz26_A4_w2.json` of `klrw_project`: a complex of 692 summands with
4847 components of the differential. It is too large for the kernel, so the command evaluates
`KLRW.Certificate.RawCertificate.check` in compiled code (`native_decide`):
**`cert_summands_length` and `check_cert` each depend on an axiom that `native_decide` adds**,
that is, on the correctness of the Lean compiler. So do the chain complex `complex` over `ℤ`
and `complexOver S` over every commutative ring `S`.

That the complex is a projective resolution is not part of the build: the data and the modules
that prove it are in `data/sl5_omega2.tar.xz` (see `data/README.md`).
-/

@[expose] public section

namespace KLRW.Certificate.Sl5Omega2

open KLRW KLRW.Straightening SimpleGraph CategoryTheory

/-- The KLRW structure of type `A₄` with black strands `α₁ + 2α₂ + 2α₃ + α₄` and two red strands
labeled `ω₂` and `ω₃`. -/
def structureA4 : KLRWStructure (pathGraph 4) 2 where
  blackStrands := simpleRoot _ 0 + 2 • simpleRoot _ 1 + 2 • simpleRoot _ 2 + simpleRoot _ 3
  redStrands := ![fundamentalWeight _ 1, fundamentalWeight _ 2]

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (pathGraph 4)

klrw_certificate "../../data/kosz26_A4_w2.json" for structureA4 with θ₁

/-- The complex of the certificate over an arbitrary commutative ring `S`, with all parameters
equal to `1` (`KLRWParams.one_map`): the base change of the complex over `ℤ`. It depends on the
`native_decide` axiom of `check_cert`. -/
noncomputable def complexOver (S : Type*) [CommRing S] :
    ChainComplex (Idempotents.Karoubi
      (Mat_ (KLRWCat ((θ₁).map (Int.castRingHom S)) structureA4))) ℕ :=
  cert.toChainComplexOver θ₁ structureA4 fuel (Int.castRingHom S) check_cert

end KLRW.Certificate.Sl5Omega2
