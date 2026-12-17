/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.Command
public import KLRW.Certificate.TypeD
meta import KLRW.BaseChange
meta import KLRW.Certificate.Basic
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeD

/-! # A certificate for `D₄`, weight `ω₁`

The KLRW algebra of type `D₄` (the Dynkin diagram `KLRW.Certificate.dynkinD 4`, whose vertices
`0, 1, 2, 3` are the colours `1, 2, 3, 4` of the data, `1` being the central node) with black
strands `2α₁ + 2α₂ + α₃ + α₄` and two red strands, both labeled by the fundamental weight `ω₁`
(which is self-dual), over `ℚ` with all parameters equal to `1`. The coefficients of the
complex are not all integers (some are `±1/2`), so it is not defined over `ℤ`.

The command `klrw_certificate` (`KLRW/Certificate/Command.lean`) reads the certificate `cert`
from the export `data/kosz26L_D4_w1.json` of `klrw_project`: a complex of 554 summands with
3888 components of the differential. It is too large for the kernel, so the command evaluates
`KLRW.Certificate.RawCertificate.check` in compiled code (`native_decide`):
**`cert_summands_length` and `check_cert` each depend on an axiom that `native_decide` adds**,
that is, on the correctness of the Lean compiler. So does the chain complex `complex` over `ℚ`.

That the complex is a projective resolution is not part of the build: the data and the modules
that prove it are in `data/d4_omega1.tar.xz` (see `data/README.md`).
-/

@[expose] public section

namespace KLRW.Certificate.D4Omega1

open KLRW KLRW.Straightening SimpleGraph CategoryTheory

/-- The KLRW structure of type `D₄` with black strands `2α₁ + 2α₂ + α₃ + α₄` (the vertices
`0, 1, 2, 3`) and two red strands labeled `ω₁`. -/
def structureD4 : KLRWStructure (dynkinD 4) 2 where
  blackStrands :=
    2 • simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2 + simpleRoot _ 3
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 0]

/-- All parameters equal to `1`, over `ℚ`. -/
local notation "θ₁" => KLRWParams.one ℚ (dynkinD 4)

klrw_certificate "../../data/kosz26L_D4_w1.json" for structureD4 with θ₁

end KLRW.Certificate.D4Omega1
