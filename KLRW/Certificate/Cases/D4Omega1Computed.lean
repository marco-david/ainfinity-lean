/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.Command
public import KLRW.Certificate.TypeD
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeD

/-! # A certificate for `D₄`, weight `ω₁`, over `ℤ`: a complex computed in this repository

The KLRW algebra of type `D₄` (the Dynkin diagram `KLRW.Certificate.dynkinD 4`, whose vertices
`0, 1, 2, 3` are the colours `1, 2, 3, 4` of the data, `1` being the central node) with black
strands `2α₁ + 2α₂ + α₃ + α₄` and two red strands, both labeled by the fundamental weight `ω₁`
(which is self-dual), over `ℤ` with all parameters equal to `1`.

The complex of `KLRW/Certificate/Cases/D4Omega1.lean`, the export of `klrw_project` for this case,
has coefficients `±1/2` and is a complex over `ℚ`. The complex of this file is computed from the
type and the state alone, by the command `klrw_complex` (`scripts/klrw_complex.py`; the file
`D4Omega1Computed/complex.json`), and its coefficients are integers: `±1`, and `±2` in 26 of
the 3770 components of the differential. It has 554 summands, `1, 9, 26, 35, 83, 76, 94, 76, 83,
35, 26, 9, 1` in the degrees `0` to `12`, as the export: 182 of the form `A e_Y`, and 260 and 112
of the form `A g` for the idempotent `g` of one and of two pairs of neighbouring strands of the
same colour.

The command `klrw_certificate` (`KLRW/Certificate/Command.lean`) reads the certificate `cert`
from the file. The kernel does not evaluate straightening, so the command evaluates
`KLRW.Certificate.RawCertificate.check` in compiled code (`native_decide`):
**`cert_summands_length` and `check_cert` each depend on an axiom that `native_decide` adds**,
that is, on the correctness of the Lean compiler. So do the chain complex `complex` over `ℤ`
and `complexOver S` over every commutative ring `S`. The script is not trusted: the theorems
are about the data that Lean read and checked.

`KLRW/Certificate/Cases/D4Omega1Retract.lean` proves that this complex is a minimal projective
resolution of the cup module: it reads the same data (`D4Omega1Retract/minimal.json` is a copy of
the file) and shows that the complex is a retract of a cone of cubes. A proof from witnesses of
exactness is not part of the build: it is in `data/d4_omega1_computed.tar.xz` (see
`data/README.md`).

Lake does not track the data file. Its SHA-256 hash is recorded here, so that this module is
rebuilt when the file is regenerated:
`6892afc4d349872024511916d7a9dd8775e65632df2eb3de0c5ffe4056db006b`
-/

@[expose] public section

namespace KLRW.Certificate.D4Omega1Computed

open KLRW KLRW.Straightening SimpleGraph CategoryTheory

klrw_complex "D4Omega1Computed/complex.json" for "D4_w1" at "W1 V1 V2 V3 V4 V2 V1 W1"

/-- The KLRW structure of type `D₄` with black strands `2α₁ + 2α₂ + α₃ + α₄` (the vertices
`0, 1, 2, 3`) and two red strands labeled `ω₁`. -/
def structureD4 : KLRWStructure (dynkinD 4) 2 where
  blackStrands :=
    2 • simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2 + simpleRoot _ 3
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 0]

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (dynkinD 4)

klrw_certificate "D4Omega1Computed/complex.json" for structureD4 with θ₁

/-- The complex of the certificate over an arbitrary commutative ring `S`, with all parameters
equal to `1` (`KLRWParams.one_map`): the base change of the complex over `ℤ`. It depends on the
`native_decide` axiom of `check_cert`. -/
noncomputable def complexOver (S : Type*) [CommRing S] :
    ChainComplex (Idempotents.Karoubi
      (Mat_ (KLRWCat ((θ₁).map (Int.castRingHom S)) structureD4))) ℕ :=
  cert.toChainComplexOver θ₁ structureD4 (Int.castRingHom S) check_cert

end KLRW.Certificate.D4Omega1Computed
