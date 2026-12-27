/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.TypeA
public import KLRW.Certificate.Sl4Omega2Data
meta import KLRW.Certificate.Command
meta import KLRW.Certificate.TypeA
meta import KLRW.Certificate.Sl4Omega2Data

/-! # A certificate for `sl₄`, weight `ω₂`

The KLRW algebra of type `A₃` (the Dynkin diagram `SimpleGraph.pathGraph 3`, whose vertices
`0, 1, 2` are the colours `1, 2, 3` of the data) with black strands `α₁ + 2α₂ + α₃` and two red
strands, both labeled by the fundamental weight `ω₂`, over `ℤ` with all parameters equal to `1`.

The certificate `cert` (from `KLRW.Certificate.Sl4Omega2Data`) is a complex of 100 summands with
432 components of the differential. The theorems below check it with
`KLRW.Certificate.RawCertificate.check`, evaluated in compiled code (`native_decide`): the kernel
cannot evaluate the straightening, which is defined by well-founded recursion. So `check_cert`,
`complex`, `complexOver` and `checkRow_certDoubled` depend on an axiom that `native_decide` adds,
that is, on the correctness of the Lean compiler. The result is the chain complex `complex` of
formal direct summands of the KLRW category over `ℤ`, and `complexOver S` over every commutative
ring `S`.

`certDoubled` doubles one component; it is not a complex, and `checkRow` fails on it.

`KLRW/Certificate/Sl4Omega2/Resolution.lean` proves that the complex is a projective resolution
of the cup module (`exists_projectiveResolution`).
-/

@[expose] public section

namespace KLRW.Certificate.Sl4Omega2

open KLRW KLRW.Straightening SimpleGraph CategoryTheory

/-- The KLRW structure of type `A₃` with black strands `α₁ + 2α₂ + α₃` and two red strands
labeled `ω₂`. -/
def structureA3 : KLRWStructure (pathGraph 3) 2 where
  blackStrands := simpleRoot _ 0 + 2 • simpleRoot _ 1 + simpleRoot _ 2
  redStrands _ := fundamentalWeight _ 1

/-- The structure of the cup state of `𝔰𝔩₄` with `ω₂` has weight zero. -/
theorem weight_structureA3 : structureA3.weight = 0 := by decide +kernel

/-- All parameters equal to `1`, over `ℤ`. -/
local notation "θ₁" => KLRWParams.one ℤ (pathGraph 3)

/-- The certificate, with coefficients in `ℤ`. -/
def cert : RawCertificate ℤ (Fin 3) 2 :=
  RawCertificate.ofCompact id summandData componentData

/-! ## The certificate passes the check -/

/-- The certificate has 100 summands. -/
theorem cert_summands_length : cert.summands.length = 100 := by decide +kernel

/-- The certificate passes the check. This is a compiled evaluation: it depends on an axiom that
`native_decide` adds for it. -/
theorem check_cert : cert.check θ₁ structureA3 = true := by
  native_decide

/-! ## The complex -/

/-- The complex of the certificate as a chain complex of formal direct summands of the KLRW
category over `ℤ`. It depends on the `native_decide` axiom of `check_cert`. -/
noncomputable def complex :
    ChainComplex (Idempotents.Karoubi (Mat_ (KLRWCat θ₁ structureA3))) ℕ :=
  cert.toChainComplexOfCheck θ₁ structureA3 check_cert

/-- The complex of the certificate over an arbitrary commutative ring `S`, with all parameters
equal to `1` (`KLRWParams.one_map`): the base change of the complex over `ℤ`. It depends on the
`native_decide` axiom of `check_cert`. -/
noncomputable def complexOver (S : Type*) [CommRing S] :
    ChainComplex (Idempotents.Karoubi
      (Mat_ (KLRWCat ((θ₁).map (Int.castRingHom S)) structureA3))) ℕ :=
  cert.toChainComplexOver θ₁ structureA3 (Int.castRingHom S) check_cert

/-! ## Negative control -/

/-- The certificate with the component from summand `46` to summand `30` doubled. It is not a
complex: row `46` fails the check (`checkRow_certDoubled`). -/
def certDoubled : RawCertificate ℤ (Fin 3) 2 :=
  { cert with
    components := cert.components.map fun x =>
      if x.src = 46 ∧ x.tgt = 30 then { x with elt := x.elt.smul 2 } else x }

/-- The check of row `46` fails on `certDoubled`. This is a compiled evaluation: it depends on an
axiom that `native_decide` adds for it. -/
theorem checkRow_certDoubled : checkRow θ₁ structureA3 certDoubled 46 = false := by
  native_decide

end KLRW.Certificate.Sl4Omega2
