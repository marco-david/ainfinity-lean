/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.IntAway
public import KLRW.Certificate.RetractConeExport

/-! # Integral certificates with scaled rows

This file reduces a second format for cones over retracts of cubes to certificates over
`ℤ[1 / N]` (`KLRW.Certificate.intAway N`). All coefficients in this format are integers, and every
row comes with an integer, its scale. The certificate that is meant is obtained by dividing every
row by its scale.

For example, let `e` be an element with `e * e = 2 * e` whose half is the idempotent of a summand.
The format stores `e` with the scale `2`. In general a scaled idempotent `e'` with the scale `c`
satisfies `e' * e' = c * e'`. The scales of the inclusion and of the retraction are independent.

The rows of the summand `a` of the complex, that is, its idempotent and the components of the
differential, of the inclusion and of the witness `leading` that start at `a`, share one scale. So
do the rows of a summand of a cube in the retraction and in the homotopy.

There is no second checker and no second soundness proof: the divided data is an ordinary
certificate over `ℤ[1 / N]`, and `RawCertificate.check` and `checkRetractCone` are run on it. A
scale that does not divide a power of `N` is read as an inverse `0`, so that the row is zero.

## Main definitions

* `KLRW.Certificate.RawMatrix.divRows`, `KLRW.Certificate.RawCertificate.divRows`,
  `KLRW.Certificate.RetractBlock.divRows`: divide the rows by their scales.
* `KLRW.Certificate.scalesOfExport`: read a list of scales from a JSON file.

## Main statements

* `KLRW.Certificate.intAway.intCast_mul_inv`: the inverse of a scale is its inverse.
-/

@[expose] public section

namespace KLRW.Certificate

open Lean KLRW.Straightening

/-- If the integer `c ≠ 0` divides a power of `N` that the reader tests, `intAway.inv N c` is its
inverse in `ℤ[1 / N]`. -/
lemma intAway.intCast_mul_inv {N : ℕ} {c : ℤ} (hc : c ≠ 0)
    (h : ((c : ℚ)⁻¹).den ∣ N ^ (Nat.log2 ((c : ℚ)⁻¹).den + 1)) : (c : intAway N) * inv N c = 1 := by
  rw [inv, ofRat?, dite_eq_left h]
  exact Subtype.ext (mul_inv_cancel₀ (Int.cast_ne_zero.2 hc))

deriving instance DecidableEq for RawSummand, RawComponent, RawCertificate

variable {S₀ V : Type*} {numRed : ℕ}

/-- The raw element `x` with integral coefficients, divided by the integer `c`, over
`ℤ[1 / N]`. -/
def divElt (N : ℕ) (c : ℤ) (x : RawElt ℤ V numRed) : RawElt (intAway N) V numRed :=
  let i := intAway.inv N c
  x.mapCoeff fun z : ℤ => (z : intAway N) * i

/-- The raw matrix `x` with integral coefficients, with the row `a` divided by `scales[a]`, over
`ℤ[1 / N]`. A missing scale is `1`. -/
def RawMatrix.divRows (N : ℕ) (scales : List ℤ) (x : RawMatrix ℤ V numRed) :
    RawMatrix (intAway N) V numRed :=
  let scales := scales.toArray
  x.map fun u => ⟨u.src, u.tgt, divElt N (scales.getD u.src 1) u.elt⟩

/-- The certificate `cert` with integral coefficients, with the idempotent of the summand `a` and
the components from `a` divided by `scales[a]`, over `ℤ[1 / N]`. -/
def RawCertificate.divRows (N : ℕ) (scales : List ℤ) (cert : RawCertificate ℤ V numRed) :
    RawCertificate (intAway N) V numRed where
  summands := cert.summands.zipIdx.map fun s =>
    ⟨s.1.state, divElt N (scales.getD s.2 1) s.1.idem, s.1.hdeg, s.1.offset, s.1.label⟩
  components := RawMatrix.divRows N scales cert.components

/-- The block `B` with integral matrices, with the rows of the complex divided by `scales` and the
rows of the cube divided by `cubeScales`, over `ℤ[1 / N]`. -/
def RetractBlock.divRows [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {P : KLRWStructure Γ 2}
    (N : ℕ) (scales cubeScales : List ℤ) (B : RetractBlock S₀ ℤ P) :
    RetractBlock S₀ (intAway N) P where
  state := B.state
  cube := B.cube
  lo := B.lo
  hi := B.hi
  inclusion := RawMatrix.divRows N scales B.inclusion
  retraction := RawMatrix.divRows N cubeScales B.retraction
  homotopy := RawMatrix.divRows N cubeScales B.homotopy
  leading := RawMatrix.divRows N scales B.leading

/-- The list of integers in the field `key` of a JSON file: `"scales"`, the scales of the summands,
in the file of the complex, and `"cube_scales"`, the scales of the summands of the cube, in the file
of a block. A field that cannot be read gives the empty list, that is, all scales `1`. -/
def scalesOfExport (key s : String) : List ℤ :=
  (listFieldOfString? key (·.getInt?) s).toOption.getD []

end KLRW.Certificate
