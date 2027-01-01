/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Strand.RawRetract

/-! # The test of a raw retract

The equations of a raw retract (`RawRetract.Equations`) are tested by the comparison of raw rows
(`checkRowsEq`). There are twelve comparisons: six for the rows of the new block, three for the rows
of the given block, and three for the single rows of the lifts. There is none for `d ≫ d = 0`.

The comparison of rows is used only through `leftEntry_eq_of_checkRowsEq`. So another test of rows
with the same conclusion can take its place.

## Main definitions

* `RawRetract.checkBlockRows`, `RawRetract.checkGivenRows`, `RawRetract.checkLiftRows`: the
  comparisons.
* `RawRetract.check`: the test.

## Main statements

* `RawRetract.equations_of_check`: soundness of the comparisons.
* `RawRetract.exists_isRetract_of_check`: the retract of a raw retract that passes the test.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n : ℕ}
variable {P : KLRWStructure Γ n} [CommRing S] {θ : KLRWParams S Γ}

namespace RawBlock.Describes

variable {K : AugmentedBlock θ P} {CK : RawBlock S V n} {eK : K.complex.ι → ℕ}
variable (hK : CK.Describes K eK)
include hK

/-- The matrix of the differential of `K`, from the raw data. -/
lemma leftDMatrix_eq : leftDMatrix K.complex =
    RawMatrix.leftMatrix θ P eK eK CK.cert.components :=
  Matrix.ext hK.isGivenBy.leftComponent_eq

end RawBlock.Describes

namespace RawRetract

/-! ## The test -/

section Check

variable [DecidableRel Γ.Adj] [DecidableEq S]

/-- The comparisons for the rows of the new block: the inclusion `f` absorbs the idempotents,
commutes with the differentials and is inverted by the retraction, the differential absorbs the
idempotents of the targets, and the augmentation is that of the given block after `f`. -/
def checkBlockRows (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (CK : RawBlock S V n)
    (r : RawRetract S V n) : Bool :=
  let E := r.block.cert
  let f := r.inclusion
  checkRowsEq θ P E.summands (f.rowComp (CK.cert.idemMatrix 1)) (fun _ => f) &&
    (checkRowsEq θ P E.summands (RawMatrix.rowComp (E.idemMatrix 1) f) (fun _ => f) &&
    (checkRowsEq θ P E.summands (f.rowComp CK.cert.components) (RawMatrix.rowComp E.components f) &&
    (checkRowsEq θ P E.summands (f.rowComp r.retraction) (fun _ => E.idemMatrix 1) &&
    (checkRowsEq θ P E.summands (RawMatrix.rowComp E.components (E.idemMatrix 1))
      (fun _ => E.components) &&
    checkRowsEq θ P E.summands (fun _ => r.block.augmentation) (f.rowComp CK.augmentation)))))

/-- The comparisons for the rows of the given block: the retraction absorbs the idempotents and
commutes with the differentials. -/
def checkGivenRows (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (CK : RawBlock S V n)
    (r : RawRetract S V n) : Bool :=
  let E := r.block.cert
  let g := r.retraction
  checkRowsEq θ P CK.cert.summands (g.rowComp (E.idemMatrix 1)) (fun _ => g) &&
    (checkRowsEq θ P CK.cert.summands (RawMatrix.rowComp (CK.cert.idemMatrix 1) g) (fun _ => g) &&
    checkRowsEq θ P CK.cert.summands (g.rowComp E.components)
      (RawMatrix.rowComp CK.cert.components g))

/-- The comparisons for the lifts of the generator: both rows absorb the idempotents, and the lifts
agree up to the boundary of the row `homotopy`. -/
def checkLiftRows (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (CK : RawBlock S V n)
    (r : RawRetract S V n) : Bool :=
  let v := r.block.lift
  let h := r.homotopy
  checkRowsEq θ P (CK.point 0) (v.rowComp (r.block.cert.idemMatrix 1)) (fun _ => v) &&
    (checkRowsEq θ P (CK.point 0) (h.rowComp (CK.cert.idemMatrix 1)) (fun _ => h) &&
    checkRowsEq θ P (CK.point 0)
      (fun a => v.rowComp r.inclusion a ++ h.rowComp CK.cert.components a) (fun _ => CK.lift))

/-- **The test of a retract** of the block with the raw data `CK`. -/
def check (θ : KLRWParams S Γ) (P : KLRWStructure Γ n) (CK : RawBlock S V n)
    (r : RawRetract S V n) : Bool :=
  r.checkShape P CK && (r.checkBlockRows θ P CK && (r.checkGivenRows θ P CK &&
    r.checkLiftRows θ P CK))

/-! ## Soundness -/

variable {r : RawRetract S V n} {K : AugmentedBlock θ P} {CK : RawBlock S V n}
variable {eK : K.complex.ι → ℕ} (hK : CK.Describes K eK) (hCK : CK.checkShape = true)
variable (hs : r.checkShape P CK = true)
include hK hs

/-- The augmentation of the new block. -/
lemma augmentation_eq_of_checkRowsEq (h : checkRowsEq θ P r.block.cert.summands
    (fun _ => r.block.augmentation) (r.inclusion.rowComp CK.augmentation) = true)
    (a : Fin r.block.cert.summands.length) : r.block.augmentation.leftEntry θ P a.1 0 =
      ∑ b, r.inclusionMatrix K eK a b * K.augmentation b := by
  have hf (u) (hu : u ∈ r.inclusion) :=
    (src_lt_and_tgt_lt_of_isMapEntry ((checkShape_iff.1 hs).2.2.2.1 u hu)).2
  simp only [hK.augmentation_eq]
  exact (leftEntry_eq_of_checkRowsEq h a.2 0).trans
    (hK.isGivenBy.numbering.sum_leftEntry_mul_leftEntry hf _ _ _).symm

omit hK in
/-- The lift of the new block absorbs the idempotents. -/
lemma lift_mul_idem_of_checkRowsEq (h : checkRowsEq θ P (CK.point 0)
    (r.block.lift.rowComp (r.block.cert.idemMatrix 1)) (fun _ => r.block.lift) = true)
    (a : Fin r.block.cert.summands.length) : r.block.lift.leftEntry θ P 0 a.1 *
      r.block.cert.summands[a].idem.leftInterp θ P = r.block.lift.leftEntry θ P 0 a.1 := by
  have hv (u) (hu : u ∈ r.block.lift) := (src_lt_and_tgt_lt_of_isMapEntry
    ((RawBlock.checkShape_iff.1 (checkShape_iff.1 hs).2.1).2.2 u hu)).2
  have := congrFun₂ (leftMatrix_mul_eq_of_checkRowsEq (A := CK.point 0) (e := fun _ : Unit => 0)
    (e' := Fin.val) (fun _ => Nat.zero_lt_one) (.fin_val _) hv h) () a
  rwa [← RawCertificate.idemLeftMatrix, RawCertificate.idemLeftMatrix_eq,
    Matrix.mul_diagonal] at this

/-- The lifts of the generator agree up to the boundary of the row. -/
lemma sum_lift_add_of_checkRowsEq (h : checkRowsEq θ P (CK.point 0)
    (fun a => r.block.lift.rowComp r.inclusion a ++ r.homotopy.rowComp CK.cert.components a)
      (fun _ => CK.lift) = true) (b : K.complex.ι) :
    ∑ a : Fin r.block.cert.summands.length,
      r.block.lift.leftEntry θ P 0 a.1 * r.inclusionMatrix K eK a b +
    ∑ c, r.homotopy.leftEntry θ P 0 (eK c) * leftComponent K.complex c b = K.lift b := by
  have hv (u) (hu : u ∈ r.block.lift) := (src_lt_and_tgt_lt_of_isMapEntry
    ((RawBlock.checkShape_iff.1 (checkShape_iff.1 hs).2.1).2.2 u hu)).2
  have hh (u) (hu : u ∈ r.homotopy) :=
    (src_lt_and_tgt_lt_of_isMapEntry ((checkShape_iff.1 hs).2.2.2.2.2 u hu)).2
  simp only [hK.isGivenBy.leftComponent_eq, hK.lift_eq]
  rw [← leftEntry_eq_of_checkRowsEq h Nat.zero_lt_one, RawMatrix.leftEntry_append]
  exact congrArg₂ _ ((IsNumbering.fin_val _).sum_leftEntry_mul_leftEntry hv _ _ _)
    (hK.isGivenBy.numbering.sum_leftEntry_mul_leftEntry hh _ _ _)

include hCK

/-- **Soundness of the comparisons of rows.** -/
theorem equations_of_check (h₁ : r.checkBlockRows θ P CK = true)
    (h₂ : r.checkGivenRows θ P CK = true) (h₃ : r.checkLiftRows θ P CK = true) :
    r.Equations K eK := by
  simp only [checkBlockRows, checkGivenRows, checkLiftRows, Bool.and_eq_true] at h₁ h₂ h₃
  have hs' := checkShape_iff.1 hs
  have hN := IsNumbering.fin_val r.block.cert.summands.length
  have hN' := hK.isGivenBy.numbering
  have hf (u) (hu : u ∈ r.inclusion) := (src_lt_and_tgt_lt_of_isMapEntry (hs'.2.2.2.1 u hu)).2
  have hg (u) (hu : u ∈ r.retraction) :=
    (src_lt_and_tgt_lt_of_isMapEntry (hs'.2.2.2.2.1 u hu)).2
  have hh (u) (hu : u ∈ r.homotopy) := (src_lt_and_tgt_lt_of_isMapEntry (hs'.2.2.2.2.2 u hu)).2
  have hi (u) (hu : u ∈ r.block.cert.idemMatrix 1) := RawCertificate.tgt_lt_of_mem_idemMatrix hu
  have hd (u) (hu : u ∈ r.block.cert.components) := (src_lt_and_tgt_lt_of_isMapEntry
    (RawCertificate.isMapEntry_of_checkShape (RawBlock.checkShape_iff.1 hs'.2.1).1 hu)).2
  have hd' (u) (hu : u ∈ CK.cert.components) := (src_lt_and_tgt_lt_of_isMapEntry
    (RawCertificate.isMapEntry_of_checkShape (RawBlock.checkShape_iff.1 hCK).1 hu)).2
  exact {
    inclusion_mul_idem :=
      hK.isGivenBy.leftEntry_mul_leftIdem_of_checkRowsEq Fin.isLt hf h₁.1
    idem_mul_inclusion := leftMatrix_mul_eq_of_checkRowsEq Fin.isLt hN hi h₁.2.1
    inclusion_mul_d := hK.leftDMatrix_eq ▸
      leftMatrix_mul_eq_mul_of_checkRowsEq Fin.isLt hN' hN hf hd h₁.2.2.1
    inclusion_mul_retraction := leftMatrix_mul_eq_of_checkRowsEq Fin.isLt hN' hf h₁.2.2.2.1
    d_mul_idem := leftMatrix_mul_eq_of_checkRowsEq Fin.isLt hN hd h₁.2.2.2.2.1
    retraction_mul_idem := leftMatrix_mul_eq_of_checkRowsEq hN'.lt hN hg h₂.1
    idem_mul_retraction :=
      hK.isGivenBy.leftIdem_mul_leftEntry_of_checkRowsEq h₂.2.1
    retraction_mul_d := hK.leftDMatrix_eq ▸
      leftMatrix_mul_eq_mul_of_checkRowsEq hN'.lt hN hN' hg hd' h₂.2.2
    augmentation_eq := augmentation_eq_of_checkRowsEq hK hs h₁.2.2.2.2.2
    lift_mul_idem := lift_mul_idem_of_checkRowsEq hs h₃.1
    homotopy_mul_idem := hK.isGivenBy.leftEntry_mul_leftIdem_of_checkRowsEq
      (A := CK.point 0)
      (e := fun _ : Unit => 0) (fun _ => Nat.zero_lt_one) hh h₃.2.1 ()
    sum_lift_add := sum_lift_add_of_checkRowsEq hK hs h₃.2.2 }

omit hs in
/-- **The retract of a raw retract that passes the test.** The glued crossings can be chosen. -/
theorem exists_isRetract_of_check (h : r.check θ P CK = true)
    (G : Finset (Fin (P.numStrands - 1))) : ∃ (E : AugmentedBlock θ P) (e : E.complex.ι → ℕ)
    (f : ChainMap E.complex K.complex) (g : ChainMap K.complex E.complex)
    (t : K.complex.ι → KLRWAlg θ P), r.block.Describes E e ∧ E.state = K.state ∧ E.glued = G ∧
      E.IsRetract K f g t := by
  simp only [check, Bool.and_eq_true] at h
  exact exists_isRetract hK h.1 (equations_of_check hK hCK h.1 h.2.1 h.2.2.1 h.2.2.2) G

end Check

end RawRetract

end KLRW.Certificate
