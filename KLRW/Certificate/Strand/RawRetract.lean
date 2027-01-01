/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Strand.RawBlock
public import KLRW.Certificate.Strand.RawChainMap

/-! # Retracts of a given augmented block from raw data

Let `K` be an augmented block that is described by raw data (`RawBlock.Describes`). A smaller block
`E` is given by its own raw data and by three matrices: the inclusion `f` of `E` into `K`, the
retraction `g` of `K` onto `E`, and one row `h` by whose boundary the lifts of the generator differ.
If these matrices satisfy the equations `RawRetract.Equations`, there is an augmented block `E`
with these raw data, and it is a retract of `K` (`KLRW.AugmentedBlock.IsRetract`). The test of the
equations is in `KLRW/Certificate/Strand/RawRetractCheck.lean`.

The equation `d ≫ d = 0` for the differential `d` of `E` is not among them. With products written in
the order "first, then", and with the idempotents `1_E`, it follows from `d = d 1_E = d f g`,
`d f = f d_K` and `g d = d_K g`:
`d d = d f g d = f d_K d_K g = 0`.
The number of pairs of components in `d d` is the largest part of the test of a large complex.

## Main definitions

* `KLRW.leftDMatrix`: the matrix of the differential of a complex.
* `KLRW.AugmentedBlock.IsRetract`: the equations of a retract of augmented blocks.
* `RawRetract`: the raw data of a retract.
* `RawRetract.Equations`: the equations of the raw matrices in the KLRW algebra.
* `RawRetract.checkShape`: the test of the sources, the targets and the degrees.

## Main statements

* `KLRW.AugmentedBlock.IsRetract.isResolution`: a retract of a resolution is a resolution.
* `RawRetract.Equations.isComplex`: the differential of the new block squares to zero.
* `RawRetract.exists_isRetract`: the augmented block and the chain maps of a tested retract.
-/

@[expose] public section

namespace KLRW

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n : ℕ}
variable {P : KLRWStructure Γ n} [CommRing S] {θ : KLRWParams S Γ}

/-- The matrix of the differential of a complex, as a map of left modules. -/
noncomputable abbrev leftDMatrix (T : IdempotentSumComplex (KLRWCat θ P)) :
    Matrix T.ι T.ι (KLRWAlg θ P) := Matrix.of (leftComponent T)

/-- The matrix of the differential squares to zero. -/
lemma leftDMatrix_mul_self (T : IdempotentSumComplex (KLRWCat θ P)) :
    leftDMatrix T * leftDMatrix T = 0 := Matrix.ext (sum_leftComponent_mul_leftComponent T)

/-! ## Retracts of augmented blocks -/

/-- **A retract of an augmented block.** The chain map `f` followed by `g` is the identity of `E`,
the augmentation of `E` is that of `K` after `f`, and `f` maps the lift of the generator of `E` to
that of `K`, up to the boundary of the row `h`. -/
structure AugmentedBlock.IsRetract (E K : AugmentedBlock θ P) (f : ChainMap E.complex K.complex)
    (g : ChainMap K.complex E.complex) (h : K.complex.ι → KLRWAlg θ P) : Prop where
  /-- The inclusion followed by the retraction is the identity: the entries on the diagonal. -/
  sum_inclusion_mul_retraction : ∀ a, ∑ b, leftApp f a b * leftApp g b a = leftIdem E.complex a
  /-- The inclusion followed by the retraction is the identity: the other entries. -/
  sum_inclusion_mul_retraction_of_ne : ∀ a c, a ≠ c → ∑ b, leftApp f a b * leftApp g b c = 0
  /-- The augmentation of `E` is that of `K` after the inclusion. -/
  augmentation_eq : ∀ a, E.augmentation a = ∑ b, leftApp f a b * K.augmentation b
  /-- The row absorbs the idempotents of `K`. -/
  homotopy_mul_leftIdem : ∀ a, h a * leftIdem K.complex a = h a
  /-- The inclusion maps the lift of `E` to that of `K`, up to the boundary of the row. -/
  sum_lift_add : ∀ b, ∑ a, E.lift a * leftApp f a b + ∑ c, h c * leftComponent K.complex c b =
    K.lift b

/-- **A retract of a resolution is a resolution**, for the same state and the same glued
crossings. -/
theorem AugmentedBlock.IsRetract.isResolution {E K : AugmentedBlock θ P}
    {f : ChainMap E.complex K.complex} {g : ChainMap K.complex E.complex}
    {h : K.complex.ι → KLRWAlg θ P} (hr : E.IsRetract K f g h) (hK : K.IsResolution)
    (hstate : E.state = K.state) (hglued : E.glued = K.glued) : E.IsResolution :=
  hK.of_retract hstate hglued (rank := fun _ => 0) (hi := 1) (fun _ => one_pos)
    (isBlockRetract_of_chainMap f g (fun _ => one_pos) hr.sum_inclusion_mul_retraction
      hr.sum_inclusion_mul_retraction_of_ne) hr.augmentation_eq fun b _ => hr.sum_lift_add b

namespace Certificate

/-! ## Raw retracts -/

variable (S V n) in
/-- The raw data of a retract: the new block, the matrices of the inclusion and of the retraction,
and the row by whose boundary the lifts differ. The row has the source `0`. -/
structure RawRetract where
  /-- The new block. -/
  block : RawBlock S V n
  /-- The matrix of the inclusion, from the new block to the given one. -/
  inclusion : RawMatrix S V n
  /-- The matrix of the retraction, from the given block to the new one. -/
  retraction : RawMatrix S V n
  /-- The row by whose boundary the lifts differ. -/
  homotopy : RawMatrix S V n

namespace RawRetract

variable (r : RawRetract S V n) {K : AugmentedBlock θ P} {CK : RawBlock S V n}
variable {eK : K.complex.ι → ℕ}

/-- The matrix of the inclusion over the KLRW algebra. -/
noncomputable abbrev inclusionMatrix (K : AugmentedBlock θ P) (eK : K.complex.ι → ℕ) :
    Matrix (Fin r.block.cert.summands.length) K.complex.ι (KLRWAlg θ P) :=
  r.inclusion.leftMatrix θ P Fin.val eK

/-- The matrix of the retraction over the KLRW algebra. -/
noncomputable abbrev retractionMatrix (K : AugmentedBlock θ P) (eK : K.complex.ι → ℕ) :
    Matrix K.complex.ι (Fin r.block.cert.summands.length) (KLRWAlg θ P) :=
  r.retraction.leftMatrix θ P eK Fin.val

/-- The equations of a raw retract of `K` in the KLRW algebra. -/
structure Equations (K : AugmentedBlock θ P) (eK : K.complex.ι → ℕ) : Prop where
  /-- The inclusion absorbs the idempotents of `K`. -/
  inclusion_mul_idem : ∀ a b,
    r.inclusionMatrix K eK a b * leftIdem K.complex b = r.inclusionMatrix K eK a b
  /-- The inclusion absorbs the idempotents of the new block. -/
  idem_mul_inclusion :
    r.block.cert.idemLeftMatrix θ P * r.inclusionMatrix K eK = r.inclusionMatrix K eK
  /-- The inclusion commutes with the differentials. -/
  inclusion_mul_d : r.inclusionMatrix K eK * leftDMatrix K.complex =
    r.block.cert.dLeftMatrix θ P * r.inclusionMatrix K eK
  /-- The inclusion followed by the retraction is the identity. -/
  inclusion_mul_retraction :
    r.inclusionMatrix K eK * r.retractionMatrix K eK = r.block.cert.idemLeftMatrix θ P
  /-- The differential of the new block absorbs the idempotents of the targets. -/
  d_mul_idem : r.block.cert.dLeftMatrix θ P * r.block.cert.idemLeftMatrix θ P =
    r.block.cert.dLeftMatrix θ P
  /-- The retraction absorbs the idempotents of the new block. -/
  retraction_mul_idem :
    r.retractionMatrix K eK * r.block.cert.idemLeftMatrix θ P = r.retractionMatrix K eK
  /-- The retraction absorbs the idempotents of `K`. -/
  idem_mul_retraction : ∀ b a,
    leftIdem K.complex b * r.retractionMatrix K eK b a = r.retractionMatrix K eK b a
  /-- The retraction commutes with the differentials. -/
  retraction_mul_d : r.retractionMatrix K eK * r.block.cert.dLeftMatrix θ P =
    leftDMatrix K.complex * r.retractionMatrix K eK
  /-- The augmentation of the new block. -/
  augmentation_eq : ∀ a, r.block.augmentation.leftEntry θ P a.1 0 =
    ∑ b, r.inclusionMatrix K eK a b * K.augmentation b
  /-- The lift of the new block absorbs the idempotents. -/
  lift_mul_idem : ∀ a : Fin r.block.cert.summands.length, r.block.lift.leftEntry θ P 0 a.1 *
    r.block.cert.summands[a].idem.leftInterp θ P = r.block.lift.leftEntry θ P 0 a.1
  /-- The row absorbs the idempotents of `K`. -/
  homotopy_mul_idem : ∀ b, r.homotopy.leftEntry θ P 0 (eK b) * leftIdem K.complex b =
    r.homotopy.leftEntry θ P 0 (eK b)
  /-- The lifts of the generator agree up to the boundary of the row. -/
  sum_lift_add : ∀ b, ∑ a : Fin r.block.cert.summands.length,
      r.block.lift.leftEntry θ P 0 a.1 * r.inclusionMatrix K eK a b +
    ∑ c, r.homotopy.leftEntry θ P 0 (eK c) * leftComponent K.complex c b = K.lift b

/-- **The new block is a complex.** In particular its differential squares to zero. -/
theorem Equations.isComplex {r : RawRetract S V n} (h : r.Equations K eK) :
    r.block.cert.IsComplex θ P := by
  have hd : r.block.cert.idemLeftMatrix θ P * r.block.cert.dLeftMatrix θ P =
      r.block.cert.dLeftMatrix θ P := by
    rw [← h.inclusion_mul_retraction, Matrix.mul_assoc, h.retraction_mul_d, ← Matrix.mul_assoc,
      h.inclusion_mul_d, Matrix.mul_assoc, h.inclusion_mul_retraction, h.d_mul_idem]
  refine ⟨?_, hd, h.d_mul_idem, ?_⟩
  · nth_rw 1 [← h.inclusion_mul_retraction]
    rw [Matrix.mul_assoc, h.retraction_mul_idem, h.inclusion_mul_retraction]
  · nth_rw 1 [← h.d_mul_idem]
    rw [← h.inclusion_mul_retraction, ← Matrix.mul_assoc, Matrix.mul_assoc, h.retraction_mul_d,
      ← h.inclusion_mul_d, ← Matrix.mul_assoc, Matrix.mul_assoc _ (leftDMatrix _)
      (leftDMatrix _), leftDMatrix_mul_self, Matrix.mul_zero, Matrix.zero_mul]

/-! ## The augmented block of a retract -/

section Exists

variable {r}

/-- The test of the sources, the targets and the degrees of the data of a retract of the block with
the raw data `CK`, and of the states. Nothing is straightened. -/
def checkShape (P : KLRWStructure Γ n) (CK : RawBlock S V n) (r : RawRetract S V n) : Bool :=
  r.block.cert.checkStates P && r.block.checkShape && r.block.state = CK.state &&
    r.inclusion.all (isMapEntry 0 r.block.cert.summands CK.cert.summands) &&
      r.retraction.all (isMapEntry 0 CK.cert.summands r.block.cert.summands) &&
        r.homotopy.all (isMapEntry 0 (CK.point 1) CK.cert.summands)

omit [CommRing S] in
/-- The six tests of `checkShape`. -/
lemma checkShape_iff : r.checkShape P CK = true ↔ r.block.cert.checkStates P = true ∧
    r.block.checkShape = true ∧ r.block.state = CK.state ∧
      (∀ u ∈ r.inclusion, isMapEntry 0 r.block.cert.summands CK.cert.summands u = true) ∧
        (∀ u ∈ r.retraction, isMapEntry 0 CK.cert.summands r.block.cert.summands u = true) ∧
          ∀ u ∈ r.homotopy, isMapEntry 0 (CK.point 1) CK.cert.summands u = true := by
  simp only [checkShape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

variable (hK : CK.Describes K eK) (hs : r.checkShape P CK = true) (h : r.Equations K eK)
variable (G : Finset (Fin (P.numStrands - 1)))

/-- The augmentation of the new block ends at the state of `K`. -/
lemma Equations.augmentation_mul_idemMorph (h : r.Equations K eK)
    (a : Fin r.block.cert.summands.length) :
    r.block.augmentation.leftEntry θ P a 0 * idemMorph θ K.state =
      r.block.augmentation.leftEntry θ P a 0 := by
  rw [h.augmentation_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, K.augmentation_mul_idemMorph]

/-- The inclusion absorbs the idempotents of the new block, by entries. -/
lemma Equations.leftInterp_idem_mul_inclusion (h : r.Equations K eK)
    (a : Fin r.block.cert.summands.length) (b : K.complex.ι) :
    r.block.cert.summands[a].idem.leftInterp θ P * r.inclusionMatrix K eK a b =
      r.inclusionMatrix K eK a b := by
  have := congrFun₂ h.idem_mul_inclusion a b
  rwa [RawCertificate.idemLeftMatrix_eq, Matrix.diagonal_mul] at this

/-- The retraction absorbs the idempotents of the new block, by entries. -/
lemma Equations.retraction_mul_leftInterp_idem (h : r.Equations K eK) (b : K.complex.ι)
    (a : Fin r.block.cert.summands.length) :
    r.retractionMatrix K eK b a * r.block.cert.summands[a].idem.leftInterp θ P =
      r.retractionMatrix K eK b a := by
  have := congrFun₂ h.retraction_mul_idem b a
  rwa [RawCertificate.idemLeftMatrix_eq, Matrix.mul_diagonal] at this

/-- The inclusion is inverted by the retraction: the entries on the diagonal. -/
lemma Equations.sum_inclusion_mul_retraction (h : r.Equations K eK)
    (a : Fin r.block.cert.summands.length) :
    ∑ b, r.inclusionMatrix K eK a b * r.retractionMatrix K eK b a =
      r.block.cert.summands[a].idem.leftInterp θ P := by
  refine (congrFun₂ h.inclusion_mul_retraction a a).trans ?_
  rw [RawCertificate.idemLeftMatrix_eq, Matrix.diagonal_apply_eq]

/-- The inclusion is inverted by the retraction: the other entries. -/
lemma Equations.sum_inclusion_mul_retraction_of_ne (h : r.Equations K eK)
    (a c : Fin r.block.cert.summands.length) (hac : a ≠ c) :
    ∑ b, r.inclusionMatrix K eK a b * r.retractionMatrix K eK b c = 0 := by
  refine (congrFun₂ h.inclusion_mul_retraction a c).trans ?_
  rw [RawCertificate.idemLeftMatrix_eq, Matrix.diagonal_apply_ne _ hac]

include hs in
/-- The augmentation of the new block vanishes in positive degrees. -/
lemma augmentation_leftEntry_eq_zero {a : ℕ} {s : RawSummand S V n}
    (ha : r.block.cert.summands[a]? = some s) (hd : s.hdeg ≠ 0) :
    r.block.augmentation.leftEntry θ P a 0 = 0 :=
  RawMatrix.leftEntry_eq_zero_of_hdeg_ne (B := r.block.point 0)
    (RawBlock.checkShape_iff.1 (checkShape_iff.1 hs).2.1).2.1 ha rfl hd

/-- **The augmented block of the new raw data.** -/
noncomputable def augmentedBlock : AugmentedBlock θ P where
  complex := r.block.cert.toComplex (checkShape_iff.1 hs).1
    (RawBlock.checkShape_iff.1 (checkShape_iff.1 hs).2.1).1 h.isComplex
  state := K.state
  glued := G
  augmentation a := r.block.augmentation.leftEntry θ P (Fin.val a) 0
  lift a := r.block.lift.leftEntry θ P 0 (Fin.val a)
  augmentation_mul_idemMorph a := h.augmentation_mul_idemMorph a
  augmentation_eq_zero a ha := augmentation_leftEntry_eq_zero hs (List.getElem?_eq_getElem a.2) ha
  lift_mem := ⟨h.lift_mul_idem, fun a ha => RawMatrix.leftEntry_eq_zero_of_hdeg_ne (k := 0)
    (RawBlock.checkShape_iff.1 (checkShape_iff.1 hs).2.1).2.2 (s := ⟨r.block.state, [], 0, 0, 0⟩)
    rfl (List.getElem?_eq_getElem a.2) fun h => ha h.symm⟩

include hK in
/-- The new raw data describe the new augmented block. -/
lemma describes_augmentedBlock : r.block.Describes (augmentedBlock hs h G)
    (Fin.val (n := r.block.cert.summands.length)) where
  isGivenBy := RawCertificate.isGivenBy_toComplex (checkShape_iff.1 hs).1
    (RawBlock.checkShape_iff.1 (checkShape_iff.1 hs).2.1).1 h.isComplex
  toList_state := hK.toList_state.trans (checkShape_iff.1 hs).2.2.1.symm
  augmentation_eq _ := rfl
  lift_eq _ := rfl

/-- The inclusion is a chain map. -/
lemma isChainMap_inclusion : r.inclusion.IsChainMap (augmentedBlock hs h G).complex K.complex
    (Fin.val (n := r.block.cert.summands.length)) eK where
  idem_mul := h.leftInterp_idem_mul_inclusion
  mul_idem := h.inclusion_mul_idem
  sum_mul_d := congrFun₂ h.inclusion_mul_d

/-- The retraction is a chain map. -/
lemma isChainMap_retraction : r.retraction.IsChainMap K.complex (augmentedBlock hs h G).complex
    eK (Fin.val (n := r.block.cert.summands.length)) where
  idem_mul := h.idem_mul_retraction
  mul_idem := h.retraction_mul_leftInterp_idem
  sum_mul_d := congrFun₂ h.retraction_mul_d

include hK hs h in
/-- **The augmented block and the chain maps of a raw retract.** If the raw data have the right
shape and satisfy the equations, they describe an augmented block with the state of `K`, and this
block is a retract of `K`. The glued crossings can be chosen. -/
theorem exists_isRetract : ∃ (E : AugmentedBlock θ P) (e : E.complex.ι → ℕ)
    (f : ChainMap E.complex K.complex) (g : ChainMap K.complex E.complex)
    (t : K.complex.ι → KLRWAlg θ P), r.block.Describes E e ∧ E.state = K.state ∧ E.glued = G ∧
      E.IsRetract K f g t := by
  have hE := describes_augmentedBlock hK hs h G
  have hs' := checkShape_iff.1 hs
  refine ⟨augmentedBlock hs h G, Fin.val (n := r.block.cert.summands.length),
    r.inclusion.toChainMap hE.isGivenBy hK.isGivenBy hs'.2.2.2.1 (isChainMap_inclusion hs h G),
    r.retraction.toChainMap hK.isGivenBy hE.isGivenBy hs'.2.2.2.2.1
      (isChainMap_retraction hs h G), fun c => r.homotopy.leftEntry θ P 0 (eK c), hE, rfl, rfl,
    h.sum_inclusion_mul_retraction, h.sum_inclusion_mul_retraction_of_ne, h.augmentation_eq,
    h.homotopy_mul_idem, h.sum_lift_add⟩

end Exists

end RawRetract

end Certificate

end KLRW
