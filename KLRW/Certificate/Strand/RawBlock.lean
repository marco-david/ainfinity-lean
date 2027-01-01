/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.AugmentedBlockCone
public import KLRW.Placement.AugmentedBlock
public import KLRW.Certificate.Strand.GivenComplex

/-! # Raw data of augmented blocks

An augmented block (`KLRW.AugmentedBlock`) is a complex together with a state, an augmentation and a
lift of the generator. Here are its raw data, and the operations of
`KLRW/Certificate/Strand/GivenComplex.lean` for them: the placement in a window, the cone of a chain
map, and the product in two windows.

## Main definitions

* `RawBlock`: a raw certificate with a state and with raw matrices for the augmentation and the
  lift.
* `RawBlock.Describes`: the raw data describe an augmented block.
* `RawBlock.checkShape`: the test of the sources, the targets and the degrees.
* `RawBlock.single`, `RawBlock.place`, `RawBlock.cone`, `RawBlock.concat`: the operations.

## Main statements

* `RawBlock.describes_single`, `RawBlock.Describes.place`, `RawBlock.Describes.cone`,
  `RawBlock.Describes.concat`: the operations agree with those on augmented blocks.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening

variable {S V : Type*} {n n₁ n₂ n' : ℕ}

variable (S V n) in
/-- The raw data of an augmented block: the summands and the components of the complex, the strands
of the state, and the augmentation and the lift of the generator as matrices with one column and
with one row, whose index is `0`. -/
structure RawBlock where
  /-- The summands and the components of the complex. -/
  cert : RawCertificate S V n
  /-- The strands of the state of the module. -/
  state : List (StrandData V n)
  /-- The augmentation, a matrix from the summands to the single index `0`. -/
  augmentation : RawMatrix S V n
  /-- The lift of the generator, a matrix from the single index `0` to the summands. -/
  lift : RawMatrix S V n

namespace RawBlock

/-- The list with one summand for the state of the module, in degree `k`. -/
def point (B : RawBlock S V n) (k : ℕ) : List (RawSummand S V n) := [⟨B.state, [], k, 0, 0⟩]

/-- The test that all parts are morphisms between the states of their summands, and that the degrees
fit. Nothing is straightened. -/
def checkShape [DecidableEq V] (B : RawBlock S V n) : Bool :=
  B.cert.checkShape && B.augmentation.all (isMapEntry 0 B.cert.summands (B.point 0)) &&
    B.lift.all (isMapEntry 0 (B.point 0) B.cert.summands)

/-- The raw block with one summand for the state `st`. -/
def single [One S] (st : List (StrandData V n)) : RawBlock S V n where
  cert := ⟨[⟨st, [(1, ⟨st, []⟩)], 0, 0, 0⟩], []⟩
  state := st
  augmentation := [⟨0, 0, [(1, ⟨st, []⟩)]⟩]
  lift := [⟨0, 0, [(1, ⟨st, []⟩)]⟩]

/-- The raw block placed in a window. -/
def place (w : RawWindow V n n') (B : RawBlock S V n) : RawBlock S V n' :=
  ⟨B.cert.place w, w.state B.state, w.matrix B.augmentation, w.matrix B.lift⟩

/-- The cone of a chain map from `L` to `R`, with the augmentation and the lift of `R`. -/
def cone [CommRing S] (R L : RawBlock S V n) (φ : RawMatrix S V n) : RawBlock S V n :=
  ⟨R.cert.cone L.cert φ, R.state, R.augmentation, R.lift⟩

/-- The product in two adjacent windows. -/
def concat [CommRing S] (e₁ : Fin n₁ → Fin n') (e₂ : Fin n₂ → Fin n') (B₁ : RawBlock S V n₁)
    (B₂ : RawBlock S V n₂) : RawBlock S V n' where
  cert := B₁.cert.concat e₁ e₂ B₂.cert
  state := concatState e₁ e₂ B₁.state B₂.state
  augmentation := .concat e₁ e₂ B₂.cert.summands.length B₁.augmentation B₂.augmentation
  lift := .concat e₁ e₂ B₂.cert.summands.length B₁.lift B₂.lift

variable [DecidableEq V]

/-- The three tests of `checkShape`. -/
lemma checkShape_iff {B : RawBlock S V n} : B.checkShape = true ↔ B.cert.checkShape = true ∧
    (∀ u ∈ B.augmentation, isMapEntry 0 B.cert.summands (B.point 0) u = true) ∧
      ∀ u ∈ B.lift, isMapEntry 0 (B.point 0) B.cert.summands u = true := by
  simp only [checkShape, Bool.and_eq_true, List.all_eq_true, and_assoc]

variable [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ n} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'} [CommRing S] {θ : KLRWParams S Γ}

/-- The raw data `B` describe the augmented block `D`, with the numbering `e` of the summands. The
glued crossings are not part of the raw data. -/
structure Describes (B : RawBlock S V n) (D : AugmentedBlock θ P) (e : D.complex.ι → ℕ) : Prop where
  /-- The complex is given by the raw certificate. -/
  isGivenBy : IsGivenBy D.complex B.cert e
  /-- The strands of the state. -/
  toList_state : D.state.toList = B.state
  /-- The augmentation. -/
  augmentation_eq : ∀ a, D.augmentation a = B.augmentation.leftEntry θ P (e a) 0
  /-- The lift of the generator. -/
  lift_eq : ∀ a, D.lift a = B.lift.leftEntry θ P 0 (e a)

/-- **One summand.** -/
theorem describes_single (Y : KLRWObject P) :
    (single (S := S) Y.toList).Describes (.single θ Y) fun _ => 0 := by
  have h : RawElt.leftInterp θ P [(1, ⟨Y.toList, []⟩)] = idemMorph θ Y := by
    rw [RawElt.leftInterp, RawElt.interp_one_nil, KLRWAlg.flip_idemMorph, MulOpposite.unop_op]
  have h' : RawMatrix.leftEntry θ P [⟨0, 0, [(1, ⟨Y.toList, []⟩)]⟩] 0 0 = idemMorph θ Y := by
    rw [RawMatrix.leftEntry_cons, RawMatrix.leftEntry_nil, add_zero, ite_eq_left ⟨rfl, rfl⟩, h]
  refine ⟨⟨.unit, fun _ => ?_, fun _ _ => ?_⟩, rfl, fun _ => h'.symm, fun _ => h'.symm⟩
  · exact ⟨_, rfl, rfl, rfl, (leftIdem_eq_idemMorph rfl).trans h.symm⟩
  · refine Eq.trans ?_ (RawMatrix.leftEntry_nil θ 0 0).symm
    exact (congrArg MulOpposite.unop (map_zero _)).trans MulOpposite.unop_zero

namespace Describes

variable {B : RawBlock S V n} {D : AugmentedBlock θ P} {e : D.complex.ι → ℕ}

/-- The entries of the augmentation are placeable, and their numbers are in range. -/
lemma isPlaceable_augmentation (h : B.Describes D e) (hB : B.checkShape = true)
    {u : RawComponent S V n} (hu : u ∈ B.augmentation) :
    u.elt.IsPlaceable P ∧ u.src < B.cert.summands.length ∧ u.tgt = 0 := by
  have hu := (checkShape_iff.1 hB).2.1 u hu
  exact ⟨h.isGivenBy.isPlaceable hu, (src_lt_and_tgt_lt_of_isMapEntry hu).1,
    Nat.lt_one_iff.1 (src_lt_and_tgt_lt_of_isMapEntry hu).2⟩

/-- The entries of the lift are placeable, and their numbers are in range. -/
lemma isPlaceable_lift (h : B.Describes D e) (hB : B.checkShape = true)
    {u : RawComponent S V n} (hu : u ∈ B.lift) :
    u.elt.IsPlaceable P ∧ u.src = 0 ∧ u.tgt < B.cert.summands.length := by
  have hu := (checkShape_iff.1 hB).2.2 u hu
  have h0 := Nat.lt_one_iff.1 (src_lt_and_tgt_lt_of_isMapEntry hu).1
  refine ⟨?_, h0, (src_lt_and_tgt_lt_of_isMapEntry hu).2⟩
  obtain ⟨s, t, hs, -, -, hst⟩ := isMapEntry_spec hu
  rw [h0] at hs
  cases hs
  exact RawElt.isPlaceable_of_isFromTo hst h.toList_state

/-- **The placed block** is described by the placed raw data. -/
theorem place (h : B.Describes D e) (hB : B.checkShape = true) {w : RawWindow V n n'}
    {κ : Placement P P'} (hw : w.Describes κ) : (B.place w).Describes (D.place κ) e where
  isGivenBy := h.isGivenBy.place (checkShape_iff.1 hB).1 hw
  toList_state := (hw.toList_obj _).trans (congrArg w.state h.toList_state)
  augmentation_eq a := (congrArg _ (h.augmentation_eq a)).trans
    (RawWindow.leftEntry_matrix hw θ (fun _ hu => (h.isPlaceable_augmentation hB hu).1) _ _).symm
  lift_eq a := (congrArg _ (h.lift_eq a)).trans
    (RawWindow.leftEntry_matrix hw θ (fun _ hu => (h.isPlaceable_lift hB hu).1) _ _).symm

/-- **The cone** is described by the cone of the raw data. -/
theorem cone {L R : AugmentedBlock θ P} {BL BR : RawBlock S V n} {eL : L.complex.ι → ℕ}
    {eR : R.complex.ι → ℕ} (hL : BL.Describes L eL) (hR : BR.Describes R eR)
    (hBR : BR.checkShape = true) {φ : IdempotentSumComplex.ChainMap L.complex R.complex}
    {x : RawMatrix S V n} (hx : ∀ u ∈ x, isMapEntry 0 BL.cert.summands BR.cert.summands u = true)
    (hφ : ∀ c b, leftApp φ c b = x.leftEntry θ P (eL c) (eR b))
    (G : Finset (Fin (P.numStrands - 1))) : (BR.cone BL x).Describes (.cone φ G)
      (Sum.elim eR fun c => BR.cert.summands.length + eL c) where
  isGivenBy := hL.isGivenBy.cone hR.isGivenBy (checkShape_iff.1 hBR).1 hx hφ
  toList_state := hR.toList_state
  augmentation_eq
    | .inl b => hR.augmentation_eq b
    | .inr _ => (RawMatrix.leftEntry_eq_zero θ fun _ hu hs => absurd
        (hR.isPlaceable_augmentation hBR hu).2.1 (hs ▸ (Nat.le_add_right _ _).not_gt)).symm
  lift_eq
    | .inl b => hR.lift_eq b
    | .inr _ => (RawMatrix.leftEntry_eq_zero θ fun _ hu _ ht => absurd
        (hR.isPlaceable_lift hBR hu).2.2 (ht ▸ (Nat.le_add_right _ _).not_gt)).symm

/-- **The product in two adjacent windows** is described by the product of the raw data. -/
theorem concat {D₁ : AugmentedBlock θ P₁} {D₂ : AugmentedBlock θ P₂} {B₁ : RawBlock S V n₁}
    {B₂ : RawBlock S V n₂} {t₁ : D₁.complex.ι → ℕ} {t₂ : D₂.complex.ι → ℕ}
    (h₁ : B₁.Describes D₁ t₁) (h₂ : B₂.Describes D₂ t₂) (hB₁ : B₁.checkShape = true)
    (hB₂ : B₂.checkShape = true) {e₁ : Fin n₁ → Fin n'} {e₂ : Fin n₂ → Fin n'}
    {β : BiPlacement P₁ P₂ P'} (hβ : IsConcat e₁ e₂ β) :
    (B₁.concat e₁ e₂ B₂).Describes (D₁.prod D₂ β)
      fun a => t₁ a.1 * B₂.cert.summands.length + t₂ a.2 where
  isGivenBy := h₁.isGivenBy.concat h₂.isGivenBy (checkShape_iff.1 hB₁).1 (checkShape_iff.1 hB₂).1 hβ
  toList_state := (hβ.toList_obj _ _).trans (congrArg₂ _ h₁.toList_state h₂.toList_state)
  augmentation_eq a := by
    have hm := h₂.isGivenBy.numbering.lt a.2
    have := RawMatrix.leftEntry_concat hβ θ (a := t₁ a.1) (b := 0)
      (fun u hu => (h₁.isPlaceable_augmentation hB₁ hu).1) (fun u hu =>
        have h := h₂.isPlaceable_augmentation hB₂ hu
        ⟨h.1, h.2.1, h.2.2 ▸ Nat.zero_lt_of_lt hm⟩) hm (Nat.zero_lt_of_lt hm)
    rw [zero_mul, add_zero] at this
    exact (congrArg₂ (fun x y => β.tmul θ x y) (h₁.augmentation_eq _)
      (h₂.augmentation_eq _)).trans this.symm
  lift_eq a := by
    have hm := h₂.isGivenBy.numbering.lt a.2
    have := RawMatrix.leftEntry_concat hβ θ (a := 0) (b := t₁ a.1)
      (fun u hu => (h₁.isPlaceable_lift hB₁ hu).1) (fun u hu =>
        have h := h₂.isPlaceable_lift hB₂ hu
        ⟨h.1, h.2.1 ▸ Nat.zero_lt_of_lt hm, h.2.2⟩) (Nat.zero_lt_of_lt hm) hm
    rw [zero_mul, add_zero] at this
    exact (congrArg₂ (fun x y => β.tmul θ x y) (h₁.lift_eq _) (h₂.lift_eq _)).trans this.symm

end Describes

end RawBlock

end KLRW.Certificate
