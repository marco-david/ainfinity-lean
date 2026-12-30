/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.BlockCone
public import KLRW.FreeStrand.RetractCone

/-! # A cone over retracts of standard resolutions is a cone over augmented blocks

There are two ways to state that the diagonal blocks of a complex `T` resolve standard modules. In
`KLRW/FreeStrand/RetractCone.lean` the block of `k` is a retract, by matrices `f k` and `g k`, of a
given resolution `C k` that starts with the summand `A e_{Y k}` at the index `v k`. In
`KLRW/FreeStrand/BlockCone.lean` it is an arbitrary augmented block that is a resolution. This file
shows that the first is a special case of the second. The augmented block of `k` is the block of `T`
as a complex of its own, its augmentation is the column of `f k` at `v k`, and its lift is the row
of `g k` at `v k`.

The leading components of the two kinds of cones are tested by different equations: a column over
the summands of the block of `k` for `KLRW.IsRetractCone`, a row over those of the block of `l` for
`KLRW.IsBlockCone`. The witness of the second equation is not computed from that of the first one;
it exists because the blocks are resolutions (`KLRW.AugmentedBlock.IsResolution.exists_row_eq_iff`).

## Main definitions

* `KLRW.IsStandardResolution.augmentedBlock`: a resolution that starts with `A e_Y`, as an augmented
  block.
* `KLRW.IsRetractCone.augmentedBlock`: the blocks of a cone over retracts.

## Main statements

* `KLRW.IsStandardResolution.isResolution_augmentedBlock`,
  `KLRW.IsRetractCone.isResolution_augmentedBlock`: these augmented blocks are resolutions.
* `KLRW.IsRetractCone.isBlockCone`: **a cone over retracts is a cone over augmented blocks**.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Resolutions that start with one summand -/

namespace IsStandardResolution

variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {C : IdempotentSumComplex (KLRWCat θ P)}
variable {Y : KLRWObject P} {v : C.ι} (hC : IsStandardResolution C Y v)

open Classical in
/-- A resolution of the standard module of `Y` that starts with the summand `A e_Y` at `v`, as an
augmented block: the augmentation and the lift have the single entry `e_Y` at `v`. -/
@[reducible, simps]
noncomputable def augmentedBlock : AugmentedBlock θ P where
  complex := C
  state := Y
  glued := Y.blackCrossings
  augmentation := Pi.single v (idemMorph θ Y)
  lift := Pi.single v (idemMorph θ Y)
  augmentation_mul_idemMorph a := by
    by_cases ha : a = v
    · rw [ha, Pi.single_eq_same, (isIdempotentElem_idemMorph Y).eq]
    · rw [Pi.single_eq_of_ne ha, zero_mul]
  augmentation_eq_zero a ha := Pi.single_eq_of_ne (fun h => ha (by rw [h, hC.deg_eq])) _
  lift_mem := by
    rw [← hC.leftIdem_eq, ← hC.deg_eq]
    exact single_leftIdem_mem_leftModule v

/-- The augmentation of a tuple is its component at `v`, times `e_Y`. -/
lemma sum_mul_augmentation (x : C.ι → KLRWAlg θ P) :
    ∑ a, x a * hC.augmentedBlock.augmentation a = x v * idemMorph θ Y := by
  classical
  simp [Pi.single_apply]

/-- The augmented block of a resolution of the standard module that starts with `A e_Y` is a
resolution. -/
theorem isResolution_augmentedBlock [DecidableRel Γ.Adj] (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hY : Y.IsBlockMinuscule) :
    hC.augmentedBlock.IsResolution := by
  obtain ⟨rankC, hiC, hall, h⟩ := hC.exists_isResolutionOn
  have hI := AugmentedBlock.ideal_eq_standardIdeal (D := hC.augmentedBlock) hr ht hu hY rfl
  refine AugmentedBlock.isResolution_of_isResolutionOn hall (h.congr fun x hx => ?_) ?_
  · rw [Submodule.mem_comap, Submodule.mem_comap, hI, Fintype.linearCombination_apply]
    refine iff_of_eq (congrArg (· ∈ standardIdeal θ Y) ?_)
    exact ((hC.sum_mul_augmentation x).trans (hC.leftIdem_eq ▸ hx.1.1 v)).symm
  · rw [hC.sum_mul_augmentation, hI]
    simp [(isIdempotentElem_idemMorph Y).eq]

end IsStandardResolution

/-! ## Cones over retracts -/

namespace IsRetractCone

variable [LinearOrder V] {P : KLRWStructure Γ 2} {κ : Type*}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {Y : κ → KLRWObject P} {lo hi : κ → ℕ}
variable {C : κ → IdempotentSumComplex (KLRWCat θ P)} {v : ∀ k, (C k).ι}
variable {f : ∀ k, T.ι → (C k).ι → KLRWAlg θ P} {g : ∀ k, (C k).ι → T.ι → KLRWAlg θ P}
variable {h₀ : ∀ k, (C k).ι → KLRWAlg θ P} {h₁ : ∀ k, T.ι → (C k).ι → KLRWAlg θ P}
variable (hT : IsRetractCone T rank Y lo hi C v f g h₀ h₁)
variable (hC : ∀ k, IsStandardResolution (C k) (Y k) (v k))

/-- The block of `k` of a cone over retracts, as an augmented block: the augmentation is the column
of the inclusion at the first summand of `C k`, and the lift is the row of the retraction there. -/
@[reducible, simps]
noncomputable def augmentedBlock (k : κ) : AugmentedBlock θ P where
  complex := T.subquotient (fun a => lo k ≤ rank a ∧ rank a < hi k) (Y k).lastBlockLength
    (fun a ha => (hT.isBlockRetract k).le_deg a ha.1 ha.2) hT.isTriangular.d_comp_d_eq_zero
  state := Y k
  glued := (Y k).blackCrossings
  augmentation a := f k a.1 (v k)
  lift a := g k (v k) a.1
  augmentation_mul_idemMorph a :=
    (hC k).leftIdem_eq ▸ (hT.isBlockRetract k).inclusion_mul_leftIdem a.1 (v k)
  augmentation_eq_zero a ha := (hT.isBlockRetract k).inclusion_eq_zero a.1 (v k) fun h =>
    ha (by simp [h.2, (hC k).deg_eq])
  lift_mem := ⟨fun a => (hT.isBlockRetract k).retraction_mul_leftIdem (v k) a.1,
    fun a ha => (hT.isBlockRetract k).retraction_eq_zero (v k) a.1 fun h =>
      ha (by simp [h.2, (hC k).deg_eq])⟩

include hT in
/-- A summand lies in one block only. -/
lemma eq_of_mem {k l : κ} {a : T.ι} (ha : lo k ≤ rank a ∧ rank a < hi k)
    (hb : lo l ≤ rank a ∧ rank a < hi l) : k = l := by
  by_contra hkl
  have := hT.disjoint k l hkl
  omega

include hT in
/-- A sum over the block of `k` of products with the column of the inclusion at the first summand of
`C k` is the sum over all summands. -/
lemma sum_subtype_mul_inclusion (k : κ) (x : T.ι → KLRWAlg θ P) :
    ∑ a : {a // lo k ≤ rank a ∧ rank a < hi k}, x a.1 * f k a.1 (v k) =
      ∑ a, x a * f k a (v k) :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun a ha => by
    rw [(hT.isBlockRetract k).inclusion_eq_zero a (v k) fun h => ha ⟨⟨a, h.1⟩, rfl⟩, mul_zero])
      fun _ => rfl

variable [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable (hY : ∀ k, (Y k).IsBlockMinuscule)
include hr ht hu hY

/-- The blocks of a cone over retracts of resolutions of standard modules are resolutions. -/
theorem isResolution_augmentedBlock (k : κ) : (hT.augmentedBlock hC k).IsResolution := by
  refine .of_isBlockRetract ((hC k).isResolution_augmentedBlock hr ht hu (hY k)) rfl rfl
    (fun _ => one_pos) ((hT.isBlockRetract k).subquotient hT.isTriangular.d_comp_d_eq_zero)
      (fun a => ?_) ?_
  · rw [(hC k).sum_mul_augmentation, ← (hC k).leftIdem_eq,
      (hT.isBlockRetract k).inclusion_mul_leftIdem]
  · rw [AugmentedBlock.ideal_eq_standardIdeal hr ht hu (hY k) rfl]
    refine (congrArg (· - idemMorph θ (Y k) ∈ standardIdeal θ (Y k))
      (hT.sum_subtype_mul_inclusion k _)).mpr ?_
    rw [← hT.sum_retraction_mul_inclusion k, sub_add_cancel_left]
    exact neg_mem (sum_mem fun c _ => Ideal.mul_mem_left _ _ (leftComponent_mem hC k c))

/-- The leading components of a cone over retracts satisfy the equation of rows of a cone over
augmented blocks. -/
lemma exists_leftComponent_eq {k l : κ} (hkl : (Y k).lastBlockLength = (Y l).lastBlockLength + 1)
    {a : T.ι} (ha : lo k ≤ rank a) (ha' : rank a < hi k) (hd : T.deg a = (Y k).lastBlockLength) :
    ∃ w : (hT.augmentedBlock hC l).complex.ι → KLRWAlg θ P,
      ∀ j, (hT.augmentedBlock hC l).complex.deg j = 0 → leftComponent T a j.1 =
        f k a (v k) * moveElt θ (Y k) (Y l) * g l (v l) j.1 +
          ∑ j', w j' * leftComponent (hT.augmentedBlock hC l).complex j' j := by
  refine ((hT.isResolution_augmentedBlock hC hr ht hu hY l).exists_row_eq_iff
    ⟨fun j => leftComponent_mul_leftIdem T a j.1,
      fun j hj => _root_.KLRW.leftComponent_eq_zero T ?_⟩ ?_).2 ?_
  · dsimp only at hj
    omega
  · rw [mul_assoc, mul_idemMorph_of_mem _ (moveElt_mem_klrwHom θ _ _)]
  · rw [AugmentedBlock.ideal_eq_standardIdeal hr ht hu (hY l) rfl]
    refine (congrArg (· - _ ∈ standardIdeal θ (Y l)) (hT.sum_subtype_mul_inclusion l _)).mpr ?_
    rw [hT.sum_leftComponent_mul_inclusion k l hkl a ha ha' hd, add_sub_cancel_left]
    exact sum_mem fun c _ => Ideal.mul_mem_left _ _ (leftComponent_mem hC l c)

/-- **A cone over retracts is a cone over augmented blocks.** Let `T` be a cone over retracts of
resolutions of the standard modules of states whose blocks are minuscule words, and let the
parameters be units. Then `T` is a cone over its own diagonal blocks. -/
theorem isBlockCone : IsBlockCone T (hT.augmentedBlock hC) fun _ a => a.1 where
  bijective := by
    refine ⟨?_, fun a => ?_⟩
    · rintro ⟨k, a, ha⟩ ⟨l, b, hb⟩ h
      obtain rfl : a = b := h
      obtain rfl := hT.eq_of_mem ha hb
      rfl
    · obtain ⟨k, hk⟩ := hT.exists_mem a
      exact ⟨⟨k, a, hk⟩, rfl⟩
  deg_emb k a := (Nat.add_sub_cancel' ((hT.isBlockRetract k).le_deg a.1 a.2.1 a.2.2)).symm
  leftIdem_emb _ _ := rfl
  leftComponent_emb _ _ _ := rfl
  leftComponent_emb_eq_zero k l hkl h a b := by
    obtain h | h := h.lt_or_eq
    · exact hT.isTriangular a.1 b.1 (a.2.2.le.trans ((hT.hi_le_lo k l h).trans b.2.1))
    · exact hT.leftComponent_eq_zero k l hkl h a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2
  exists_leftComponent_emb_eq k l hkl a hd := hT.exists_leftComponent_eq hC hr ht hu hY hkl
    a.2.1 a.2.2 (le_antisymm (Nat.sub_eq_zero_iff_le.1 hd)
      ((hT.isBlockRetract k).le_deg a.1 a.2.1 a.2.2))

end IsRetractCone

end KLRW
