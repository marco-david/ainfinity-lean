/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Placement.ProductAugmented

/-! # Blocks built one strand at a time

This file proves Theorem 1 of `docs/strand-variant.md`: an augmented block that is built one strand
at a time is a resolution of its module, also next to other strands and next to other such blocks.
The hypotheses on each step are identities between entries of matrices over the KLRW algebra of the
strands of the block, and exactness is not among them.

*One step* (`KLRW.AugmentedBlock.StrandStep`). Let `D` be an augmented block over `P`. Let `E` be an
augmented block over `Q`, which has one more strand. Let `D_r` and `D_l` be `D` in the window of `Q`
with the new strand to the right, and to the left. The step consists of a chain map from `D_l` to
`D_r` that is the diagram of the moving strand in degree zero, and of chain maps that make the
complex of `E` a retract of the cone. So `E` can be smaller than the cone.

*The proof.* The induction keeps a second block `D₁` to the left of the window: if the products of
`D₁` with `D` are resolutions, so are those with `E`. This uses the hypothesis twice, for the
windows `D_r` and `D_l`, where the new strand is one of the fixed strands. The cone is a resolution
by the exact sequence of the moving strand
(`KLRW.AugmentedBlock.IsResolution.cone_of_isGluedMinuscule`), and so is its retract.

The differential of the cone is `d ± φ` on the summands of the source of `φ`, where the note has
`-d + φ`. The two complexes are isomorphic by signs on the summands.

## Main definitions

* `KLRW.AugmentedBlock.StrandStep`: one step of the construction.
* `KLRW.AugmentedBlock.IsStrandTower`: an augmented block that is built one strand at a time.
* `KLRW.AugmentedBlock.IsMinusculeResolution`: a resolution next to all fixed strands, for blocks
  that are minuscule words. This is what the induction needs of the block `D₁`.

## Main statements

* `KLRW.AugmentedBlock.ResolvesBeside.of_strandStep`: the step of the induction.
* `KLRW.AugmentedBlock.IsStrandTower.isMinusculeResolution`: a tower is a resolution.
* `KLRW.AugmentedBlock.IsMinusculeResolution.prod`: the product of a resolution `D₁` with a tower is
  a resolution. It has the property of `D₁` again, so it can be multiplied with the next tower.
-/

@[expose] public section

namespace KLRW

open CategoryTheory IdempotentSumComplex BiPlacement

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {n n₁ n₂ n' : ℕ} {P : KLRWStructure Γ n} {Q : KLRWStructure Γ n₂}
variable {P₁ : KLRWStructure Γ n₁} {P' : KLRWStructure Γ n'}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

namespace AugmentedBlock

/-- The diagram in which the last strand of the last block moves to the left end of the block. -/
noncomputable abbrev lastStrandMorph (E : AugmentedBlock θ Q) (hE : E.glued.Nonempty) :
    KLRWAlg θ Q :=
  pullLeftMorph θ E.state (adjLeft (lastBlockFirst E.glued hE)) (adjRight (E.glued.max' hE))

/-- **One step of the construction of a block.** The augmented block `E` has one strand more than
`D`, and its complex is a retract of a cone over two copies of `D`. All conditions are identities in
the KLRW algebra of `E`. -/
structure StrandStep (D : AugmentedBlock θ P) (E : AugmentedBlock θ Q) where
  /-- The window of the smaller block, with the new strand to its right. -/
  right : Placement P Q
  /-- The window of the smaller block, with the new strand to its left. -/
  left : Placement P Q
  /-- The chain map of which the cone is formed. -/
  map : ChainMap (D.place left).complex (D.place right).complex
  /-- The chain map from the new complex to the cone. -/
  inclusion : ChainMap E.complex map.cone
  /-- The chain map from the cone to the new complex. -/
  retraction : ChainMap map.cone E.complex
  /-- The row by whose boundary the two lifts differ. -/
  homotopy : map.cone.ι → KLRWAlg θ Q
  /-- The blocks of `E` are minuscule words. -/
  isGluedMinuscule : E.state.IsGluedMinuscule E.glued
  /-- At least the new strand is bound. -/
  glued_nonempty : E.glued.Nonempty
  /-- With the new strand to the right, the state of `D` becomes the state of `E`. -/
  right_obj : right.obj D.state = E.state
  /-- With the new strand to the left, it becomes the state of `E` after the move of the last strand
  to the left end of its block. -/
  left_obj : left.obj D.state = E.state.pullLeft (adjLeft (lastBlockFirst E.glued glued_nonempty))
    (adjRight (E.glued.max' glued_nonempty))
  /-- With the new strand to the right, all glued crossings of `E` but the last one are glued. -/
  image_right_crossing : D.glued.image right.crossing = E.glued.erase (E.glued.max' glued_nonempty)
  /-- With the new strand to the left, all but the first one of the last block are glued. -/
  image_left_crossing : D.glued.image left.crossing =
    E.glued.erase (lastBlockFirst E.glued glued_nonempty)
  /-- In degree zero the chain map is the diagram of the moving strand, between the augmentation
  and the lift of the smaller block. -/
  leftApp_map : ∀ c b, D.complex.deg c = 0 → D.complex.deg b = 0 →
    leftApp map c b =
      left.hom θ (D.augmentation c) * E.lastStrandMorph glued_nonempty * right.hom θ (D.lift b)
  /-- The inclusion followed by the retraction is the identity: the entries on the diagonal. -/
  sum_inclusion_mul_retraction : ∀ a,
    ∑ b, leftApp inclusion a b * leftApp retraction b a = leftIdem E.complex a
  /-- The inclusion followed by the retraction is the identity: the other entries. -/
  sum_inclusion_mul_retraction_of_ne : ∀ a c, a ≠ c →
    ∑ b, leftApp inclusion a b * leftApp retraction b c = 0
  /-- The augmentation of `E` is that of the cone after the inclusion. -/
  augmentation_eq : ∀ a, E.augmentation a =
    ∑ b, leftApp inclusion a b * (AugmentedBlock.cone map E.glued).augmentation b
  /-- The row absorbs the idempotents of the cone. -/
  homotopy_mul_leftIdem : ∀ a, homotopy a * leftIdem map.cone a = homotopy a
  /-- The inclusion maps the lift of `E` to that of the cone, up to the boundary of the row. -/
  sum_lift_add : ∀ b, map.cone.deg b = 0 →
    ∑ a, E.lift a * leftApp inclusion a b + ∑ c, homotopy c * leftComponent map.cone c b =
      (AugmentedBlock.cone map E.glued).lift b

/-- A resolution of the module of a state whose blocks are minuscule words, next to all fixed
strands. The augmentation has to absorb the idempotents of the summands on the left. -/
structure IsMinusculeResolution (D : AugmentedBlock θ P) : Prop where
  /-- The blocks are minuscule words. -/
  isGluedMinuscule : D.state.IsGluedMinuscule D.glued
  /-- The augmentation absorbs the idempotents of the summands on the left. -/
  leftIdem_mul_augmentation : ∀ a, leftIdem D.complex a * D.augmentation a = D.augmentation a
  /-- It is a resolution next to all fixed strands. -/
  isUniversalResolution : D.IsUniversalResolution

/-- The augmented block with one summand is a resolution of its module. -/
lemma isMinusculeResolution_single (Y : KLRWObject P) : (single θ Y).IsMinusculeResolution where
  isGluedMinuscule := ⟨by simp, by simp⟩
  leftIdem_mul_augmentation a := by
    rw [leftIdem_single]
    exact isIdempotentElem_idemMorph Y
  isUniversalResolution := isUniversalResolution_single Y

/-! ## The step of the induction -/

namespace StrandStep

variable {D₁ : AugmentedBlock θ P₁} {D : AugmentedBlock θ P} {E : AugmentedBlock θ Q}
variable (s : StrandStep D E) (β : BiPlacement P₁ Q P')

/-- The chain map induces the diagram of the moving strand on the augmentations, up to the
augmentation of the lift. -/
lemma sum_leftApp_map_mul_augmentation {c : D.complex.ι} (hc : D.complex.deg c = 0) :
    ∑ b, leftApp s.map c b * (D.place s.right).augmentation b =
      s.left.hom θ (D.augmentation c) * E.lastStrandMorph s.glued_nonempty *
        ∑ b, (D.place s.right).lift b * (D.place s.right).augmentation b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : D.complex.deg b = 0
  · rw [s.leftApp_map c b hc hb, mul_assoc]
  · rw [(D.place s.right).augmentation_eq_zero b hb, mul_zero, mul_zero, mul_zero]

/-- The chain map of the product induces the diagram of the moving strand on the augmentations. -/
lemma sum_leftApp_mul_augmentation_sub_mem
    (hD₁ : D₁.IsMinusculeResolution) (hD : D₁.ResolvesBeside D)
    (c : D₁.complex.ι × D.complex.ι) (hc : D.complex.deg c.2 = 0) :
    ∑ b, leftApp (β.prodMap D₁.complex s.map) c b * (D₁.prod (D.place s.right) β).augmentation b -
      (D₁.prod (D.place s.left) β).augmentation c *
        β.tmul θ (idemMorph θ D₁.state) (E.lastStrandMorph s.glued_nonempty) ∈
      (D₁.prod (D.place s.right) β).ideal := by
  have hR : (D₁.prod (D.place s.right) β).IsResolution := by
    rw [prod_place_right]
    exact hD _
  have hS := hR.tmul_sum_sub_mem (hD₁.isUniversalResolution _)
  refine (congrArg (· ∈ _) (congrArg₂ (· - ·) (β.sum_leftApp_prodMap_mul_tmul
    hD₁.leftIdem_mul_augmentation _ s.map c)
    (β.tmul_mul_tmul θ _ _ _ _))).mpr ?_
  rw [D₁.augmentation_mul_idemMorph, ← map_sub, s.sum_leftApp_map_mul_augmentation hc]
  have h := (D₁.prod (D.place s.right) β).ideal.mul_mem_left (β.tmul θ (D₁.augmentation c.1)
    (s.left.hom θ (D.augmentation c.2) * E.lastStrandMorph s.glued_nonempty)) hS
  rwa [tmul_mul_tmul, D₁.augmentation_mul_idemMorph, mul_sub, mul_assoc _ _ (idemMorph θ _),
    place_state, s.right_obj, mul_idemMorph_of_mem _ (pullLeftMorph_mem_klrwHom θ _ _ _)] at h

/-- **The product with the cone of a step is a resolution**, if the products with the smaller block
are. -/
theorem isResolution_prod_cone (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (hD₁ : D₁.IsMinusculeResolution) (hD : D₁.ResolvesBeside D) :
    (D₁.prod (AugmentedBlock.cone s.map E.glued) β).IsResolution := by
  have hA := β.val_add_one_lt_of_mem_image_crossing (B₁ := D₁.glued) D₁.state (s.right.obj D.state)
  have hB : (D₁.glued.image (β.fst (s.right.obj D.state)).crossing ∪
      E.glued.image (β.snd D₁.state).crossing).Nonempty :=
    (s.glued_nonempty.image _).mono Finset.subset_union_right
  have hY := s.isGluedMinuscule
  have hlast := Placement.max'_union_image_crossing hA s.glued_nonempty hB
  have hfirst := Placement.lastBlockFirst_union_image_crossing hA s.glued_nonempty hB
  refine IsResolution.prod_cone (IsResolution.cone_of_isGluedMinuscule hr ht hu ?_ ?_ _ ?_ hB
    ?_ ?_ ?_ fun c hc => ?_)
  · rw [prod_place_right]
    exact hD _
  · rw [prod_place_right]
    exact hD _
  · rw [← s.right_obj] at hY
    exact β.isGluedMinuscule_obj hD₁.isGluedMinuscule hY
  · rw [hlast, Placement.erase_union_image_crossing hA, ← s.image_right_crossing]
  · rw [hfirst, Placement.erase_union_image_crossing hA, ← s.image_left_crossing]
    rfl
  · rw [hlast, hfirst]
    change (β.snd D₁.state).obj (s.left.obj D.state) =
      ((β.snd D₁.state).obj (s.right.obj D.state)).pullLeft _ _
    rw [s.left_obj, Placement.obj_pullLeft _ _ _ (Fin.isLt _), s.right_obj]
    rfl
  · have h := s.sum_leftApp_mul_augmentation_sub_mem β hD₁ hD c (Nat.add_eq_zero_iff.1 hc).2
    rw [tmul_idemMorph_left, Placement.hom_pullLeftMorph _ _ _ _ (Fin.isLt _), ← s.right_obj] at h
    rw [hlast, hfirst]
    exact h

end StrandStep

open Classical in
/-- **The cone is a step.** The chain maps of the retract are identities here. So the retracts make
the complex smaller, but they are not needed. -/
noncomputable def StrandStep.ofCone {D : AugmentedBlock θ P}
    (hu : ∀ a, leftIdem D.complex a * D.augmentation a = D.augmentation a)
    (right left : Placement P Q)
    (map : ChainMap (D.place left).complex (D.place right).complex)
    {B : Finset (Fin (Q.numStrands - 1))} (hY : (right.obj D.state).IsGluedMinuscule B)
    (hB : B.Nonempty) (hleft : left.obj D.state = (right.obj D.state).pullLeft
      (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
    (hr : D.glued.image right.crossing = B.erase (B.max' hB))
    (hl : D.glued.image left.crossing = B.erase (lastBlockFirst B hB))
    (hmap : ∀ c b, D.complex.deg c = 0 → D.complex.deg b = 0 → leftApp map c b =
      left.hom θ (D.augmentation c) * (AugmentedBlock.cone map B).lastStrandMorph hB *
        right.hom θ (D.lift b)) :
    StrandStep D (AugmentedBlock.cone map B) where
  right := right
  left := left
  map := map
  inclusion := ChainMap.id
  retraction := ChainMap.id
  homotopy := 0
  isGluedMinuscule := hY
  glued_nonempty := hB
  right_obj := rfl
  left_obj := hleft
  image_right_crossing := hr
  image_left_crossing := hl
  leftApp_map := hmap
  sum_inclusion_mul_retraction a := by simp [leftIdem_mul_leftIdem]
  sum_inclusion_mul_retraction_of_ne a c h := by simp [h]
  augmentation_eq a := by
    simp only [leftApp_id, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rcases a with b | c
    · refine Eq.symm ((congrArg (· * _) (right.leftIdem_map_functor _ b)).trans ?_)
      exact (map_mul _ _ _).symm.trans (congrArg _ (hu b))
    · exact (mul_zero _).symm
  homotopy_mul_leftIdem a := by simp
  sum_lift_add b _ := by
    simpa using (AugmentedBlock.cone map B).lift_mem.1 b

/-- **The step of the induction.** If the products of `D₁` with `D` are resolutions, then so are
those with a block `E` that is built from `D` by adding one strand. -/
theorem ResolvesBeside.of_strandStep (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) {D₁ : AugmentedBlock θ P₁} {D : AugmentedBlock θ P}
    {E : AugmentedBlock θ Q} (hD₁ : D₁.IsMinusculeResolution) (hD : D₁.ResolvesBeside D)
    (s : StrandStep D E) : D₁.ResolvesBeside E := fun _ _ β =>
  (s.isResolution_prod_cone β hr ht hu hD₁ hD).prod_of_retract hD₁.leftIdem_mul_augmentation
    s.right_obj.symm rfl s.sum_inclusion_mul_retraction s.sum_inclusion_mul_retraction_of_ne
    s.augmentation_eq s.homotopy_mul_leftIdem s.sum_lift_add

/-! ## Towers -/

/-- **A block built one strand at a time.** It starts with one summand for a state without glued
crossings, for example a state of one red strand, and each step adds a strand. -/
inductive IsStrandTower : ∀ {n : ℕ} {P : KLRWStructure Γ n}, AugmentedBlock θ P → Prop
  | single {n : ℕ} {P : KLRWStructure Γ n} (Y : KLRWObject P) : IsStrandTower (single θ Y)
  | step {n n' : ℕ} {P : KLRWStructure Γ n} {P' : KLRWStructure Γ n'} {D : AugmentedBlock θ P}
      {E : AugmentedBlock θ P'} (hD : IsStrandTower D) (s : StrandStep D E) : IsStrandTower E

/-- **The product with a tower is a resolution**, for all fixed strands and all pairs of
windows. -/
theorem IsMinusculeResolution.resolvesBeside (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) {D₁ : AugmentedBlock θ P₁} (hD₁ : D₁.IsMinusculeResolution)
    {D : AugmentedBlock θ P} (hD : D.IsStrandTower) : D₁.ResolvesBeside D := by
  induction hD with
  | single Y => exact hD₁.isUniversalResolution.resolvesBeside_single Y
  | step _ s ih => exact ih.of_strandStep hr ht hu hD₁ s

/-- **A tower is a resolution of its module**, next to all fixed strands. -/
theorem IsStrandTower.isMinusculeResolution (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) {D : AugmentedBlock θ P} (hD : D.IsStrandTower) :
    D.IsMinusculeResolution where
  isGluedMinuscule := by
    cases hD with
    | single Y => exact (isMinusculeResolution_single Y).isGluedMinuscule
    | step _ s => exact s.isGluedMinuscule
  leftIdem_mul_augmentation := by
    cases hD with
    | single Y => exact (isMinusculeResolution_single Y).leftIdem_mul_augmentation
    | step _ s =>
      simp only [s.augmentation_eq, Finset.mul_sum, ← mul_assoc, leftIdem_mul_leftApp, implies_true]
  isUniversalResolution := by
    let P₀ : KLRWStructure Γ 0 := ⟨0, Fin.elim0⟩
    have h₀ : P₀.numStrands = 0 := by simp [P₀, KLRWStructure.numStrands]
    have : IsEmpty (Fin P₀.numStrands) := by rw [h₀]; exact Fin.isEmpty
    let Y₀ : KLRWObject P₀ := ⟨isEmptyElim, Finset.sum_of_isEmpty _, isEmptyElim⟩
    exact ((isMinusculeResolution_single Y₀).resolvesBeside hr ht hu hD).isUniversalResolution h₀

/-- **The product of a resolution with a tower** is a resolution of the module of the state with all
blocks. The statement can be used again with the product in place of `D₁`. -/
theorem IsMinusculeResolution.prod (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) {D₁ : AugmentedBlock θ P₁} (hD₁ : D₁.IsMinusculeResolution)
    {D : AugmentedBlock θ P} (hD : D.IsStrandTower) (β : BiPlacement P₁ P P') :
    (D₁.prod D β).IsMinusculeResolution where
  isGluedMinuscule := β.isGluedMinuscule_obj hD₁.isGluedMinuscule
    (hD.isMinusculeResolution hr ht hu).isGluedMinuscule
  leftIdem_mul_augmentation a := by
    rw [β.leftIdem_prod, prod_augmentation, tmul_mul_tmul, hD₁.leftIdem_mul_augmentation,
      (hD.isMinusculeResolution hr ht hu).leftIdem_mul_augmentation]
  isUniversalResolution := (hD₁.resolvesBeside hr ht hu hD).isUniversalResolution_prod β

end AugmentedBlock

end KLRW
