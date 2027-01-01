/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftMappingCone
public import KLRW.FreeStrand.AugmentedBlock

/-! # The cone of a chain map between two augmented blocks

Let `R` and `L` be augmented blocks that resolve the modules `A e_Y / I` and `A e_{Y'} / I'`, and
let the right multiplication by an element `m` be an injective map from the second module to the
first. A chain map `φ` from the complex of `L` to that of `R` *lifts* this map if the components in
degree zero induce it on the augmentations. Then the cone of `φ` resolves the cokernel
`A e_Y / (I + A m)`.

The case that is used is the short exact sequence of the last block of the glued crossings of `Y`
(`KLRW/FreeStrand/GluedBlockIdeal.lean`): `R` is the state `Y` without the last glued crossing, `L`
is the state in which the last strand of the block has moved to the left end of the block, without
the first crossing of the block, and `m` is the diagram of this move.

## Main definitions

* `KLRW.AugmentedBlock.cone`: the cone of a chain map between two augmented blocks.

## Main statements

* `KLRW.AugmentedBlock.IsResolution.cone`: the cone of a lift of an injective map resolves the
  cokernel.
* `KLRW.AugmentedBlock.IsResolution.cone_of_isGluedMinuscule`: the cone for the short exact sequence
  of the last block.
-/

@[expose] public section

namespace KLRW

open CategoryTheory IdempotentSumComplex

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

namespace AugmentedBlock

variable {R L : AugmentedBlock θ P}

/-- **The cone of a chain map between two augmented blocks.** The state, the augmentation and the
lift are those of the target `R`. The set `B` of glued crossings is given, since the cokernel of the
map that the chain map lifts has more relations than the module of `R`. -/
@[reducible, simps complex state glued augmentation lift]
noncomputable def cone (φ : ChainMap L.complex R.complex) (B : Finset (Fin (P.numStrands - 1))) :
    AugmentedBlock θ P where
  complex := φ.cone
  state := R.state
  glued := B
  augmentation := Sum.elim R.augmentation 0
  lift := Sum.elim R.lift 0
  augmentation_mul_idemMorph
    | .inl b => R.augmentation_mul_idemMorph b
    | .inr _ => zero_mul _
  augmentation_eq_zero
    | .inl b, h => R.augmentation_eq_zero b h
    | .inr _, _ => rfl
  lift_mem := ⟨fun
    | .inl b => R.lift_mem.1 b
    | .inr _ => zero_mul _, fun
    | .inl b, h => R.lift_mem.2 b h
    | .inr _, _ => rfl⟩

/-! ## The two blocks of the cone -/

section Blocks

variable (φ : ChainMap L.complex R.complex) {H : ℕ} (hH : ∀ b, R.complex.deg b < H)
include hH

/-- The summands of the target of `φ` are a block of the cone that resolves the module of `R`. -/
lemma IsResolution.isResolutionOn_cone_inl (hR : R.IsResolution) :
    IsResolutionOn φ.cone (coneRank L.complex R.complex H) 0 H 0 (Submodule.comap
      (Fintype.linearCombination (KLRWAlg θ P) (Sum.elim R.augmentation 0)) R.ideal) := by
  refine isResolutionOn_of_embedding Sum.inl_injective (coneRank_mem_iff_inl hH)
    (fun b => (Nat.zero_add _).symm) (leftIdem_cone_inl φ) (leftComponent_cone_inl_inl φ)
    hR.exists_leftD_eq fun x hx => ?_
  refine (hR.exists_leftD_eq_iff _ (comp_embedding_mem_leftModule (M := R.complex) (T := φ.cone)
    (k := 0) (fun b => (Nat.zero_add _).symm) (leftIdem_cone_inl φ) hx.1)).trans
    (iff_of_eq (congrArg (· ∈ R.ideal) (Eq.symm ?_)))
  exact (sum_cone φ _).trans (add_eq_left.2 (Finset.sum_eq_zero fun _ _ => mul_zero _))

/-- The summands of the source of `φ` are a block of the cone that resolves the module of `L`, one
degree higher. -/
lemma IsResolution.isResolutionOn_cone_inr (hL : L.IsResolution)
    (hH' : ∀ c, L.complex.deg c < H) :
    IsResolutionOn φ.cone (coneRank L.complex R.complex H) H (2 * H) 1 (Submodule.comap
      (Fintype.linearCombination (KLRWAlg θ P) (Sum.elim 0 L.augmentation)) L.ideal) := by
  refine isResolutionOn_of_embedding Sum.inr_injective (coneRank_mem_iff_inr hH hH')
    (fun c => Nat.add_comm _ _) (leftIdem_cone_inr φ) (leftComponent_cone_inr_inr φ)
    hL.exists_leftD_eq fun x hx => ?_
  refine (hL.exists_leftD_eq_iff _ (comp_embedding_mem_leftModule (fun c => Nat.add_comm _ _)
    (leftIdem_cone_inr φ) hx.1)).trans (iff_of_eq (congrArg (· ∈ L.ideal) (Eq.symm ?_)))
  exact (sum_cone φ _).trans (add_eq_right.2 (Finset.sum_eq_zero fun _ _ => mul_zero _))

/-- The lift of `L` is a tuple of degree one on its block of the cone. -/
lemma exists_mem_leftModuleOn_cone_inr (hL : L.IsResolution) (hH' : ∀ c, L.complex.deg c < H) :
    ∃ y ∈ leftModuleOn φ.cone (coneRank L.complex R.complex H) H (2 * H) 1,
      ∑ a, y a * (Sum.elim 0 L.augmentation : _ → KLRWAlg θ P) a - idemMorph θ L.state ∈
        L.ideal := by
  refine ⟨_, extend_mem_leftModuleOn (k := 1) Sum.inr_injective
    (fun c => (coneRank_mem_iff_inr hH hH' _).2 ⟨c, rfl⟩) (fun c => Nat.add_comm _ _)
    (leftIdem_cone_inr φ) L.lift_mem, ?_⟩
  refine (congrArg (· - idemMorph θ L.state ∈ L.ideal) ((sum_cone φ _).trans ?_)).mpr hL.sum_sub_mem
  refine (add_eq_right.2 (Finset.sum_eq_zero fun _ _ => mul_zero _)).trans ?_
  exact Finset.sum_congr rfl fun c _ => congrArg (· * _) (Sum.inr_injective.extend_apply _ _ c)

end Blocks

/-! ## The cone as a resolution -/

/-- **The cone of a lift of an injective map resolves the cokernel.** Let `R` and `L` be
resolutions. Let the right multiplication by `m = e_{Y'} m` map the ideal of `L` to that of `R`
(`hle`) and be injective modulo the ideals (`hinj`), and let the chain map `φ` induce it on the
augmentations (`hlead`). If the ideal of the blocks of `B` is that of `R` plus `A m`, then the cone
is a resolution. -/
theorem IsResolution.cone (hR : R.IsResolution) (hL : L.IsResolution)
    (φ : ChainMap L.complex R.complex) {B : Finset (Fin (P.numStrands - 1))} {m : KLRWAlg θ P}
    (hm : idemMorph θ L.state * m = m) (hle : ∀ x ∈ L.ideal, x * m ∈ R.ideal)
    (hinj : ∀ x, x * idemMorph θ L.state = x → x * m ∈ R.ideal → x ∈ L.ideal)
    (hlead : ∀ c, L.complex.deg c = 0 →
      ∑ b, leftApp φ c b * R.augmentation b - L.augmentation c * m ∈ R.ideal)
    (hB : cyclotomicIdeal θ (gluedBlock B) R.state = R.ideal ⊔ Ideal.span {m}) :
    (AugmentedBlock.cone φ B).IsResolution := by
  obtain ⟨H, hR', hL'⟩ : ∃ H, (∀ b, R.complex.deg b < H) ∧ ∀ c, L.complex.deg c < H := by
    obtain ⟨H₁, h₁⟩ := Finite.exists_le R.complex.deg
    obtain ⟨H₂, h₂⟩ := Finite.exists_le L.complex.deg
    exact ⟨H₁ + H₂ + 1, fun b => by have := h₁ b; omega, fun c => by have := h₂ c; omega⟩
  refine isResolution_of_isResolutionOn (rank := coneRank L.complex R.complex H) (hi := 2 * H)
    ?_ ?_ ?_
  · rintro (b | c)
    · exact (hR' b).trans_le (by omega)
    · exact ((coneRank_mem_iff_inr hR' hL' _).2 ⟨c, rfl⟩).2
  · rw [ideal, hB]
    refine (hR.isResolutionOn_cone_inl φ hR').cone_of_augmentation
      (isTriangular_coneRank φ hR') (Nat.zero_le _) (by omega)
      (hL.isResolutionOn_cone_inr φ hR' hL') ?_ ?_ hm hle hinj ?_
      (exists_mem_leftModuleOn_cone_inr φ hR' hL hL')
    · rintro (b | c) h
      · exact absurd ((coneRank_mem_iff_inl hR' _).2 ⟨b, rfl⟩) h
      · rfl
    · rintro (b | c)
      · exact zero_mul _
      · exact L.augmentation_mul_idemMorph c
    · rintro (b | c) h _ hc
      · exact absurd (hR' b) (not_lt.2 h)
      · have hc' : L.complex.deg c = 0 := Nat.succ_injective hc
        rw [sum_cone]
        simpa [hc'] using hlead c hc'
  · have h := hR.sum_sub_mem
    rw [ideal, hB, sum_cone]
    exact Ideal.mem_sup_left (by simpa using h)

/-- **The cone for the last block.** Let the blocks of `B` be minuscule words of `Y`, and let the
parameters be units. Let `R` be a resolution for `Y` without the last glued crossing, and `L` one
for the state in which the last strand of the last block has moved to the left end of the block,
without the first crossing of the block. If a chain map from `L` to `R` induces the right
multiplication by the diagram of the move, then its cone is a resolution for `Y` and `B`. -/
theorem IsResolution.cone_of_isGluedMinuscule [DecidableRel Γ.Adj] (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hR : R.IsResolution)
    (hL : L.IsResolution) (φ : ChainMap L.complex R.complex)
    {B : Finset (Fin (P.numStrands - 1))} (hY : R.state.IsGluedMinuscule B) (hB : B.Nonempty)
    (hRB : R.glued = B.erase (B.max' hB)) (hLB : L.glued = B.erase (lastBlockFirst B hB))
    (hLY : L.state = R.state.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)))
    (hlead : ∀ c, L.complex.deg c = 0 →
      ∑ b, leftApp φ c b * R.augmentation b - L.augmentation c *
        pullLeftMorph θ R.state (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB)) ∈
          R.ideal) :
    (AugmentedBlock.cone φ B).IsResolution := by
  refine hR.cone hL φ ?_ (fun x hx => ?_) (fun x hx h => ?_) hlead ?_
  · rw [hLY]
    exact idemMorph_mul_of_mem _ (pullLeftMorph_mem_klrwHom θ R.state _ _)
  · rw [ideal, hRB]
    rw [ideal, hLB, hLY] at hx
    exact hY.mul_pullLeftMorph_mem hB hx
  · rw [ideal, hRB] at h
    rw [hLY] at hx
    rw [ideal, hLB, hLY]
    exact hY.mem_cyclotomicIdeal_of_mul_mem hr ht hu hB hx h
  · rw [ideal, hRB]
    exact hY.cyclotomicIdeal_eq_sup_span hB

end AugmentedBlock

end KLRW
