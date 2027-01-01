/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.DirectSum
public import KLRW.FreeStrand.AugmentedConeExistence
public import KLRW.FreeStrand.BlockCone

/-! # Cones over given augmented blocks exist

Let `P` have two red strands and weight zero, and let the parameters be units. Let `D k` be
augmented blocks that are resolutions of the standard modules of their states `Y k`, where the
`Y k` represent every far class of states whose blocks are minuscule words exactly once. This file
shows that there is a cone over the blocks `D k` (`KLRW.IsBlockCone`): the components between
different blocks exist. So the cup module of a state `Y k₀` has a projective resolution whose
summands are exactly those of the `D k`, with the degrees raised by the length of the last block of
`Y k`. Nothing has to be given or tested between the blocks.

The components of lowest degree are `augmentation · moveElt · lift`. The other components are not
computed, and nothing is said about their degrees in the grading of the algebra.

The general statement is `KLRW/FreeStrand/AugmentedConeExistence.lean`. It is transferred here from
the chosen states of the far classes to the states `Y k`.

## Main statements

* `KLRW.IsAugmentedDecomposition.exists_isAugmentedCone`: the cone over named states.
* `KLRW.IsBlockDecomposition.exists_isBlockCone`: the cone over augmented blocks, for a complex that
  is their direct sum.
* `KLRW.isBlockDecomposition_sigma`: the direct sum of a finite family of augmented blocks.
* `KLRW.exists_projectiveResolution_of_blocks`: the projective resolution of the cup module, with
  the summands of a finite family of augmented blocks.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject IdempotentSumComplex

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable [LinearOrder V] {S : Type u'} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2}

/-! ## Cones over named states -/

section Named

variable {κ : Type*} {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {Y : κ → KLRWObject P} {lo hi : κ → ℕ} {w : κ → T.ι → KLRWAlg θ P}
variable {F : T.ι → T.ι → KLRWAlg θ P}

/-- A matrix of leading components for named states is one for the chosen states of the far
classes, with the augmentations followed by the far morphisms. -/
theorem IsLeadingMatrix.withFarReps (hF : IsLeadingMatrix T rank Y lo hi w F)
    (hY : IsNamedFamily Y) :
    IsLeadingMatrix T rank (fun i : BlockRep P => i.1) (lo ∘ hY.repEquiv.symm)
      (hi ∘ hY.repEquiv.symm) (farRepColumns hY w) F where
  exists_mem := by
    simpa only [hY.repEquiv.surjective.exists, Function.comp_apply, Equiv.symm_apply_apply,
      hY.coe_repEquiv, lastBlockLength_farRep] using hF.exists_mem
  idem_mul := hF.idem_mul
  mul_idem := hF.mul_idem
  inducesMoves := hF.inducesMoves.withFarReps hY

omit [DecidableRel Γ.Adj] in
/-- If the components of a matrix `c` from the summands of lowest degree of the blocks to the blocks
of the next smaller degree are those of `F`, and `F` induces the differential of the complex of
standard modules, then `c` does. -/
lemma InducesMoves.congr (hF : InducesMoves T rank Y lo hi w F)
    (hT : IsAugmentedDecomposition T rank Y lo hi w) {c : T.ι → T.ι → KLRWAlg θ P}
    (h : ∀ k l, (Y k).lastBlockLength = (Y l).lastBlockLength + 1 → ∀ a b, lo k ≤ rank a →
      rank a < hi k → T.deg a = (Y k).lastBlockLength → lo l ≤ rank b → rank b < hi l →
        c a b = F a b) : InducesMoves T rank Y lo hi w c := fun k l hkl a ha ha' hd => by
  refine (congrArg (· - w k a * moveElt θ (Y k) (Y l) ∈ standardIdeal θ (Y l))
    (Finset.sum_congr rfl fun b _ => ?_)).mpr (hF k l hkl a ha ha' hd)
  by_cases hb : lo l ≤ rank b ∧ rank b < hi l
  · rw [h k l hkl a b ha ha' hd hb.1 hb.2]
  · rw [hT.eq_zero l b fun h => hb h.1, mul_zero, mul_zero]

/-- **The iterated cone over named states exists.** Let `P` have two red strands and weight zero,
and let the parameters `t` and `u` be units. Suppose that `T` is divided into resolutions of the
standard modules of the named states `Y k`, with general augmentations, and that it has no
components between different blocks. Let `F` be a matrix of leading components. Then there is a
differential for which `T` is an iterated cone. It agrees with the one of `T` between blocks of the
same degree, in particular inside every block, and its components of lowest degree between blocks
whose degrees differ by one are those of `F`. -/
theorem IsAugmentedDecomposition.exists_isAugmentedCone
    (hT : IsAugmentedDecomposition T rank Y lo hi w) (hY : IsNamedFamily Y) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hF : IsLeadingMatrix T rank Y lo hi w F)
    (h0 : ∀ k l, k ≠ l → ∀ a b, lo k ≤ rank a → rank a < hi k → lo l ≤ rank b → rank b < hi l →
      leftComponent T a b = 0) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ k l, (Y k).lastBlockLength = (Y l).lastBlockLength → ∀ a b, lo k ≤ rank a →
        rank a < hi k → lo l ≤ rank b → rank b < hi l → c a b = leftComponent T a b) ∧
      (∀ k l, (Y k).lastBlockLength = (Y l).lastBlockLength + 1 → ∀ a b, lo k ≤ rank a →
        rank a < hi k → T.deg a = (Y k).lastBlockLength → lo l ≤ rank b → rank b < hi l →
          c a b = F a b) ∧
      IsAugmentedCone (KLRW.withLeftComponents T c hc) rank Y lo hi w := by
  obtain ⟨c, hc, hcT, hcF, htri⟩ := (hT.withFarReps hY).exists_isLeftDifferential_of_isLeadingMatrix
    hw ht hu (hF.withFarReps hY) (by
      simpa only [hY.repEquiv.surjective.forall, Function.comp_apply, Equiv.symm_apply_apply, ne_eq,
        EmbeddingLike.apply_eq_iff_eq] using h0)
  simp only [hY.repEquiv.surjective.forall, Function.comp_apply, Equiv.symm_apply_apply,
    hY.coe_repEquiv, lastBlockLength_farRep] at hcT hcF
  have hT' := hT.withLeftComponents hc hcT htri
  refine ⟨c, hc, hcT, hcF, hT', hF.inducesMoves.congr hT
    fun k l hkl a b h₁ h₂ hd h₃ h₄ => ?_⟩
  rw [leftComponent_withLeftComponents, hcF k l hkl a b h₁ h₂ hd h₃ h₄]

end Named

/-! ## Cones over augmented blocks -/

section Blocks

variable {κ : Type*} {T : IdempotentSumComplex (KLRWCat θ P)} {D : κ → AugmentedBlock θ P}
variable {emb : ∀ k, (D k).complex.ι → T.ι}

omit [DecidableRel Γ.Adj] [LinearOrder V] in
/-- A decomposition into augmented blocks stays one for a differential that agrees with the one of
`T` inside the blocks, and whose components between different blocks lower the length. -/
lemma IsBlockDecomposition.withLeftComponents (hT : IsBlockDecomposition T D emb)
    {c : T.ι → T.ι → KLRWAlg θ P} (hc : IsLeftDifferential T c)
    (hcT : ∀ k i j, c (emb k i) (emb k j) = leftComponent T (emb k i) (emb k j))
    (hlt : ∀ k l, k ≠ l → (D k).state.lastBlockLength ≤ (D l).state.lastBlockLength → ∀ i j,
      c (emb k i) (emb l j) = 0) :
    IsBlockDecomposition (KLRW.withLeftComponents T c hc) D emb where
  bijective := hT.bijective
  deg_emb := hT.deg_emb
  leftIdem_emb := hT.leftIdem_emb
  leftComponent_emb k i j := by
    rw [leftComponent_withLeftComponents, hcT, hT.leftComponent_emb]
  leftComponent_emb_eq_zero k l hkl h i j := by
    rw [leftComponent_withLeftComponents, hlt k l hkl h]

omit [DecidableRel Γ.Adj] in
/-- The entries of the leading matrix for the augmentations and the lifts of the blocks. -/
lemma IsBlockDecomposition.leadingMatrix_emb [Fintype κ] (hT : IsBlockDecomposition T D emb)
    {rank : T.ι → ℕ} {lo hi : κ → ℕ}
    (hmem : ∀ k a, (lo k ≤ rank a ∧ rank a < hi k) ↔ a ∈ Set.range (emb k))
    (hA : IsAugmentedDecomposition T rank (fun k => (D k).state) lo hi
      fun k => Function.extend (emb k) (D k).augmentation 0) {k l : κ}
    (hkl : (D k).state.lastBlockLength = (D l).state.lastBlockLength + 1) (i j) :
    leadingMatrix θ (fun k => (D k).state) (fun k => Function.extend (emb k) (D k).augmentation 0)
      (fun k => Function.extend (emb k) (D k).lift 0) (emb k i) (emb l j) =
        (D k).augmentation i * moveElt θ (D k).state (D l).state * (D l).lift j := by
  rw [hA.leadingMatrix_apply (hT.extend_lift_mem hmem) hkl ((hmem k _).2 ⟨i, rfl⟩)
    ((hmem l _).2 ⟨j, rfl⟩), (hT.injective k).extend_apply, (hT.injective l).extend_apply]

end Blocks

variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable (hw : P.weight = 0)
include hr ht hu hw

/-- **The cone over augmented blocks exists.** Let `T` be the direct sum of the augmented blocks
`D k`, with raised degrees. Suppose that the `D k` are resolutions of the standard modules of their
states, which are a named family, and that the augmentations absorb the idempotents of the
summands. Then there is a differential for which `T` is a cone over the `D k`. Its components of
lowest degree between two blocks are `augmentation · moveElt · lift`. -/
theorem IsBlockDecomposition.exists_isBlockCone {κ : Type*}
    {T : IdempotentSumComplex (KLRWCat θ P)} {D : κ → AugmentedBlock θ P}
    {emb : ∀ k, (D k).complex.ι → T.ι} (hT : IsBlockDecomposition T D emb)
    (h0 : ∀ k l, k ≠ l → ∀ i j, leftComponent T (emb k i) (emb l j) = 0)
    (hN : IsNamedFamily fun k => (D k).state)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    (hidem : ∀ k i, leftIdem (D k).complex i * (D k).augmentation i = (D k).augmentation i) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ k l, (D k).state.lastBlockLength = (D l).state.lastBlockLength + 1 →
        ∀ i j, (D k).complex.deg i = 0 → c (emb k i) (emb l j) =
          (D k).augmentation i * moveElt θ (D k).state (D l).state * (D l).lift j) ∧
      IsBlockCone (KLRW.withLeftComponents T c hc) D emb := by
  have := Finite.of_equiv _ hN.repEquiv.symm
  have := Fintype.ofFinite κ
  obtain ⟨rank, lo, hi, hmem, hA⟩ :=
    hT.exists_isAugmentedDecomposition hr ht hu hN.isBlockMinuscule hB hD
  have hF := hA.isLeadingMatrix (hT.extend_lift_mem hmem)
    (fun k => hT.leftIdem_mul_extend_augmentation (hidem k)) fun k =>
      AugmentedBlock.ideal_eq_standardIdeal hr ht hu (hN.isBlockMinuscule k) (hB k) ▸
        hT.sum_extend_lift_sub_mem (hD k)
  obtain ⟨c, hc, hcT, hcF, hC⟩ := hA.exists_isAugmentedCone hN hw ht hu hF
    fun k l hkl a b h₁ h₂ h₃ h₄ => by
      obtain ⟨i, rfl⟩ := (hmem k a).1 ⟨h₁, h₂⟩
      obtain ⟨j, rfl⟩ := (hmem l b).1 ⟨h₃, h₄⟩
      exact h0 k l hkl i j
  have hrank k i : lo k ≤ rank (emb k i) ∧ rank (emb k i) < hi k := (hmem k _).2 ⟨i, rfl⟩
  have hlead k l hkl i j (hi : (D k).complex.deg i = 0) :=
    (hcF k l hkl _ _ (hrank k i).1 (hrank k i).2 (by rw [hT.deg_emb, hi, add_zero])
      (hrank l j).1 (hrank l j).2).trans (hT.leadingMatrix_emb hmem hA hkl i j)
  refine ⟨c, hc, hlead, hT.withLeftComponents hc (fun k i j => hcT k k rfl _ _ (hrank k i).1
    (hrank k i).2 (hrank k j).1 (hrank k j).2) fun k l hkl h i j => ?_,
    fun k l hkl i hi => ⟨0, fun j _ => ?_⟩⟩
  · obtain h | h := h.eq_or_lt
    · rw [hcT k l h _ _ (hrank k i).1 (hrank k i).2 (hrank l j).1 (hrank l j).2, h0 k l hkl]
    · rw [← leftComponent_withLeftComponents hc]
      exact hC.isTriangular _ _ ((hrank k i).2.le.trans ((hA.hi_le_lo k l h).trans (hrank l j).1))
  · simp only [leftComponent_withLeftComponents, hlead k l hkl i j hi, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]

omit [DecidableRel Γ.Adj] [LinearOrder V] hr ht hu hw in
/-- The direct sum of a finite family of augmented blocks, with the degrees raised by the lengths of
the last blocks of the states, is divided into these blocks. -/
lemma isBlockDecomposition_sigma {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : κ → AugmentedBlock θ P) :
    IsBlockDecomposition (sigma (fun k => (D k).complex) fun k => (D k).state.lastBlockLength) D
      Sigma.mk where
  bijective := Function.bijective_id
  deg_emb _ _ := rfl
  leftIdem_emb _ _ := rfl
  leftComponent_emb := leftComponent_sigma_self _ _
  leftComponent_emb_eq_zero _ _ hkl _ := leftComponent_sigma_of_ne (fun k => (D k).complex) _ hkl

/-- **The projective resolution of a cup module from given blocks.** Let `P` have two red strands
and weight zero, and let the parameters be units. Let `D k` be finitely many augmented blocks that
are resolutions of the standard modules of their states, which are a named family, and let at most
the state of `D k₀` have degree zero. Then the cup module of the state of `D k₀` has a projective
resolution whose summands are those of the `D k`, with the degrees raised by the length of the last
block of the state. The components between different blocks exist, and need not be given. Those of
lowest degree are `augmentation · moveElt · lift`, multiplied by the idempotent of the row. -/
theorem exists_projectiveResolution_of_blocks {κ : Type} [Fintype κ] [DecidableEq κ]
    (D : κ → AugmentedBlock θ P) (hN : IsNamedFamily fun k => (D k).state)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    {k₀ : κ} (h₀ : ∀ l, (D l).state.lastBlockLength = 0 → l = k₀) :
    ∃ (c : _) (hc : IsLeftDifferential
        (sigma (fun k => (D k).complex) fun k => (D k).state.lastBlockLength) c),
      (∀ k i j, c ⟨k, i⟩ ⟨k, j⟩ = leftComponent (D k).complex i j) ∧
      (∀ k l, (D k).state.lastBlockLength = (D l).state.lastBlockLength + 1 →
        ∀ i j, (D k).complex.deg i = 0 → c ⟨k, i⟩ ⟨l, j⟩ = leftIdem (D k).complex i *
          (D k).augmentation i * moveElt θ (D k).state (D l).state * (D l).lift j) ∧
      ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
          {(Submodule.Quotient.mk (idemMorph θ (D k₀).state) :
            KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})),
        R.complex = leftChainComplex (withLeftComponents _ c hc) := by
  obtain ⟨c, hc, hlead, hC⟩ :=
    (isBlockDecomposition_sigma fun k => (D k).normalize).exists_isBlockCone hr ht hu hw
      (fun k l hkl => leftComponent_sigma_of_ne (fun k => (D k).complex) _ hkl) hN hB
      (fun k => (hD k).normalize) fun k => (D k).leftIdem_mul_normalize
  exact ⟨c, hc, fun k i j => (leftComponent_withLeftComponents hc _ _).symm.trans
    (hC.leftComponent_emb k i j), hlead,
    hC.exists_projectiveResolution hr ht hu hN hB (fun k => (hD k).normalize) hw h₀⟩

end KLRW
