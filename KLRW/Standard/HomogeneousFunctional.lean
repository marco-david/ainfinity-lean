/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.RedLabels

/-! # A functional that recognizes the homogeneous words inside the blocks

Let the positions be cut into consecutive blocks by a monotone function `blk`, and let every red
strand of the object `Y` be alone in its block. This file constructs a linear functional on the
KLRW algebra whose value on a word from `Y` to `W` inside the blocks is `1` if every crossing of
the word is far and the word has no dot (`KLRW.KLRWObject.IsHomogeneousWord`), and `0` otherwise.
In particular, over a nontrivial ring a word of far crossings inside the blocks is not in the span
of the words inside the blocks with the same ends that have a dot or a crossing that is not far.

The functional comes from a homogeneous representation of the KLRW algebra for *other* red labels
`R`: it is enough that `Y` belongs to a homogeneous set of states for the labels `R`.

## Main results

* `KLRW.exists_linearMap_wordMorph_eq_ite`: the functional for a state of a homogeneous set, on
  all words that start at this state.
* `KLRW.exists_linearMap_blockWord_eq_ite`: the functional on the words inside the blocks, for
  every commutative ring, all parameters and all red labels.

## Implementation notes

The change of the red labels (`KLRW.exists_linearMap_wordMorph_withRedStrands`) is available over a
domain with nondegenerate parameters. So the functional is constructed for the universal parameters
over `ℤ` and then specialized.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

open Classical in
/-- For a state `Y` of a homogeneous set, there is a linear functional on the KLRW algebra with
the value `1` on the homogeneous words that start at `Y` and `0` on all other words that start at
`Y`: the sum of the coordinates of the image of the basis vector of `Y` in the homogeneous
representation. -/
theorem exists_linearMap_wordMorph_eq_ite {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
    {C : Set (KLRWObject P)} (hC : IsHomogeneousClass C) {Y : KLRWObject P} (hY : Y ∈ C) :
    ∃ χ : KLRWAlg θ P →ₗ[S] S, ∀ ops : List (StrandGenOp P),
      χ (wordMorph θ Y ops) = if Y.IsHomogeneousWord ops then 1 else 0 := by
  refine ⟨(∑ Z : C, LinearMap.proj Z) ∘ₗ LinearMap.applyₗ (Pi.single ⟨Y, hY⟩ 1) ∘ₗ
    (homogeneousRep θ hC).toLinearMap, fun ops => ?_⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
    LinearMap.sum_apply, LinearMap.proj_apply, homogeneousRep_wordMorph,
    homogeneousRepFree_strandGenSeq S hC, extend_val_of_mem S hY, Pi.single_eq_same]
  by_cases h : Y.IsHomogeneousWord ops
  · rw [Finset.sum_eq_single_of_mem ⟨_, hC.strandGenSeqEnd_mem hY h⟩ (Finset.mem_univ _)]
    · simp [h]
    · exact fun Z _ hZ => ite_eq_right fun hZ' => hZ (Subtype.ext hZ'.2)
  · simp [h]

open Classical in
/-- **A functional that recognizes the homogeneous words inside the blocks.** Let every red strand
of `Y` be alone in its block, and let `Y` belong to a homogeneous set of states for some red labels
`R`, which need not be those of `P`. Then, for every commutative ring and all parameters, there is
a linear functional on the KLRW algebra of `P` whose value on a word from `Y` to `W` inside the
blocks is `1` if every move of the word is the identity or a far crossing, and `0` otherwise. -/
theorem exists_linearMap_blockWord_eq_ite {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
    {α : Type*} [PartialOrder α] {blk : Fin P.numStrands → α} (hblk : Monotone blk)
    (R : Fin numRed → DominantWeight Γ) {C : Set (KLRWObject (P.withRedStrands R))}
    (hC : IsHomogeneousClass C) {Y : KLRWObject P} (hY : Y.withRedStrands R ∈ C)
    (hred : ∀ p q, (Y.strandSeq p).color = .red → blk p = blk q → p = q) (W : KLRWObject P) :
    ∃ ψ : KLRWAlg θ P →ₗ[S] S, ∀ ops : List (StrandGenOp P), IsBlockWord blk ops →
      strandGenSeqEnd Y ops = W →
      ψ (wordMorph θ Y ops) = if Y.IsHomogeneousWord ops then 1 else 0 := by
  obtain ⟨f, rfl⟩ := exists_map_univParams θ
  obtain ⟨χ, hχ⟩ := exists_linearMap_wordMorph_eq_ite (univParams ℤ Γ) hC hY
  obtain ⟨T, hT⟩ := exists_linearMap_wordMorph_withRedStrands R
    (univParams_isNondegenerate Γ ℤ) hblk hred W
  obtain ⟨ψ, hψ⟩ := exists_linearMap_wordMorph_map f (χ ∘ₗ T)
  refine ⟨ψ, fun ops h hW => ?_⟩
  rw [hψ, LinearMap.comp_apply, hT ops h hW, hχ, apply_ite f, map_one, map_zero]
  exact if_congr (Y.isHomogeneousWord_withRedStrands R ops) rfl rfl

end KLRW
