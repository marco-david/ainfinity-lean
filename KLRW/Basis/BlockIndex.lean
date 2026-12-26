/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockFactor
public import KLRW.Basis.ReducedBasis

/-! # Reindexing the block basis by shuffles

Let the positions of `Y` be cut into consecutive blocks by a monotone function `blk`. The index
`(a, v)` of a basis element from `X` to `Y` splits into the shuffle factor `σ` of the
permutation of `v` and the pair `(a, b)` of the dots and the normal word `b` of its block factor.
For each `σ`, these pairs are exactly the indices of the basis elements from the object `X_σ`
that `σ` makes from `X` to `Y` whose word preserves the blocks: the diagrams inside the blocks.

## Main definitions

* `KLRW.shuffleSet blk X`: the shuffles `σ` (with `σ⁻¹` increasing on each block) whose normal
  word never crosses two red strands of `X`.
* `KLRW.blockIndexSet blk Z Y`: the indices `(a, b)` of the basis from `Z` to `Y` whose word `b`
  preserves the blocks.
* `KLRW.normalIndexSetEquivBlocks hblk X Y`: the bijection from `normalIndexSet X Y` to the pairs
  of a shuffle `σ ∈ shuffleSet blk X` and an index in `blockIndexSet blk X_σ Y`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed} {α : Type*} [PartialOrder α]

/-- The shuffles from `X`: the permutations `σ` of the positions with `σ⁻¹` increasing on each
block, whose normal word never crosses two red strands of `X`. -/
def shuffleSet (blk : Fin P.numStrands → α) (X : KLRWObject P) :
    Set (Equiv.Perm (Fin P.numStrands)) :=
  {σ | (∀ p q, p < q → blk p = blk q → σ⁻¹ p < σ⁻¹ q) ∧ X.IsCrossable (normalWord σ)}

/-- The indices `(a, b)` of the basis of the morphisms from `Z` to `Y` whose normal word `b`
preserves the blocks: the diagrams that only cross strands inside the blocks. -/
def blockIndexSet (blk : Fin P.numStrands → α) (Z Y : KLRWObject P) :
    Set ((Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))) :=
  {i | i ∈ normalIndexSet Z Y ∧ ∀ p, blk (wordPerm i.2 p) = blk p}

variable {α : Type*} {blk : Fin P.numStrands → α} {Z : KLRWObject P}
  {ℓ : Fin P.numStrands} {σ : Equiv.Perm (Fin P.numStrands)} in
/-- A shuffle `σ` puts the last strand, at the position `ℓ`, at the end of a block: the
positions to the right of `σ ℓ` are in other blocks. -/
lemma blk_ne_of_mem_shuffleSet (hℓ : ℓ.val + 1 = P.numStrands) (hσ : σ ∈ shuffleSet blk Z)
    {q : Fin P.numStrands} (hq : σ ℓ < q) : blk q ≠ blk (σ ℓ) := fun h => by
  have : ℓ < σ⁻¹ q := by simpa using hσ.1 _ _ hq h.symm
  omega

variable {blk : Fin P.numStrands → α} (hblk : Monotone blk) {X Y : KLRWObject P}
include hblk

/-- The normal word of the block factor on top of the normal word of the shuffle factor of the
permutation of an index from `X` to `Y` never crosses two red strands of `X`. -/
lemma isCrossable_normalWord_blockFactor_append
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y) :
    X.IsCrossable (normalWord (blockFactor hblk (wordPerm i.2)) ++
      normalWord (shuffleFactor hblk (wordPerm i.2))) :=
  isCrossable_of_isReducedWord hi (isReducedWord_normalWord_blockFactor_append hblk _)
    (wordPerm_normalWord_blockFactor_append hblk _)

/-- The shuffle factor of the permutation of an index from `X` to `Y` is a shuffle from `X`. -/
lemma shuffleFactor_mem_shuffleSet {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hi : i ∈ normalIndexSet X Y) : shuffleFactor hblk (wordPerm i.2) ∈ shuffleSet blk X := by
  have hc := isCrossable_normalWord_blockFactor_append hblk hi
  exact ⟨fun _ _ => shuffleFactor_inv_lt hblk _, ((X.isCrossable_append _ _).mp hc).1⟩

/-- The dots and the normal word of the block factor of an index from `X` to `Y` are an index of
the basis from `X_σ` to `Y` inside the blocks, where `σ` is the shuffle factor. -/
lemma mem_blockIndexSet_blockFactor
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y) :
    (i.1, normalWord (blockFactor hblk (wordPerm i.2))) ∈ blockIndexSet blk
      (strandGenSeqEnd X ((normalWord (shuffleFactor hblk (wordPerm i.2))).map .cross)) Y := by
  have hc := isCrossable_normalWord_blockFactor_append hblk hi
  have hY := strandGenSeqEnd_map_cross_eq_of_wordPerm_eq hi hc
    (wordPerm_normalWord_blockFactor_append hblk _)
  rw [List.map_append, strandGenSeqEnd_append] at hY
  exact ⟨⟨isNormalWord_normalWord _, ((X.isCrossable_append _ _).mp hc).2, hY, hi.2.2.2⟩,
    by simpa using blk_blockFactor_apply hblk _⟩

/-- A word inside the blocks on top of the normal word of a shuffle gives an index from `X` to
`Y`. -/
lemma mem_normalIndexSet_of_blocks {σ : Equiv.Perm (Fin P.numStrands)}
    (hσ : σ ∈ shuffleSet blk X) {j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hj : j ∈ blockIndexSet blk (strandGenSeqEnd X ((normalWord σ).map .cross)) Y) :
    (j.1, normalWord (wordPerm j.2 * σ)) ∈ normalIndexSet X Y := by
  have hred := isReducedWord_append_of_target_blocks hblk hj.1.1.isReducedWord
    (isReducedWord_normalWord σ) hj.2 (by simpa using hσ.1)
  have hperm : wordPerm (j.2 ++ normalWord σ) = wordPerm (normalWord (wordPerm j.2 * σ)) := by
    simp
  have hcw : X.IsCrossable (j.2 ++ normalWord σ) :=
    (X.isCrossable_append _ _).mpr ⟨hσ.2, hj.1.2.1⟩
  have hcv := (isCrossable_iff_of_wordPerm_eq hred (isReducedWord_normalWord _) hperm).mp hcw
  refine ⟨isNormalWord_normalWord _, hcv, ?_, hj.1.2.2.2⟩
  rw [← hj.1.2.2.1, ← strandGenSeqEnd_append, ← List.map_append]
  exact strandGenSeqEnd_map_cross_congr hcv hcw hperm.symm

variable (X Y) in
/-- **Reindexing by shuffles.** The indices `(a, v)` of the basis from `X` to `Y` correspond to
the pairs of the shuffle factor `σ` of the permutation of `v`, a shuffle from `X`, and the index
`(a, b)` of the basis from `X_σ` to `Y` inside the blocks, with `b` the normal word of the block
factor; here `X_σ` is the object that the normal word of `σ` makes from `X`. -/
noncomputable def normalIndexSetEquivBlocks :
    normalIndexSet X Y ≃ Σ σ : shuffleSet blk X,
      blockIndexSet blk (strandGenSeqEnd X ((normalWord σ.1).map .cross)) Y where
  toFun i :=
    ⟨⟨_, shuffleFactor_mem_shuffleSet hblk i.2⟩, ⟨_, mem_blockIndexSet_blockFactor hblk i.2⟩⟩
  invFun j := ⟨_, mem_normalIndexSet_of_blocks hblk j.1.2 j.2.2⟩
  left_inv i := Subtype.ext (Prod.ext rfl (by
    simp [blockFactor_mul_shuffleFactor, normalWord_wordPerm i.2.1]))
  right_inv j := by
    obtain ⟨hβ, hσ⟩ := blockFactor_eq (hblk := hblk) (π := wordPerm (normalWord
      (wordPerm j.2.1.2 * j.1.1))) (by simp) j.2.2.2 j.1.2.1
    exact Sigma.subtype_ext (Subtype.ext hσ) (Prod.ext rfl (by
      simp only [hβ, normalWord_wordPerm j.2.2.1.1]))

@[simp] lemma normalIndexSetEquivBlocks_apply_fst (i : normalIndexSet X Y) :
    ((normalIndexSetEquivBlocks hblk X Y i).1 : Equiv.Perm (Fin P.numStrands)) =
      shuffleFactor hblk (wordPerm i.1.2) :=
  rfl

@[simp] lemma normalIndexSetEquivBlocks_apply_snd (i : normalIndexSet X Y) :
    ((normalIndexSetEquivBlocks hblk X Y i).2 :
        (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))) =
      (i.1.1, normalWord (blockFactor hblk (wordPerm i.1.2))) :=
  rfl

end KLRW
