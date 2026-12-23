/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan

/-! # The block decomposition relative to coarser blocks

Let the positions be cut into consecutive blocks by a monotone function `blk`, and each of these
blocks into smaller consecutive blocks by a monotone function `blk'`. Every diagram inside the
coarse blocks is a combination of diagrams inside the fine blocks followed by shuffles of the
fine blocks that stay inside the coarse blocks. For the trivial coarse decomposition with one
block this is `KLRW.klrwHom_le_span_shuffleMorph_mul`.

## Main results

* `KLRW.blockHom_le_span_shuffleMorph_mul`: the decomposition with the shuffles at the target.
* `KLRW.blockHom_le_span_mul_flip_shuffleMorph`: the decomposition with the shuffles at the
  source.
* `KLRW.unop_flip_mem_blockHom_iff`: the reflection exchanges the diagrams inside the blocks from
  `Y` to `Z` and those from `Z` to `Y`.

## Proof

The reflection of a diagram inside the coarse blocks is a combination of normal diagrams
$y^a ψ_v e_X$ whose words `v` only cross inside the coarse blocks. The proof is an induction on the
number of crossings of `v`. The permutation `π` of `v` is the product of a permutation of the fine
blocks and a shuffle `σ`, and both preserve the coarse blocks. Their normal words, one on top of
the other, are a reduced word `w` of `π` that only crosses inside the coarse blocks. The
reflection of $y^a ψ_w e_X$ is a diagram inside the fine blocks followed by the shuffle `σ`, and
$y^a ψ_w e_X - y^a ψ_v e_X$ is a combination of words with fewer crossings, again inside the coarse
blocks. This induction is `KLRW.idemMorph_mul_mem_of_forall_exists_isReducedWord`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {α β : Type*} {blk : Fin P.numStrands → α} {blk' : Fin P.numStrands → β}

/-! ## The reflection of the diagrams inside the blocks -/

/-- To bound the reflection of a combination, it suffices to bound the reflections of its
terms. -/
lemma unop_flip_mem_of_mem_span {s : Set (KLRWAlg θ P)} {T : Submodule S (KLRWAlg θ P)}
    (h : ∀ y ∈ s, (KLRWAlg.flip θ y).unop ∈ T) {x : KLRWAlg θ P} (hx : x ∈ Submodule.span S s) :
    (KLRWAlg.flip θ x).unop ∈ T :=
  (Submodule.map_span_le ((MulOpposite.opLinearEquiv S).symm.toLinearMap ∘ₗ
    (KLRWAlg.flip θ).toLinearMap) s T).mpr h (Submodule.mem_map_of_mem hx)

/-- The reflection of a diagram inside the blocks from `Y` to `Z` is a diagram inside the blocks
from `Z` to `Y`. -/
lemma unop_flip_mem_blockHom {Y Z : KLRWObject P} {x : KLRWAlg θ P}
    (hx : x ∈ blockHom θ blk Y Z) : (KLRWAlg.flip θ x).unop ∈ blockHom θ blk Z Y := by
  refine unop_flip_mem_of_mem_span ?_ hx
  rintro _ ⟨ops, h, rfl, rfl⟩
  rw [KLRWAlg.flip_wordMorph]
  exact wordMorph_mem_blockHom ((crossingsIn_reverse ops).2 h) (strandGenSeqEnd_reverse Y ops)

/-- **The reflection exchanges the diagrams inside the blocks** from `Y` to `Z` and those from `Z`
to `Y`. -/
theorem unop_flip_mem_blockHom_iff {Y Z : KLRWObject P} {x : KLRWAlg θ P} :
    (KLRWAlg.flip θ x).unop ∈ blockHom θ blk Z Y ↔ x ∈ blockHom θ blk Y Z :=
  ⟨fun h => by simpa only [KLRWAlg.unop_flip_unop_flip] using unop_flip_mem_blockHom h,
    unop_flip_mem_blockHom⟩

/-- The reflection of the diagram of the shuffle `adjSwap k` is the crossing `k`. -/
lemma unop_flip_shuffleMorph_adjSwap (X : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    (KLRWAlg.flip θ (shuffleMorph θ X (adjSwap k))).unop = wordMorph θ X [.cross k] := by
  simp [shuffleMorph, conormalMorph, shuffleSource, KLRWAlg.flip_wordMorph]

/-! ## The factors of a permutation that preserves the coarse blocks -/

variable [PartialOrder α] [PartialOrder β]

omit [DecidableEq V] [PartialOrder α] in
/-- If `π` preserves the coarse blocks, then so does its shuffle factor for the fine blocks. -/
lemma blk_shuffleFactor_apply (hblk' : Monotone blk')
    (hfine : ∀ p q, blk' p = blk' q → blk p = blk q) {π : Equiv.Perm (Fin P.numStrands)}
    (hπ : ∀ p, blk (π p) = blk p) (p : Fin P.numStrands) :
    blk (shuffleFactor hblk' π p) = blk p := by
  rw [← hπ p, ← hfine _ _ (blk_blockFactor_apply hblk' π (shuffleFactor hblk' π p)),
    ← Equiv.Perm.mul_apply, blockFactor_mul_shuffleFactor]

omit [DecidableEq V] in
/-- If `π` preserves the coarse blocks, then the normal words of its two factors for the fine
blocks only cross strands inside a coarse block. -/
lemma blk_adjLeft_eq_of_mem_normalWord_append (hblk : Monotone blk) (hblk' : Monotone blk')
    (hfine : ∀ p q, blk' p = blk' q → blk p = blk q) {π : Equiv.Perm (Fin P.numStrands)}
    (hπ : ∀ p, blk (π p) = blk p) :
    ∀ k ∈ normalWord (blockFactor hblk' π) ++ normalWord (shuffleFactor hblk' π),
      blk (adjLeft k) = blk (adjRight k) :=
  List.forall_mem_append.mpr
    ⟨fun k hk => hfine _ _ (blk_adjLeft_eq_of_mem_normalWord_blockFactor hblk' π k hk),
      blk_adjLeft_eq_of_mem_normalWord hblk (blk_shuffleFactor_apply hblk' hfine hπ)⟩

/-! ## Shuffles at the target -/

/-- For a basis element $y^a ψ_v e_X$ from `X` to `Y` with permutation `π`, the reflection of
$y^a ψ_w e_X$, where `w` is the normal word of the block factor on top of the normal word of the
shuffle factor of `π`, is a diagram inside the blocks followed by the shuffle factor of `π`. -/
lemma exists_unop_flip_normalMorph_append_eq (hblk' : Monotone blk') {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y) :
    ∃ u ∈ blockHom θ blk' Y (shuffleSource X (shuffleFactor hblk' (wordPerm i.2))),
      (KLRWAlg.flip θ (normalMorph θ X i.1 (normalWord (blockFactor hblk' (wordPerm i.2)) ++
        normalWord (shuffleFactor hblk' (wordPerm i.2))))).unop =
          shuffleMorph θ X (shuffleFactor hblk' (wordPerm i.2)) * u := by
  set ds := (List.finRange P.numStrands).flatMap fun p => List.replicate (i.1 p) p
  have hds : (fun p => ds.count p) = i.1 := funext (count_flatMap_finRange_replicate i.1)
  have hb := mem_blockIndexSet_blockFactor hblk' hi
  refine ⟨conormalMorph θ Y ds (normalWord (blockFactor hblk' (wordPerm i.2))),
    conormalMorph_mem_blockHom hblk' (by rwa [hds]), ?_⟩
  rw [shuffleMorph, ← conormalMorph_append hb.1.2.2.1, ← hds]
  refine (conormalMorph_eq_unop_flip ds (strandGenSeqEnd_map_cross_eq_of_wordPerm_eq hi ?_ ?_)).symm
  · exact isCrossable_normalWord_blockFactor_append hblk' hi
  · exact wordPerm_normalWord_blockFactor_append hblk' _

variable (θ) in
/-- **The relative block decomposition, with the shuffles at the target.** Let the blocks of
`blk'` be finer than those of `blk`. A diagram inside the coarse blocks from `Y` to `X` is a
combination of diagrams inside the fine blocks from `Y`, followed by shuffles of the fine blocks
into `X` that do not leave the coarse blocks. -/
theorem blockHom_le_span_shuffleMorph_mul (hblk : Monotone blk) (hblk' : Monotone blk')
    (hfine : ∀ p q, blk' p = blk' q → blk p = blk q) (X Y : KLRWObject P) :
    blockHom θ blk Y X ≤ Submodule.span S {x | ∃ σ ∈ shuffleSet blk' X,
      (∀ p, blk (σ p) = blk p) ∧ ∃ u ∈ blockHom θ blk' Y (shuffleSource X σ),
        x = shuffleMorph θ X σ * u} := by
  intro x hx
  rw [← KLRWAlg.unop_flip_unop_flip θ x]
  refine unop_flip_mem_of_mem_span ?_ (unop_flip_mem_blockHom hx)
  rintro _ ⟨ops, h, hY, rfl⟩
  have hmem : wordMorph θ X ops ∈ klrwHom θ X Y := hY ▸ wordMorph_mem_klrwHom θ X ops
  rw [← idemMorph_mul_of_mem _ hmem]
  refine (Submodule.mem_comap (f := (MulOpposite.opLinearEquiv S).symm.toLinearMap ∘ₗ
    (KLRWAlg.flip θ).toLinearMap)).mp (idemMorph_mul_mem_of_forall_exists_isReducedWord θ
      (fun i hi hiK => ?_) (wordMorph_mem_lowerSpan (Nat.lt_succ_self _) h))
  have hπ := blk_wordPerm_apply hiK
  refine ⟨_, isReducedWord_normalWord_blockFactor_append hblk' (wordPerm i.2),
    blk_adjLeft_eq_of_mem_normalWord_append hblk hblk' hfine hπ,
    wordPerm_normalWord_blockFactor_append hblk' _, Submodule.subset_span ?_⟩
  exact ⟨_, shuffleFactor_mem_shuffleSet hblk' hi, blk_shuffleFactor_apply hblk' hfine hπ,
    exists_unop_flip_normalMorph_append_eq hblk' hi⟩

/-! ## Shuffles at the source -/

variable (θ) in
/-- **The relative block decomposition, with the shuffles at the source.** Let the blocks of
`blk'` be finer than those of `blk`. A diagram inside the coarse blocks from `Y` to `X` is a
combination of reflected shuffles of the fine blocks out of `Y` that do not leave the coarse
blocks, followed by diagrams inside the fine blocks into `X`. -/
theorem blockHom_le_span_mul_flip_shuffleMorph (hblk : Monotone blk) (hblk' : Monotone blk')
    (hfine : ∀ p q, blk' p = blk' q → blk p = blk q) (X Y : KLRWObject P) :
    blockHom θ blk Y X ≤ Submodule.span S {x | ∃ σ ∈ shuffleSet blk' Y,
      (∀ p, blk (σ p) = blk p) ∧ ∃ u ∈ blockHom θ blk' (shuffleSource Y σ) X,
        x = u * (KLRWAlg.flip θ (shuffleMorph θ Y σ)).unop} := by
  intro x hx
  rw [← KLRWAlg.unop_flip_unop_flip θ x]
  refine unop_flip_mem_of_mem_span ?_
    (blockHom_le_span_shuffleMorph_mul θ hblk hblk' hfine Y X (unop_flip_mem_blockHom hx))
  rintro _ ⟨σ, hσ, hσb, u, hu, rfl⟩
  exact Submodule.subset_span ⟨σ, hσ, hσb, _, unop_flip_mem_blockHom hu,
    by rw [map_mul, MulOpposite.unop_mul]⟩

end KLRW
