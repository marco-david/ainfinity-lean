/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan

/-! # Diagrams inside blocks

Three general facts on the modules `KLRW.blockHom` of the diagrams inside the blocks of a block
function `blk`, for the study of the left ideals that they generate.

## Main statements

* `KLRW.mem_of_mem_span_of_subset`: a left ideal that contains a set contains its span over the ring
  of coefficients.
* `KLRW.blockHom_mono`: the diagrams inside some blocks are inside all coarser blocks.
* `KLRW.exists_perm_strandSeq_eq_of_mem_blockHom`: if there is a nonzero diagram inside the blocks
  between two states, they have the same strands in each block.
-/

@[expose] public section

namespace KLRW

/-- A left ideal of an `S`-algebra that contains a set `T` contains the `S`-span of `T`. -/
lemma mem_of_mem_span_of_subset {S A : Type*} [CommSemiring S] [Semiring A] [Algebra S A]
    {T : Set A} {J : Ideal A} {x : A} (hx : x ∈ Submodule.span S T) (h : ∀ t ∈ T, t ∈ J) : x ∈ J :=
  (Submodule.span_le (p := J.restrictScalars S)).2 h hx

section Mono

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {P : KLRWStructure Γ numRed}
variable {α β : Type*} {blk : Fin P.numStrands → α} {blk' : Fin P.numStrands → β}
variable (θ : KLRWParams S Γ)

/-- The diagrams inside some blocks are inside all coarser blocks. -/
lemma blockHom_mono (hfine : ∀ p q, blk' p = blk' q → blk p = blk q) (Y Z : KLRWObject P) :
    blockHom θ blk' Y Z ≤ blockHom θ blk Y Z := by
  refine Submodule.span_mono ?_
  rintro _ ⟨ops, h, hZ, rfl⟩
  exact ⟨ops, fun k hk => hfine _ _ (h k hk), hZ, rfl⟩

end Mono

section Strands

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {α : Type*} [PartialOrder α] {blk : Fin P.numStrands → α} {Y Z : KLRWObject P}

/-- If there is a nonzero diagram inside the blocks from `Y` to `Z`, then `Y` and `Z` have the same
strands in each block, in some order. -/
lemma exists_perm_strandSeq_eq_of_mem_blockHom (hblk : Monotone blk) {x : KLRWAlg θ P}
    (hx : x ∈ blockHom θ blk Y Z) (h0 : x ≠ 0) :
    ∃ π : Equiv.Perm (Fin P.numStrands), (∀ p, blk (π p) = blk p) ∧
      ∀ p, Y.strandSeq p = Z.strandSeq (π p) := by
  by_contra he
  rw [blockHom_eq_span_conormalMorph θ hblk] at hx
  refine h0 ((Submodule.mem_bot S).1 (Submodule.span_le.2 ?_ hx))
  rintro _ ⟨ds, b, hb, -⟩
  exact absurd (exists_perm_strandSeq_eq_of_mem_blockIndexSet hb) he

end Strands

end KLRW
