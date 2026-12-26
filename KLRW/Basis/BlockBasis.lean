/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockFactor
public import KLRW.Basis.ReducedBasis

/-! # The block form of the reflected basis

Let the positions of an object `Y` be cut into consecutive blocks, given by a monotone function
`blk`. The morphisms from `Y` to `X` have a basis of diagrams with the dots at `Y`, then a word
`b` that only crosses strands inside the blocks of `Y`, then a shuffle `s` that brings the
strands into their positions in `X` without changing the order of the strands of a block. For the
index `(a, v)`, `b` and `s` are the normal words of the block factor and the shuffle factor of the
permutation of `v` (`KLRW.blockFactor`, `KLRW.shuffleFactor`).

## Main definitions

* `KLRW.blockBasis θ X Y hblk`: this basis of `klrwHom θ Y X`, an instance of
  `KLRW.coreducedBasis`.

## Main results

* `KLRW.coe_blockBasis`: the elements of `blockBasis` are the diagrams
  `conormalMorph θ Y ds (b ++ s)`.
* `KLRW.blk_adjLeft_eq_of_mem_normalWord_blockFactor` (in `BlockFactor.lean`): the crossings of
  `b` are inside the blocks.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}
variable {α : Type*} [PartialOrder α] {blk : Fin P.numStrands → α}

variable (X Y : KLRWObject P) (hblk : Monotone blk)

/-- **The block form of the reflected basis.** For a decomposition of the positions of `Y` into
consecutive blocks, the basis of the morphisms from `Y` to `X` whose element with the index
`(a, v)` is $ψ_{\bar s} ψ_{\bar b}\, y^a e_Y$: the dots at `Y`, then the crossings of `b`, inside
the blocks, then those of `s`. Here `b` and `s` are the normal words of the block factor and the
shuffle factor of the permutation of `v`. -/
noncomputable def blockBasis : Module.Basis (normalIndexSet X Y) S (klrwHom θ Y X) :=
  coreducedBasis θ X Y (fun i => normalWord (blockFactor hblk (wordPerm i.1.2)) ++
      normalWord (shuffleFactor hblk (wordPerm i.1.2)))
    (fun _ => isReducedWord_normalWord_blockFactor_append hblk _)
    (fun _ => wordPerm_normalWord_blockFactor_append hblk _)

/-- The elements of `blockBasis` are the diagrams `conormalMorph θ Y ds (b ++ s)`, with `b` and
`s` the normal words of the block factor and the shuffle factor of the permutation of `v`, for
every list of dots `ds` with `a p` dots at each position `p`. -/
lemma coe_blockBasis (i : normalIndexSet X Y) {ds : List (Fin P.numStrands)}
    (hds : ∀ p, ds.count p = i.1.1 p) :
    (blockBasis θ X Y hblk i : KLRWAlg θ P) = conormalMorph θ Y ds
      (normalWord (blockFactor hblk (wordPerm i.1.2)) ++
        normalWord (shuffleFactor hblk (wordPerm i.1.2))) :=
  coe_coreducedBasis θ X Y _ _ _ i hds

end KLRW
