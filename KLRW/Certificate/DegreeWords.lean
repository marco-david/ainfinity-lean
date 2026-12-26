/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Koszul

/-! # The words of the basis of a given degree

The morphisms between two states have the basis `KLRW.Straightening.normalFormBasis`: the words of
`basisWords` after dots on the black strands. This file lists its elements of a given degree. The
list is complete by `KLRW.Certificate.normalFormGens_mem_degreeWords`
(`KLRW/Certificate/DegreeWordsCompleteness.lean`).

## Main definitions

* `dotLists ps k`: the monomials of degree `k` in the dots at the positions `ps`.
* `degreeWords P X Y d`: the words of degree `d` of the basis of the morphisms from `X` to `Y`.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-- The lists that repeat each entry of `ps` some number of times, in the order of `ps`, and have
length `k`. For the black positions of a state, in decreasing order, these are the monomials of
degree `k` in the dots. -/
def dotLists : List ℕ → ℕ → List (List ℕ)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | p :: ps, k => (List.range (k + 1)).flatMap fun j =>
      (dotLists ps (k - j)).map (List.replicate j p ++ ·)

/-- The words of degree `d` of the basis `KLRW.Straightening.normalFormBasis` of the morphisms
from the state `X` to the state `Y`: the crossings of a word of `basisWords X Y`, after dots on
the black strands of `X`. A dot has degree `2`, so the degree fixes the number of dots. -/
def degreeWords [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (P : KLRWStructure Γ numRed) (X Y : List (StrandData V numRed)) (d : ℤ) :
    List (List RawGen) :=
  (basisWords X Y).flatMap fun u =>
    let r := d - gensDegree P X (u.map .cross)
    if 0 ≤ r ∧ r % 2 = 0 then
      (dotLists (blackPositions X).reverse (r / 2).toNat).map fun ds => u.map .cross ++ ds.map .dot
    else []

end KLRW.Certificate
