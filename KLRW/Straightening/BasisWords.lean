/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.RawWord

/-! # Normal words on raw states

The basis theorem (`KLRW.normalBasis`) indexes a basis of the morphisms between two objects by
normal words of crossings. This file lists these words for raw states, by computable functions
that the kernel can evaluate. Words are lists of crossing positions in the list order of
`KLRW.strandGenSeq` (head applied last).

## Main definitions

* `normalWordsNat m`: all normal words on the first `m` strands (`KLRW.IsNormalWord`), one for
  each permutation of `m` strands.
* `isNormalWordNat m w`: whether `w` is one of them.
* `isCrossableRaw st w`: whether the word `w`, run from the state `st`, never crosses two red
  strands.
* `basisWords X Y`: the normal words that take the state `X` to the state `Y` without crossing
  two red strands. `isBasisWord X Y w` tests membership.

`KLRW/Basis/Enumeration.lean` proves that these agree with `KLRW.IsNormalWord`,
`KLRW.KLRWObject.IsCrossable` and `KLRW.normalIndexSet`.
-/

@[expose] public section

namespace KLRW.Straightening

/-- All normal words on the first `m` strands: a normal word on the first `m` strands, followed
by a cycle word `[j, j + 1, …, m - 1]` with `j ≤ m`, which moves the strand at position `m` to
position `j`. -/
def normalWordsNat : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range (m + 1)).flatMap fun j =>
      (normalWordsNat m).map fun v => List.range' j (m - j) ++ v

/-- Whether `w` is a normal word on the first `m` strands. -/
def isNormalWordNat : ℕ → List ℕ → Bool
  | 0, w => w.isEmpty
  | m + 1, w => (List.range (m + 1)).any fun j =>
      (List.range' j (m - j)).isPrefixOf w && isNormalWordNat m (w.drop (m - j))

variable {V : Type*} {numRed : ℕ}

/-- Whether the crossing word `w` (head applied last), run from the state `st`, never crosses
two red strands. -/
def isCrossableRaw (st : List (StrandData V numRed)) : List ℕ → Bool
  | [] => true
  | k :: w =>
    let st' := endState st (w.map .cross)
    isCrossableRaw st w && !(isRedAt st' k && isRedAt st' (k + 1))

variable [DecidableEq V]

/-- Whether `w` is a normal word that takes the state `X` to the state `Y` without crossing two
red strands. -/
def isBasisWord (X Y : List (StrandData V numRed)) (w : List ℕ) : Bool :=
  isNormalWordNat X.length w && isCrossableRaw X w && endState X (w.map .cross) = Y

/-- The normal words that take the state `X` to the state `Y` without crossing two red strands:
the crossing words of the basis of the morphisms from `X` to `Y`. -/
def basisWords (X Y : List (StrandData V numRed)) : List (List ℕ) :=
  (normalWordsNat X.length).filter fun w =>
    isCrossableRaw X w && endState X (w.map .cross) = Y

end KLRW.Straightening
