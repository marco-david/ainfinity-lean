/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Insertion

/-! # Straightening on trees of strands

This file computes with straightened linear combinations of diagrams in a compact form, a tree by
the strands of the source, instead of a list of words as in `KLRW/Straightening/Insertion.lean`.

## The form of a linear combination

A diagram in normal form is given by two numbers for each strand of the source: its dots, and the
place to which it runs. In time order, the strand `n` starts at the place `n`, to the right of the
strands `0, ..., n - 1`, which have made their crossings already. It gets its dots and then runs
to the left, up to the place `m ≤ n`, by the crossings `n - 1, ..., m`.

A `StrandTree S (n + 1)` is a list of *branches*: the place and the dots of the last strand `n`,
and a tree for the diagrams of the other `n` strands. A `StrandTree S 0` is a coefficient. The
diagrams that agree on the last strands share this part of the tree. This saves work, and equal
diagrams meet at the same coefficient without a search.

## The algorithm

`insertCross` and `insertDot` put a crossing or a dot after all diagrams of a tree. The generator
meets the last strand first. It moves past its crossings by a braid relation, or past its dots, and
goes on to the tree of the other strands, or it ends at the last strand. The correction terms of the
relations put more crossings on the tree of the other strands. So the recursion is structural in
the number of strands. No bound for the number of crossings is needed, in contrast to
`insertGen`.

The relations depend on the labels of the strands. All diagrams of a tree have the same labels at
the same places. So the rule for a generator is looked up only once for all diagrams. To compare
labels fast, they are numbered by *colors* (`StrandRules.color`).

## Main definitions

* `StrandTree S n`: a linear combination of straightened diagrams with `n` strands.
* `StrandRules`: the constants of the relations, for the strands of one state;
  `StrandRules.ofState R st` are those for the state `st`.
* `StrandTree.insertCross`, `StrandTree.insertDot`, `StrandTree.insertWord`: a crossing, a dot or a
  word after the diagrams of a tree.

`KLRW/Straightening/StrandTreeSoundness.lean` and `KLRW/Straightening/StrandTreeRelations.lean`
prove that this multiplies the value in the KLRW algebra by the generator or the word. It is not
proved that the results are in normal form.

## Implementation notes

The functions of the section `Step` do the work at the last strand. They get the functions for the
other strands as arguments, and are specialized to them in the compiled code. The attribute
`nospecialize` makes this work: a definition with arguments like `[Add S]` is otherwise compiled as
a template, and calls in its body are not specialized.
-/

@[expose] public section

namespace KLRW.Straightening

/-! ## Branches -/

/-- A list of branches: each has the place and the dots of a strand, and data of the type `α` for
the other strands. The functions below keep the branches sorted by place and dots, which makes
`merge` fast. Soundness does not need the order. -/
inductive Branches (α : Type*) where
  /-- No branch. -/
  | nil
  /-- The branch `(place, dots, x)`, followed by further branches. -/
  | cons (place dots : ℕ) (x : α) (rest : Branches α)

namespace Branches

variable {α β : Type*}

/-- The number of branches. -/
def length : Branches α → ℕ
  | nil => 0
  | cons _ _ _ r => r.length + 1

/-- Combine all branches with `f`, from the last one to the first one. -/
@[specialize] def foldr (f : ℕ → ℕ → α → β → β) (b : β) : Branches α → β
  | nil => b
  | cons m d x r => f m d x (foldr f b r)

/-- The sum of two lists of branches. Branches with the same place and dots are added with `add`,
and left out if the sum satisfies `isZero`. -/
@[specialize] def merge (add : α → α → α) (isZero : α → Bool) :
    Branches α → Branches α → Branches α
  | nil, y => y
  | cons m d a x, nil => cons m d a x
  | cons m d a x, cons m' d' a' y =>
    if m = m' ∧ d = d' then
      let b := add a a'
      if isZero b then merge add isZero x y else cons m d b (merge add isZero x y)
    else if m < m' ∨ m = m' ∧ d < d' then
      cons m d a (merge add isZero x (cons m' d' a' y))
    else cons m' d' a' (merge add isZero (cons m d a x) y)
termination_by x y => x.length + y.length
decreasing_by all_goals simp only [length]; omega

end Branches

/-! ## The constants of the relations -/

variable {S V : Type*} {numRed : ℕ}

/-- A polynomial in the dots of two strands: the term `(c, e, e')` stands for `c` times `e` dots on
the left strand and `e'` dots on the right strand. -/
abbrev DotPoly (S : Type*) := List (S × ℕ × ℕ)

/-- The constants for a crossing of two strands `a`, `b`, where `a` comes from the left. -/
structure CrossRule (S : Type*) where
  /-- The correction of the braid relation of the strands `a`, `b`, `a`, in the dots of the two
  outer strands. For three strands `a`, `b`, `c` with other labels there is no correction. -/
  braid : DotPoly S
  /-- The value of the bigon, in which `b`, `a` cross and then `a`, `b` cross back. -/
  bigon : DotPoly S

/-- The constants for a dot on a strand `a` that moves past a crossing with a strand of the same
label. -/
structure DotRule (S : Type*) where
  /-- The correction, if the dot is on the left strand after the crossing. -/
  left : S
  /-- The correction, if the dot is on the right strand after the crossing. -/
  right : S

/-- The constants of the relations for the strands of a state. The labels of the strands are
numbered by colors. -/
structure StrandRules (S : Type*) where
  /-- The colors of the strands of the state. -/
  color : Array ℕ
  /-- The rules for a crossing, by the colors of its two strands. -/
  cross : Array (Array (CrossRule S))
  /-- The rules for a dot, by the color of its strand. -/
  dot : Array (DotRule S)

namespace InsertRules

variable [DecidableEq V] (R : InsertRules S V numRed)

/-- The constants for a crossing of the strands `a` and `b`, where `a` comes from the left. -/
def crossRule [One S] : (a b : StrandData V numRed) → CrossRule S
  | .black i, .black j =>
    if i = j then ⟨[], []⟩
    else if R.adj i j then ⟨[(R.braid i j, 0, 0)], [(R.bigon j i, 1, 0), (R.bigon i j, 0, 1)]⟩
    else ⟨[], [(1, 0, 0)]⟩
  | .black i, .red m =>
    ⟨(List.range (R.redDots m i)).map fun e => (R.braidRed m i, e, R.redDots m i - 1 - e),
      [(R.bigonRed m i, 0, R.redDots m i)]⟩
  | .red m, .black i => ⟨[], [(R.bigonRed m i, R.redDots m i, 0)]⟩
  | .red _, .red _ => ⟨[], []⟩

/-- The constants for a dot on the strand `a`. There is none on a red strand. -/
def dotRule [Zero S] : (a : StrandData V numRed) → DotRule S
  | .black i => ⟨R.dotLeft i, R.dotRight i⟩
  | .red _ => ⟨0, 0⟩

end InsertRules

namespace StrandRules

/-- The constants `R` of the relations for the strands of the state `st`. The color of a strand is
the position of its label in the list of the different labels. -/
def ofState [Zero S] [One S] [DecidableEq V] (R : InsertRules S V numRed)
    (st : List (StrandData V numRed)) : StrandRules S :=
  let labels := st.dedup
  { color := (st.map fun a => labels.idxOf a).toArray
    cross := (labels.map fun a => (labels.map fun b => R.crossRule a b).toArray).toArray
    dot := (labels.map R.dotRule).toArray }

/-- The color of the strand `p` of the state. -/
@[inline] def colorAt (R : StrandRules S) (p : ℕ) : ℕ := R.color.getD p 0

/-- The rule for a crossing of strands with the colors `a` and `b`. -/
def crossAt (R : StrandRules S) (a b : ℕ) : CrossRule S :=
  (R.cross.getD a #[]).getD b ⟨[], []⟩

/-- The rule for a dot on a strand with the color `a`. -/
def dotAt [Zero S] (R : StrandRules S) (a : ℕ) : DotRule S := R.dot.getD a ⟨0, 0⟩

end StrandRules

/-! ## Trees -/

/-- A linear combination of straightened diagrams with `n` strands: a coefficient for `n = 0`, and
the branches for the place and the dots of the last strand otherwise. -/
def StrandTree (S : Type*) : ℕ → Type _
  | 0 => S
  | n + 1 => Branches (StrandTree S n)

namespace StrandTree

variable [Zero S] [One S] [Add S] [Mul S] [DecidableEq S]

/-- Whether the tree is the coefficient `0` or has no branches. -/
@[nospecialize] def isZero : (n : ℕ) → StrandTree S n → Bool
  | 0, (c : S) => decide (c = 0)
  | _ + 1, .nil => true
  | _ + 1, .cons .. => false

/-- The sum without diagrams. -/
def zero (S : Type*) [Zero S] : (n : ℕ) → StrandTree S n
  | 0 => (0 : S)
  | _ + 1 => Branches.nil

/-- Put a branch in front of `r`, unless its tree `x` is zero. -/
@[inline] def addBranch {n : ℕ} (m d : ℕ) (x : StrandTree S n) (r : StrandTree S (n + 1)) :
    StrandTree S (n + 1) :=
  if isZero n x then r else Branches.cons m d x r

/-- The diagram without dots and crossings. -/
def one (S : Type*) [Zero S] [One S] [DecidableEq S] : (n : ℕ) → StrandTree S n
  | 0 => (1 : S)
  | n + 1 => addBranch n 0 (one S n) Branches.nil

/-- The sum of two trees. -/
@[nospecialize] def add : (n : ℕ) → StrandTree S n → StrandTree S n → StrandTree S n
  | 0, (c : S), (d : S) => (c + d : S)
  | n + 1, x, y => Branches.merge (add n) (isZero n) x y

/-- The product of all coefficients with `c`. -/
@[nospecialize] def mulCoeff (c : S) : (n : ℕ) → StrandTree S n → StrandTree S n
  | 0, (d : S) => (c * d : S)
  | n + 1, x => Branches.foldr (fun m d y r => addBranch m d (mulCoeff c n y) r) Branches.nil x

/-- The product of the tree with `c`, which costs nothing for `c = 1`. -/
@[inline] def smul (c : S) (n : ℕ) (x : StrandTree S n) : StrandTree S n :=
  if c = 1 then x else mulCoeff c n x

/-- The color of the strand at the place `p` after the first diagram of the tree. -/
def colorAt (R : StrandRules S) : (n : ℕ) → StrandTree S n → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, .nil, _ => 0
  | n + 1, .cons m _ x _, p =>
    if p < m then colorAt R n x p else if p = m then R.colorAt n else colorAt R n x (p - 1)

/-! ## Inserting a generator -/

variable (R : StrandRules S)

section Step

variable {n : ℕ} (cross : (a b k : ℕ) → StrandTree S n → StrandTree S n)
variable (dot : (a p : ℕ) → StrandTree S n → StrandTree S n)

/-- Let the strand at the place `m + c` run to the place `m`, where `cross` inserts a crossing. -/
@[specialize] def carry (m : ℕ) : (c : ℕ) → StrandTree S n → StrandTree S n
  | 0, x => x
  | c + 1, x => carry m c
      (cross (colorAt R n x (m + c)) (colorAt R n x (m + c + 1)) (m + c) x)

/-- Add the corrections for a dot on the strand `n`, which has the color `a`, that moves past the
crossings `m, ..., m + c - 1` of the branch `(m, d, x)`. If the crossing `j` is removed, then the
strand `n` runs to the place `j + 1` only, and the strand at the place `j` runs to the place `m`. -/
@[specialize] def addDotCorrections (a m d : ℕ) (x : StrandTree S n) :
    (c : ℕ) → StrandTree S (n + 1) → StrandTree S (n + 1)
  | 0, r => r
  | c + 1, r => addDotCorrections a m d x c <| if colorAt R n x (m + c) = a then
      add (n + 1) (addBranch (m + c + 1) d
        (carry R cross m c (smul (R.dotAt a).left n x)) .nil) r
      else r

/-- Insert a dot at the place `p` of a strand with the color `a` after diagrams with `n + 1`
strands, where `cross` and `dot` insert generators after diagrams with `n` strands. -/
@[specialize] def dotStep (a p : ℕ) (x : StrandTree S (n + 1)) : StrandTree S (n + 1) :=
  Branches.foldr (fun m d y r =>
    if p < m then addBranch m d (dot a p y) r
    else if p = m then Branches.cons m (d + 1) y (addDotCorrections R cross a m d y (n - m) r)
    else addBranch m d (dot a (p - 1) y) <| if R.colorAt n = a then
        add (n + 1) (addBranch p d
          (carry R cross m (p - 1 - m) (smul (R.dotAt a).right n y)) .nil) r
      else r) Branches.nil x

/-- Add the terms of a bigon or of the corrections of a braid relation. For each term `(c, e, e')`
of `ts`, there are `e` dots at the place `p` after `x`, whose strand then runs to the place `m`. The
strand `n` has `d` dots and runs to the place `j`, where it gets `e'` more dots. -/
@[specialize] def addProducts (j d p m : ℕ) (x : StrandTree S n) (ts : DotPoly S)
    (r : StrandTree S (n + 1)) : StrandTree S (n + 1) :=
  ts.foldl (fun r t => add (n + 1)
    (Nat.repeat (dotStep R cross dot (R.colorAt n) j) t.2.2 (addBranch j d
      (carry R cross m (p - m)
        (Nat.repeat (dot (colorAt R n x p) p) t.2.1 (smul t.1 n x))) .nil)) r) r

/-- Insert the crossing `k` of two strands with the colors `a` and `b` after diagrams with `n + 1`
strands, where `cross` and `dot` insert generators after diagrams with `n` strands. -/
@[specialize] def crossStep (a b k : ℕ) (x : StrandTree S (n + 1)) : StrandTree S (n + 1) :=
  Branches.foldr (fun m d y r =>
    if k + 1 < m then addBranch m d (cross a b k y) r
    else if k + 1 = m then Branches.cons k d y r
    else if k = m then addProducts R cross dot (k + 1) d k k y (R.crossAt a b).bigon r
    else addBranch m d (cross a b (k - 1) y) <| if R.colorAt n = a then
        addProducts R cross dot (k + 1) d (k - 1) m y (R.crossAt a b).braid r
      else r) Branches.nil x

end Step

mutual

/-- Insert a dot at the place `p` after all diagrams of a tree, where `a` is the color of the strand
at this place. -/
@[nospecialize] def insertDot : (n : ℕ) → (a p : ℕ) → StrandTree S n → StrandTree S n
  | 0, _, _, x => x
  | n + 1, a, p, x => dotStep R (insertCross n) (insertDot n) a p x
termination_by structural n => n

/-- Insert the crossing `k` after all diagrams of a tree, where `a` and `b` are the colors of the
strands at the places `k` and `k + 1`. -/
@[nospecialize] def insertCross : (n : ℕ) → (a b k : ℕ) → StrandTree S n → StrandTree S n
  | 0, _, _, _, x => x
  | n + 1, a, b, k, x => crossStep R (insertCross n) (insertDot n) a b k x
termination_by structural n => n

end

/-! ## Inserting a word -/

/-- The colors at the places after the word `gens`, from the colors `L` before it. -/
def placeColors (gens : List RawGen) (L : Array ℕ) : Array ℕ :=
  gens.foldr (fun g L => match g with
    | .dot _ => L
    | .cross k => L.swapIfInBounds k (k + 1)) L

/-- Insert the word `gens` after all diagrams of the tree `x`, which have the colors `L` at the
places. The result has the colors after the word in the first component. -/
@[nospecialize] def insertWord (n : ℕ) (gens : List RawGen) (L : Array ℕ) (x : StrandTree S n) :
    Array ℕ × StrandTree S n :=
  gens.foldr (fun g y => match g with
    | .dot p => (y.1, if p < n then insertDot R n (y.1.getD p 0) p y.2 else zero S n)
    | .cross k => (y.1.swapIfInBounds k (k + 1), if k + 1 < n then
        insertCross R n (y.1.getD k 0) (y.1.getD (k + 1) 0) k y.2 else zero S n))
    (L, x)

end StrandTree

end KLRW.Straightening
