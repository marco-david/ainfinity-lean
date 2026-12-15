/-
Copyright (c) 2026 Lillian Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lillian Liu, Marco David
-/
module

public import KLRW.KLRWAlgebra
public import KLRW.Straightening.RawWord

/-! # Local rewriting rules of the KLRW algebra

Each `LocalRule` is the image of exactly one constructor of `KLRWImplicitConRel` or
`KLRWExplicitConRel` (it has the same name, in `lowerCamelCase`), read as a rewriting rule: a
short sub-word, applied at a given local state, is replaced by a linear combination of words.
`LocalRule.rhs` computes the replacement, with the coefficients and side conditions taken from
the parameters `θ` and the structure `P`, and returns `none` when the side conditions fail.

`applyAt` applies a rule inside a word `pre ++ sub ++ post` (list order: `post` is applied first).
It computes the local state by running `post` from the source, and checks at run time that every
replacement word starts and ends where `sub` does, so it is self-checking.

All words are in the list order of `KLRW.strandGenSeq` (the head is applied last); see
`KLRW.Straightening.RawWord`.

## Soundness (to be proved)

Interpreting a raw word `w` as `strandGenSeq S M w.gens` in `KLRWAlg θ P` (with `M` the object
of `w.src`), the intended theorem is: if `w.src` is a valid object, `w` is in range, and
`applyAt θ P rule pos len w = some rhs`, then the sum of `c • interp w'` over `(c, w') ∈ rhs`
equals `interp w`.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-- The local rules. Each is named after the relation constructor it comes from, and rewrites a
sub-word (in list order, head applied last) as follows (`k` is a crossing position):

* `dotOnRed`: `[dot p]` → `0` if strand `p` is red;
* `crossTwoRed`: `[cross k]` → `0` if both strands are red;
* `dotDotComm`: `[dot q, dot p]` → `[dot p, dot q]`;
* `crossCrossComm`: `[cross l, cross k]` → `[cross k, cross l]` if `|k - l| ≥ 2`;
* `crossDotFarComm`: `[dot p, cross k]` → `[cross k, dot p]` if `p ∉ {k, k + 1}`;
* `dotSlideLeft`: `[dot k, cross k]` → `[cross k, dot (k + 1)]` unless the strands are black
  with the same label;
* `dotSlideRight`: `[dot (k + 1), cross k]` → `[cross k, dot k]`, same condition;
* `dotCrossLeft`: `[dot k, cross k]` → `[cross k, dot (k + 1)] + r_i []` if both strands are
  black `i`;
* `dotCrossRight`: `[dot (k + 1), cross k]` → `[cross k, dot k] - r_i []`, same condition;
* `bigonFar`, `bigonSame`, `bigonAdjacent`, `bigonRedLeft`, `bigonRedRight`: `[cross k, cross k]`
  → `[]`, `0`, `t_ij [dot k] + t_ji [dot (k + 1)]`, `u_i^n [dot (k + 1)]^n`, `u_i^n [dot k]^n`;
* `braid`, `braidAdjacent`, `braidRed`: `[cross (k + 1), cross k, cross (k + 1)]` →
  `[cross k, cross (k + 1), cross k]` minus the correction (`0`, `r_i t_ij []`,
  `r_i u_i^n Σ_{a < n} [dot k]^a [dot (k + 2)]^(n - 1 - a)`). -/
inductive LocalRule where
  /-- From `KLRWImplicitConRel.dot_on_red`. -/
  | dotOnRed
  /-- From `KLRWImplicitConRel.cross_two_red`. -/
  | crossTwoRed
  /-- From `KLRWImplicitConRel.dot_dot_comm`. -/
  | dotDotComm
  /-- From `KLRWImplicitConRel.cross_cross_comm`. -/
  | crossCrossComm
  /-- From `KLRWImplicitConRel.cross_dot_far_comm`. -/
  | crossDotFarComm
  /-- From `KLRWImplicitConRel.dot_slide_left`. -/
  | dotSlideLeft
  /-- From `KLRWImplicitConRel.dot_slide_right`. -/
  | dotSlideRight
  /-- From `KLRWExplicitConRel.dot_cross_left`. -/
  | dotCrossLeft
  /-- From `KLRWExplicitConRel.dot_cross_right`. -/
  | dotCrossRight
  /-- From `KLRWImplicitConRel.bigon_far`. -/
  | bigonFar
  /-- From `KLRWExplicitConRel.bigon_same`. -/
  | bigonSame
  /-- From `KLRWExplicitConRel.bigon_adjacent`. -/
  | bigonAdjacent
  /-- From `KLRWExplicitConRel.bigon_red_left`. -/
  | bigonRedLeft
  /-- From `KLRWExplicitConRel.bigon_red_right`. -/
  | bigonRedRight
  /-- From `KLRWImplicitConRel.braid`. -/
  | braid
  /-- From `KLRWExplicitConRel.braid_adjacent`. -/
  | braidAdjacent
  /-- From `KLRWExplicitConRel.braid_red`. -/
  | braidRed
  deriving DecidableEq, Repr

section Rules

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S]

/-- Whether the braid at `k` of `st` has a correction term (`KLRWObject.BraidHasCorrection`):
its strands are black `i`, black `j`, black `i` with `i` and `j` adjacent, or black `i`, red,
black `i`. -/
def braidHasCorrection (st : List (StrandData V numRed)) (k : ℕ) : Bool :=
  match atBraid st k with
  | some (.black i, .black j, .black i') => decide (i = i' ∧ Γ.Adj i j)
  | some (.black i, .red _, .black i') => decide (i = i')
  | _ => false

/-- The replacement of the sub-word `sub`, applied at the state `st`, by the rule `rule`: a linear
combination of words, each again applied at `st`; `none` if `sub` does not have the shape of the
rule or the side conditions fail. See `LocalRule` for the list of rules. -/
def LocalRule.rhs (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) :
    LocalRule → List (StrandData V numRed) → List RawGen → Option (List (S × List RawGen))
  | .dotOnRed, st, [.dot p] => if isRedAt st p then some [] else none
  | .crossTwoRed, st, [.cross k] => if isRedAt st k && isRedAt st (k + 1) then some [] else none
  | .dotDotComm, _, [.dot q, .dot p] => some [(1, [.dot p, .dot q])]
  | .crossCrossComm, _, [.cross l, .cross k] =>
    if k + 1 < l ∨ l + 1 < k then some [(1, [.cross k, .cross l])] else none
  | .crossDotFarComm, _, [.dot p, .cross k] =>
    if p ≠ k ∧ p ≠ k + 1 then some [(1, [.cross k, .dot p])] else none
  | .dotSlideLeft, st, [.dot p, .cross k] =>
    if p = k ∧ (sameBlackAt st k).isNone then some [(1, [.cross k, .dot (k + 1)])] else none
  | .dotSlideRight, st, [.dot p, .cross k] =>
    if p = k + 1 ∧ (sameBlackAt st k).isNone then some [(1, [.cross k, .dot k])] else none
  | .dotCrossLeft, st, [.dot p, .cross k] =>
    match sameBlackAt st k with
    | some i => if p = k then some [(1, [.cross k, .dot (k + 1)]), (θ.r i, [])] else none
    | none => none
  | .dotCrossRight, st, [.dot p, .cross k] =>
    match sameBlackAt st k with
    | some i => if p = k + 1 then some [(1, [.cross k, .dot k]), (-θ.r i, [])] else none
    | none => none
  | .bigonFar, st, [.cross k, .cross k'] =>
    match atCross st k with
    | some (.black i, .black j) =>
      if k' = k ∧ i ≠ j ∧ ¬ Γ.Adj i j then some [(1, [])] else none
    | _ => none
  | .bigonSame, st, [.cross k, .cross k'] =>
    if k' = k ∧ (sameBlackAt st k).isSome then some [] else none
  | .bigonAdjacent, st, [.cross k, .cross k'] =>
    match atCross st k with
    | some (.black i, .black j) =>
      if h : k' = k ∧ Γ.Adj i j then
        some [(θ.t ⟨(i, j), h.2⟩, [.dot k]), (θ.t ⟨(j, i), h.2.symm⟩, [.dot (k + 1)])]
      else none
    | _ => none
  | .bigonRedLeft, st, [.cross k, .cross k'] =>
    match atCross st k with
    | some (.red m, .black i) =>
      if k' = k then
        some [(θ.u i ^ P.redStrands m i, List.replicate (P.redStrands m i) (.dot (k + 1)))]
      else none
    | _ => none
  | .bigonRedRight, st, [.cross k, .cross k'] =>
    match atCross st k with
    | some (.black i, .red m) =>
      if k' = k then
        some [(θ.u i ^ P.redStrands m i, List.replicate (P.redStrands m i) (.dot k))]
      else none
    | _ => none
  | .braid, st, [.cross a, .cross k, .cross b] =>
    if a = k + 1 ∧ b = k + 1 ∧ !braidHasCorrection (Γ := Γ) st k then
      some [(1, [.cross k, .cross (k + 1), .cross k])]
    else none
  | .braidAdjacent, st, [.cross a, .cross k, .cross b] =>
    match atBraid st k with
    | some (.black i, .black j, .black i') =>
      if h : a = k + 1 ∧ b = k + 1 ∧ i' = i ∧ Γ.Adj i j then
        some [(1, [.cross k, .cross (k + 1), .cross k]),
          (-(θ.r i * θ.t ⟨(i, j), h.2.2.2⟩), [])]
      else none
    | _ => none
  | .braidRed, st, [.cross a, .cross k, .cross b] =>
    match atBraid st k with
    | some (.black i, .red m, .black i') =>
      if a = k + 1 ∧ b = k + 1 ∧ i' = i then
        some ((1, [.cross k, .cross (k + 1), .cross k]) ::
          (List.range (P.redStrands m i)).map fun e =>
            (-(θ.r i * θ.u i ^ P.redStrands m i),
              List.replicate e (.dot k) ++
                List.replicate (P.redStrands m i - 1 - e) (.dot (k + 2))))
      else none
    | _ => none
  | _, _, _ => none

/-- Apply the rule `rule` to the sub-word of `w.gens` of length `len` starting at index `pos`
(list order). Writing `w.gens = pre ++ sub ++ post`, the local state is obtained by running `post`
from `w.src`; each replacement word `ws` of `sub` gives the word `pre ++ ws ++ post`, with the
coefficient of `ws`. Returns `none` if `post` or `sub` uses an out-of-range position, if the rule
does not apply, or if some replacement word does not start and end where `sub` does (a run-time
check). -/
def applyAt (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (rule : LocalRule) (pos len : ℕ)
    (w : RawWord V numRed) : Option (RawElt S V numRed) :=
  let pre := w.gens.take pos
  let sub := (w.gens.drop pos).take len
  let post := w.gens.drop (pos + len)
  match runGens w.src post with
  | none => none
  | some st =>
    match runGens st sub, rule.rhs θ P st sub with
    | some tgt, some rhs =>
      if rhs.all fun t => runGens st t.2 = some tgt then
        some (rhs.map fun t => (t.1, ⟨w.src, pre ++ t.2 ++ post⟩))
      else none
    | _, _ => none

end Rules

end KLRW.Straightening
