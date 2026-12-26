/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.List
public import KLRW.KLRWAlgebra
public import KLRW.Straightening.RawWord

/-! # Local rewriting rules of the KLRW algebra

Each `LocalRule` is the image of exactly one constructor of `KLRWImplicitConRel` or
`KLRWExplicitConRel` (it has the same name, in `lowerCamelCase`), read as a rewriting rule: a
short sub-word, applied at a given local state, is replaced by a linear combination of words.
`LocalRule.rhs` computes the replacement, with the coefficients and side conditions taken from
the parameters `θ` and the structure `P`, and returns `none` when the side conditions fail.

`applyAt` applies a rule inside a word `pre ++ sub ++ post` (list order: `post` is applied first),
at the state that `post` reaches from the source. It also checks that every replacement word ends
where `sub` does; the value of the word does not depend on this check (`applyAt_sound`), only the
preservation of its target does.

The lemmas on `applyAt` are `exists_of_applyAt_eq_some`, which says what a successful step found,
its converse `applyAt_append_append_eq_some`, and `src_target?_of_mem_applyAt`.

All words are in the list order of `KLRW.strandGenSeq` (the head is applied last); see
`KLRW.Straightening.RawWord`.

## Soundness

`KLRW/Straightening/RuleSoundness.lean` proves that every rule is an instance of the relation it is
named after (`LocalRule.exists_wordRule`), and `KLRW/Straightening/Soundness.lean` that `applyAt`
preserves the value of a word in `KLRWAlg θ P` (`applyAt_sound`), for the interpretation
`RawWord.interp` of `KLRW/Straightening/Interpretation.lean`.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-- The local rules. Each is named after the relation constructor it comes from, and rewrites a
sub-word (in list order, head applied last); `k` is a crossing position. -/
inductive LocalRule where
  /-- `[dot p]` → `0` if strand `p` is red (`KLRWImplicitConRel.dot_on_red`). -/
  | dotOnRed
  /-- `[cross k]` → `0` if both strands are red (`KLRWImplicitConRel.cross_two_red`). -/
  | crossTwoRed
  /-- `[dot q, dot p]` → `[dot p, dot q]` (`KLRWImplicitConRel.dot_dot_comm`). -/
  | dotDotComm
  /-- `[cross l, cross k]` → `[cross k, cross l]` if `|k - l| ≥ 2`
  (`KLRWImplicitConRel.cross_cross_comm`). -/
  | crossCrossComm
  /-- `[dot p, cross k]` → `[cross k, dot p]` if `p ∉ {k, k + 1}`
  (`KLRWImplicitConRel.cross_dot_far_comm`). -/
  | crossDotFarComm
  /-- `[dot k, cross k]` → `[cross k, dot (k + 1)]` unless the strands are black with the same
  label (`KLRWImplicitConRel.dot_slide_left`). -/
  | dotSlideLeft
  /-- `[dot (k + 1), cross k]` → `[cross k, dot k]` unless the strands are black with the same
  label (`KLRWImplicitConRel.dot_slide_right`). -/
  | dotSlideRight
  /-- `[dot k, cross k]` → `[cross k, dot (k + 1)] + r_i []` if both strands are black `i`
  (`KLRWExplicitConRel.dot_cross_left`). -/
  | dotCrossLeft
  /-- `[dot (k + 1), cross k]` → `[cross k, dot k] - r_i []` if both strands are black `i`
  (`KLRWExplicitConRel.dot_cross_right`). -/
  | dotCrossRight
  /-- `[cross k, cross k]` → `[]` for black strands with distinct, non-adjacent labels
  (`KLRWImplicitConRel.bigon_far`). -/
  | bigonFar
  /-- `[cross k, cross k]` → `0` for black strands with the same label
  (`KLRWExplicitConRel.bigon_same`). -/
  | bigonSame
  /-- `[cross k, cross k]` → `t_ij [dot k] + t_ji [dot (k + 1)]` for black strands with adjacent
  labels (`KLRWExplicitConRel.bigon_adjacent`). -/
  | bigonAdjacent
  /-- `[cross k, cross k]` → `u_i^n [dot (k + 1)]^n` for a red strand `m` on the left of a black
  strand `i`, with `n = P.redStrands m i` (`KLRWExplicitConRel.bigon_red_left`). -/
  | bigonRedLeft
  /-- `[cross k, cross k]` → `u_i^n [dot k]^n` for a red strand `m` on the right of a black
  strand `i`, with `n = P.redStrands m i` (`KLRWExplicitConRel.bigon_red_right`). -/
  | bigonRedRight
  /-- `[cross (k + 1), cross k, cross (k + 1)]` → `[cross k, cross (k + 1), cross k]` if the braid
  has no correction, see `braidHasCorrection` (`KLRWImplicitConRel.braid`). -/
  | braid
  /-- The move of `braid`, minus `r_i t_ij []`, for black strands `i`, `j`, `i` with `i` and `j`
  adjacent (`KLRWExplicitConRel.braid_adjacent`). -/
  | braidAdjacent
  /-- The move of `braid`, minus `r_i u_i^n Σ_{a < n} [dot k]^a [dot (k + 2)]^(n - 1 - a)`, for
  strands black `i`, red `m`, black `i`, with `n = P.redStrands m i`
  (`KLRWExplicitConRel.braid_red`). -/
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

/-! ## Words produced by `applyAt` -/

section ApplyAt

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed)

/-- What a successful `applyAt` found: the states at the ends of the sub-word, and the right-hand
side of the rule, whose words run between them. -/
lemma exists_of_applyAt_eq_some {rule : LocalRule} {pos len : ℕ} {w : RawWord V numRed}
    {x : RawElt S V numRed} (h : applyAt θ P rule pos len w = some x) :
    ∃ st tgt rhs, runGens w.src (w.gens.drop (pos + len)) = some st ∧
      runGens st ((w.gens.drop pos).take len) = some tgt ∧
      rule.rhs θ P st ((w.gens.drop pos).take len) = some rhs ∧
      (∀ e ∈ rhs, runGens st e.2 = some tgt) ∧
      x = rhs.map fun e => (e.1, ⟨w.src, w.gens.take pos ++ e.2 ++ w.gens.drop (pos + len)⟩) := by
  simp only [applyAt] at h
  split at h
  · simp at h
  rename_i st hpost
  split at h
  · rename_i tgt rhs hsub hrhs
    split_ifs at h with hall
    cases h
    exact ⟨st, tgt, rhs, hpost, hsub, hrhs, by simpa using hall, rfl⟩
  · simp at h

/-- `applyAt` on a word `pre ++ sub ++ post` at the sub-word `sub`: it succeeds when `post` runs,
`sub` runs after it, the rule applies, and its replacement words end where `sub` does. -/
lemma applyAt_append_append_eq_some {rule : LocalRule} {src st tgt : List (StrandData V numRed)}
    {pre sub post : List RawGen} {rhs : List (S × List RawGen)}
    (hpost : runGens src post = some st) (hsub : runGens st sub = some tgt)
    (hrhs : rule.rhs θ P st sub = some rhs) (hrun : ∀ e ∈ rhs, runGens st e.2 = some tgt) :
    applyAt θ P rule pre.length sub.length ⟨src, pre ++ sub ++ post⟩ =
      some (rhs.map fun e => (e.1, ⟨src, pre ++ e.2 ++ post⟩)) := by
  have h₁ : (pre ++ sub ++ post).drop (pre.length + sub.length) = post := by
    rw [List.append_assoc, ← List.drop_drop, List.drop_left, List.drop_left]
  simp only [applyAt, List.append_assoc, List.take_left, List.drop_left, List.take_left] at h₁ ⊢
  simp only [h₁, hpost, hsub, hrhs, List.all_eq_true, decide_eq_true_eq]
  exact ite_eq_left hrun

/-- **`applyAt` preserves the source and the target.** The words it produces start and end
where the word it is applied to does: this is its run-time check. -/
lemma src_target?_of_mem_applyAt {rule : LocalRule} {pos len : ℕ} {w : RawWord V numRed}
    {x : RawElt S V numRed} (h : applyAt θ P rule pos len w = some x) :
    ∀ u ∈ x, u.2.src = w.src ∧ u.2.target? = w.target? := by
  obtain ⟨st, tgt, rhs, hpost, hsub, -, hrun, rfl⟩ := exists_of_applyAt_eq_some θ P h
  intro u hu
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
  refine ⟨rfl, ?_⟩
  conv_rhs => rw [RawWord.target?, ← List.take_append_take_drop_append_drop w.gens pos len]
  simp only [RawWord.target?, runGens_append, hpost, Option.bind_some, hrun e he, hsub]

end ApplyAt

end KLRW.Straightening
