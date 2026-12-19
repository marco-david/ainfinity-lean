/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.LocalRule

/-! # Straightening raw elements of the KLRW algebra

`normalize` rewrites a raw element towards a normal form with the local rules of
`KLRW.Straightening.LocalRule`, and `RawElt.isZero` tests whether all coefficients vanish.

## Planner

The planner `plan` decides which rules to apply where. It needs no proof: every rewriting step
goes through `applyAt`, which checks the side conditions itself, so a wrong plan only makes
`normalize` fail to reach a normal form, never makes it unsound. The planner works in *time
order* (the reverse of the list order of `RawWord.gens`, so the first generator is applied
first) and converts its positions back to list order. Normal form (time order): all dots first,
sorted by position, then a crossing word that is reduced for the rewriting system

* `k k` → bigon;
* `a b` → `b a` when `a > b + 1`;
* `(i+1) i (i-1) … m (i+1)` → move the last letter left past `m, …, i-1` (distant
  crossings commute), then one braid move `(i+1) i (i+1)` → `i (i+1) i`.

Before that, dots on red strands and crossings of two red strands are removed, and dots that are
applied after a crossing are moved to before it.

The planner runs once for every rewriting step, so it avoids following the state through the
word: the patterns are found on the generators alone, the search for red strands follows only
their positions, and the state at a pattern is computed when a rule depends on it.

## Normalization

`normalize fuel x` processes a work list of terms. A term with coefficient `0` is dropped; a term
in normal form is added to the result, collecting like terms; otherwise the steps of the plan are
applied one after the other to the main term (`applySteps`), and the resulting terms (main term
first, then the corrections) go back to the work list. If a step fails, the term is added to the
result unchanged; if the fuel runs out, the remaining work list is appended to the result. Both
cases keep the value of the element, and make `RawElt.isZero` fail unless the coefficients
vanish anyway.

## Soundness

`KLRW/Straightening/Soundness.lean` proves that normalization preserves the value of a raw element
in `KLRWAlg θ P` (`interp_normalize`), whatever the planner does, and hence that an element which
straightens to zero is zero (`interp_eq_zero_of_isZero_normalize`).
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} {numRed : ℕ}

/-! ## The planner -/

section Planner

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The positions of the red strands of a state whose first strand has the position `j`. -/
def redPositions (j : ℕ) : List (StrandData V numRed) → List ℕ
  | [] => []
  | .red _ :: st => j :: redPositions (j + 1) st
  | .black _ :: st => redPositions (j + 1) st

/-- The first dot on a red strand or crossing of two red strands, with its time index and the
rule that removes it. `ops` is in time order and `j` is the time index of its head. Of the state
before `ops` only the number `n` of strands and the positions `reds` of the red strands are
given: a crossing moves a red strand, and the other strands do not matter here. -/
def findRed (n : ℕ) (reds : List ℕ) (j : ℕ) : List RawGen → Option (ℕ × LocalRule)
  | [] => none
  | .dot p :: ops => if reds.contains p then some (j, .dotOnRed) else findRed n reds (j + 1) ops
  | .cross k :: ops =>
    match reds.contains k, reds.contains (k + 1) with
    | true, true => some (j, .crossTwoRed)
    | true, false =>
      let reds' := if k + 1 < n then reds.map fun r => if r = k then k + 1 else r else reds
      findRed n reds' (j + 1) ops
    | false, true => findRed n (reds.map fun r => if r = k + 1 then k else r) (j + 1) ops
    | false, false => findRed n reds (j + 1) ops

/-- The rule that moves a dot on strand `p`, applied after the crossing `k` at the state `st`, to
before the crossing. -/
def dotBackRule (st : List (StrandData V numRed)) (k p : ℕ) : LocalRule :=
  if p ≠ k ∧ p ≠ k + 1 then .crossDotFarComm
  else if p = k then
    if (sameBlackAt st k).isSome then .dotCrossLeft else .dotSlideLeft
  else if (sameBlackAt st k).isSome then .dotCrossRight else .dotSlideRight

/-- The first crossing immediately followed (in time) by a dot, with its time index and the rule
that moves the dot to before the crossing. `st i` is the state before the generator with the time
index `i`; it is computed only if the dot is on a strand of the crossing. -/
def findDotBack (st : ℕ → List (StrandData V numRed)) (j : ℕ) :
    List RawGen → Option (ℕ × LocalRule)
  | .cross k :: .dot p :: _ =>
    some (j, if p ≠ k ∧ p ≠ k + 1 then .crossDotFarComm else dotBackRule (st j) k p)
  | _ :: ops => findDotBack st (j + 1) ops
  | [] => none

/-- The time index of the first pair of consecutive dots that are not sorted by position. -/
def findDotDot (j : ℕ) : List RawGen → Option ℕ
  | .dot a :: .dot b :: ops => if b < a then some j else findDotDot (j + 1) (.dot b :: ops)
  | _ => none

/-- The rule that removes the bigon (two crossings at `k`) at the state `st`. -/
def bigonRule (st : List (StrandData V numRed)) (k : ℕ) : LocalRule :=
  match atCross st k with
  | some (.black i, .black j) =>
    if i = j then .bigonSame else if Γ.Adj i j then .bigonAdjacent else .bigonFar
  | some (.red _, _) => .bigonRedLeft
  | _ => .bigonRedRight

/-- The braid rule for the braid at `k` of the state `st`. -/
def braidRule (st : List (StrandData V numRed)) (k : ℕ) : LocalRule :=
  match atBraid st k with
  | some (.black i, .black j, .black i') =>
    if i = i' ∧ Γ.Adj i j then .braidAdjacent else .braid
  | some (.black i, .red _, .black i') => if i = i' then .braidRed else .braid
  | _ => .braid

/-- The length of the longest prefix of `ops` of the form `cross (c - 1), cross (c - 2), …`
(stopping before `0` would be passed). -/
def descRunLength : ℕ → List RawGen → ℕ
  | c + 1, .cross b :: ops => if b = c then descRunLength c ops + 1 else 0
  | _, _ => 0

/-- The plan for the first reducible pattern of the crossing word `ops` (time order; `j` is the
time index of its head), as a list of steps `(time index, length, rule)`. `st i` is the state
before the generator with the time index `i`; it is computed only for a bigon or a braid, whose
rules depend on the strands. -/
def findCross (st : ℕ → List (StrandData V numRed)) (j : ℕ) :
    List RawGen → Option (List (ℕ × ℕ × LocalRule))
  | .cross a :: .cross b :: ops =>
    if b = a then some [(j, 2, bigonRule (Γ := Γ) (st j) a)]
    else if b + 1 < a then some [(j, 2, .crossCrossComm)]
    else
      let r := descRunLength a (.cross b :: ops)
      if 0 < r ∧ (ops.drop (r - 1)).head? = some (.cross a) then
        some (((List.range (r - 1)).map fun q => (j + r - q, 2, LocalRule.crossCrossComm)) ++
          [(j, 3, braidRule (Γ := Γ) (st j) (a - 1))])
      else findCross st (j + 1) (.cross b :: ops)
  | _ :: ops => findCross st (j + 1) ops
  | [] => none

/-- The plan for the raw word `w`: a list of steps `(position, length, rule)`, with positions in
the list order of `w.gens`, to be applied one after the other to the main term; `none` if `w` is
in normal form. -/
def plan (w : RawWord V numRed) : Option (List (ℕ × ℕ × LocalRule)) :=
  let ops := w.gens.reverse
  let toList : ℕ × ℕ × LocalRule → ℕ × ℕ × LocalRule :=
    fun s => (ops.length - s.1 - s.2.1, s.2.1, s.2.2)
  let st : ℕ → List (StrandData V numRed) :=
    fun j => (ops.take j).foldl (fun s g => g.apply s) w.src
  match findRed w.src.length (redPositions 0 w.src) 0 ops with
  | some (j, r) => some [toList (j, 1, r)]
  | none =>
    match findDotBack st 0 ops with
    | some (j, r) => some [toList (j, 2, r)]
    | none =>
      match findDotDot 0 ops with
      | some j => some [toList (j, 2, .dotDotComm)]
      | none => (findCross (Γ := Γ) st 0 ops).map (List.map toList)

end Planner

/-! ## Normalization -/

section Normalize

variable [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] [DecidableEq S]

/-- Add the term `t` to the raw element `x`, merging it with the term of `x` with the same word if
there is one. -/
def addTerm (t : S × RawWord V numRed) : RawElt S V numRed → RawElt S V numRed
  | [] => [t]
  | u :: x => if u.2 = t.2 then (u.1 + t.1, u.2) :: x else u :: addTerm t x

/-- Apply the steps `steps` one after the other to the term `t`: each step is applied to the main
term (the first term of the previous result) and the corrections are kept. `none` if some step
fails. -/
def applySteps (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) :
    List (ℕ × ℕ × LocalRule) → S × RawWord V numRed → Option (RawElt S V numRed)
  | [], t => some [t]
  | s :: steps, t =>
    match applyAt θ P s.2.2 s.1 s.2.1 t.2 with
    | none => none
    | some [] => some []
    | some (u :: corr) =>
      (applySteps θ P steps (t.1 * u.1, u.2)).map fun x => x ++ RawElt.smul t.1 corr

/-- The normalization loop with explicit fuel: `work` is the list of terms still to process,
`done` the (collected) terms in normal form. -/
def normalizeLoop (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) :
    ℕ → RawElt S V numRed → RawElt S V numRed → RawElt S V numRed
  | 0, work, done => work ++ done
  | _ + 1, [], done => done
  | n + 1, t :: work, done =>
    if t.1 = 0 then normalizeLoop θ P n work done
    else
      match plan (Γ := Γ) t.2 with
      | none => normalizeLoop θ P n work (addTerm t done)
      | some steps =>
        match applySteps θ P steps t with
        | some x => normalizeLoop θ P n (x ++ work) done
        | none => normalizeLoop θ P n work (addTerm t done)

/-- Straighten the raw element `x` with at most `fuel` steps. -/
def normalize (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (fuel : ℕ)
    (x : RawElt S V numRed) : RawElt S V numRed :=
  normalizeLoop θ P fuel x []

end Normalize

/-- Whether all coefficients of the raw element `x` vanish (so that `x` is zero). -/
def RawElt.isZero {S : Type*} [Zero S] [DecidableEq S] (x : RawElt S V numRed) : Bool :=
  x.all fun t => t.1 = 0

end KLRW.Straightening
