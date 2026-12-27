/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public meta import KLRW.Certificate.TypeA
public meta import KLRW.Certificate.TypeD
public meta import KLRW.Certificate.TypeE

/-! # The cup state of a minuscule fundamental weight

For a Dynkin diagram of type `A`, `D` or `E` and a minuscule fundamental weight `ω`, the cup state
has a red strand labeled `ω`, black strands along a path from `ω` to the lowest weight of its
representation, and a red strand labeled by the dual weight.

* `KLRW.Certificate.dynkinDiagram?`: the Dynkin diagrams that the commands know;
* `KLRW.Certificate.lowestWeightPath?`: the path to the lowest weight;
* `KLRW.Certificate.cupStrands?`: the strands of the cup state.

Nothing is proved about these functions: `KLRW/Certificate/CaseText.lean` uses them to write the
statement of a case, which the user reads.
-/

public meta section

namespace KLRW.Certificate

/-- The Dynkin diagrams that the commands know, by the letter of the type and the rank: the
Lean term of the diagram, and its adjacency on the vertices `0, …, rank - 1`, evaluated from
that diagram (`SimpleGraph.pathGraph` for `A`, `KLRW.Certificate.dynkinD` for `D`,
`KLRW.Certificate.dynkinE` for `E`). -/
def dynkinDiagram? (type : Char) (rank : ℕ) : Except String (String × (ℕ → ℕ → Bool)) :=
  match type with
  | 'A' => pure (s!"SimpleGraph.pathGraph {rank}", fun i j =>
      if h : i < rank ∧ j < rank then (SimpleGraph.pathGraph rank).Adj ⟨i, h.1⟩ ⟨j, h.2⟩
      else false)
  | 'D' => pure (s!"KLRW.Certificate.dynkinD {rank}", fun i j =>
      if h : i < rank ∧ j < rank then (dynkinD rank).Adj ⟨i, h.1⟩ ⟨j, h.2⟩ else false)
  | 'E' => pure (s!"KLRW.Certificate.dynkinE {rank}", fun i j =>
      if h : i < rank ∧ j < rank then (dynkinE rank).Adj ⟨i, h.1⟩ ⟨j, h.2⟩ else false)
  | type => throw s!"type {type}: only the types A, D and E have a Dynkin diagram here"

/-- A path from a weight `μ` down to the lowest weight of its orbit under the Weyl group, in a
simply-laced type. The list `weight` holds the pairings `⟨μ, αᵢ^∨⟩` with the simple coroots.
While some pairing is positive, the simple root `αᵢ` of the least such vertex `i` is subtracted
from `μ`; this is the reflection of `μ` at `αᵢ` if the pairing is `1`, and a pairing `2` or more
is an error. The result is the list of these vertices and the lowest weight.

All pairings on the path from a dominant weight are `1` exactly when that weight is minuscule
(the pairings on the path add up to the sum of the pairings of the weight with all positive
coroots, and the path has one step for each positive coroot whose pairing is not `0`); this is
not proved here, and nothing depends on it. -/
def lowestWeightPath? (adj : ℕ → ℕ → Bool) :
    (fuel : ℕ) → (weight : List ℤ) → Except String (List ℕ × List ℤ)
  | 0, _ => throw "the path to the lowest weight does not end"
  | fuel + 1, weight =>
    match weight.findIdx? (0 < ·) with
    | none => pure ([], weight)
    | some i => do
      unless weight[i]? == some 1 do throw "the weight is not minuscule"
      let next := weight.zipIdx.map fun (c, j) =>
        if j = i then c - 2 else if adj i j then c + 1 else c
      let (path, lowest) ← lowestWeightPath? adj fuel next
      pure (i :: path, lowest)

/-- The cup state of the minuscule fundamental weight `ω` of the vertex `k` (counted from `0`),
in type `A`, `D` or `E`: a red strand labeled `ω`, then one black strand for each step of the
path of `lowestWeightPath?` from `ω` to the lowest weight `-ω*` of its representation, and a red
strand labeled by the dual weight `ω*`. It is known that other paths give the same state up to
crossings of strands whose colours are not adjacent in the Dynkin diagram; this is not proved
here. The path has at most one step for each positive root, and the diagrams of these types with
`rank` vertices have at most `2 * rank * rank` positive roots. -/
def cupStrands? (type : Char) (rank k : ℕ) : Except String (List (Bool × ℕ)) := do
  let (_, adj) ← dynkinDiagram? type rank
  unless k < rank do throw s!"the diagram of rank {rank} has no vertex {k + 1}"
  let (path, lowest) ← lowestWeightPath? adj (2 * rank * rank + 1)
    ((List.range rank).map fun i => if i = k then 1 else 0)
  match lowest.zipIdx.filter (·.1 ≠ 0) with
  | [(-1, dual)] => pure ((true, k) :: path.map (false, ·) ++ [(true, dual)])
  | _ => throw "the lowest weight is not the negative of a fundamental weight"

end KLRW.Certificate
