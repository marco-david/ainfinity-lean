/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Degree
public import KLRW.Grading.ParameterDegree

/-! # The `q`-degrees of words of crossings as weighted degrees

The weights `GeneratorWeights.qWeights V` give a crossing the `q`-degree of
`KLRW/Grading/Degree.lean`. So the degrees of the words of crossings in the relations, computed for
all weights in `KLRW/Grading/ParameterDegree.lean`, give their `q`-degrees
(`KLRW/Grading/Relations.lean`). For dots this holds on black strands only: a dot on a red strand
has the `q`-degree `2`, but the degree `0` for the weights.

## Main statements

* `KLRW.GeneratorWeights.crossDegree_qWeights`: the two degrees of a crossing agree.
* `KLRW.GeneratorWeights.wordDegree_qWeights_map_cross`: the two degrees of a word of crossings
  agree.
-/

public section

namespace KLRW

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}

namespace GeneratorWeights

lemma crossDegree_qWeights (P : KLRWStructure Γ numRed) (a b : StrandData V numRed) :
    (qWeights V).crossDegree P a b = KLRW.crossDegree P a b := by
  rcases a with i | m <;> rcases b with j | m'
  · by_cases h : i = j <;> simp [crossDegree, KLRW.crossDegree, qWeights, h]
  all_goals simp [qWeights]

variable [Fintype V] {P : KLRWStructure Γ numRed}

/-- The two degrees of a word of crossings agree. -/
lemma wordDegree_qWeights_map_cross (M : KLRWObject P) (v : List (Fin (P.numStrands - 1))) :
    (qWeights V).wordDegree M (v.map .cross) = strandGenSeqDegree M (v.map .cross) := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    rw [List.map_cons, wordDegree_cons, strandGenSeqDegree_cons, ih, moveDegree_cross,
      crossDegree_qWeights, StrandGenOp.degree_cross]

/-- The two degrees of a crossing at an object agree. -/
lemma moveDegree_qWeights_cross (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    (qWeights V).moveDegree M (.cross k) = (StrandGenOp.cross k).degree M :=
  crossDegree_qWeights P _ _

end GeneratorWeights

end KLRW
