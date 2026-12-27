/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.KLRWAlgebra
public import KLRW.Straightening.Crossings

/-! # Gradings of the KLRW algebra in which the parameters have a degree

The `q`-grading of `KLRW/Grading/Basic.lean` puts the coefficients in degree `0`. LePage–Shende
(arXiv:2505.00327v1, Section 2, "Gradings") consider all gradings that rescale each type of dot,
the red-black crossings for each `i` and the black-black crossings for each pair `i, j`. They are
compatible with the relations if the parameters have suitable degrees, which this file computes.

The data are the *weights* `w : GeneratorWeights V`: the degree `w.dot i` of a dot on a strand
labeled `i`, the degree `w.cross i j` of a crossing of black strands labeled `i` and `j` that are
equal or adjacent, and the degree `w.red i` of the crossing of a black strand `i` with a red
strand labeled `ωᵢ`; for a red strand `m` the degree is `⟨αᵢ^∨, λₘ⟩ * w.red i`. All other
crossings have degree `0`. The relations are homogeneous if the parameters have the degrees

* `r i`: `w.cross i i + w.dot i`;
* `t (i, j)`: `2 * w.cross i j - w.dot i`;
* `u i`: `2 * w.red i - w.dot i`.

For the weights `dot = 2`, `cross i i = -2`, `cross i j = 1`, `red = 1` of the `q`-grading
(`GeneratorWeights.qWeights`) these degrees are `0`; for `dot = 1`, `cross i i = 0`,
`cross i j = 1`, `red = 1` (`GeneratorWeights.unit`) they are all `1`.

This file defines the degrees of words and compares the degrees of the two sides of the relations.
That the relations are homogeneous, and the grading of the algebra, are in
`KLRW/Grading/TotalGrading.lean`. Conversely, over a domain these degrees are forced for the
non-zero parameters that occur; this is not formalized. Gradings in which `w.red i` would be
half-integral are covered after doubling all degrees.

The lemmas on words of crossings give those of `KLRW/Grading/Relations.lean` on the `q`-degrees,
which are the case of the weights `qWeights` (`KLRW/Grading/QWeightsDegree.lean`). The lemmas on
dots are separate: a dot on a red strand, which is zero in the algebra, has `q`-degree `2` and here
degree `0`.

## Main definitions

* `KLRW.GeneratorWeights V`: the degrees of the dots and of the crossings.
* `KLRW.GeneratorWeights.paramDegree w`: the degrees of the parameters.
* `KLRW.GeneratorWeights.unit V`: the weights for which all parameters have degree `1`.
* `KLRW.GeneratorWeights.qWeights V`: the weights of the `q`-grading, for which all parameters have
  degree `0`.
* `KLRW.GeneratorWeights.crossDegree w P a b`, `KLRW.GeneratorWeights.generatorDegree w g`: the
  degrees of a crossing and of a generator.
* `KLRW.GeneratorWeights.wordDegree w M ops`: the degree of a word.
-/

@[expose] public section

namespace KLRW

/-! ## Weights of the generators -/

/-- The degrees of the generators of a KLRW algebra in a grading that may rescale the
parameters: the dots of each label, the crossings of black strands for each pair of equal or
adjacent labels, and the crossings of a black and a red strand for each label. -/
structure GeneratorWeights (V : Type*) where
  /-- The degree of a dot on a black strand labeled `i`. -/
  dot : V → ℤ
  /-- The degree of a crossing of black strands labeled `i` and `j`, if they are equal or
  adjacent. -/
  cross : V → V → ℤ
  /-- The degree of a crossing does not depend on the order of the strands. -/
  cross_comm (i j : V) : cross i j = cross j i
  /-- The degree of a crossing of a black strand labeled `i` and a red strand labeled `ωᵢ`. -/
  red : V → ℤ

namespace GeneratorWeights

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}
  (w : GeneratorWeights V)

/-- The degree of the parameter `r i`, `t (i, j)` or `u i` that makes the relations of the KLRW
algebra homogeneous. -/
def paramDegree : ParamIndex Γ → ℤ
  | .r i => w.cross i i + w.dot i
  | .t d => 2 * w.cross d.fst d.snd - w.dot d.fst
  | .u i => 2 * w.red i - w.dot i

/-- The weights for which all parameters have degree `1`: a dot, a crossing of black strands with
adjacent labels and a crossing with a red strand labeled `ωᵢ` have degree `1`, and a crossing of
black strands with the same label has degree `0`. -/
def unit (V : Type*) [DecidableEq V] : GeneratorWeights V where
  dot _ := 1
  cross i j := if i = j then 0 else 1
  cross_comm i j := by simp only [eq_comm]
  red _ := 1

omit [DecidableRel Γ.Adj] in
lemma paramDegree_unit (x : ParamIndex Γ) : (unit V).paramDegree x = 1 := by
  cases x with
  | r i | u i => simp [paramDegree, unit]
  | t d => simp [paramDegree, unit, d.adj.ne]

/-- The weights of the `q`-grading: a dot has degree `2`, a crossing of black strands degree `-2`
if the labels are equal and `1` if they are adjacent, and a crossing with a red strand labeled `ωᵢ`
degree `1`. All parameters have degree `0`. -/
def qWeights (V : Type*) [DecidableEq V] : GeneratorWeights V where
  dot _ := 2
  cross i j := if i = j then -2 else 1
  cross_comm i j := by simp only [eq_comm]
  red _ := 1

omit [DecidableRel Γ.Adj] in
lemma paramDegree_qWeights (x : ParamIndex Γ) : (qWeights V).paramDegree x = 0 := by
  cases x with
  | r i | u i => simp [paramDegree, qWeights]
  | t d => simp [paramDegree, qWeights, d.adj.ne]

/-- The degree of a dot on a strand. On a red strand, where a dot is zero in the algebra, it is `0`,
unlike the `q`-degree `StrandGenOp.degree`, which is `2` there. -/
def dotDegree : StrandData V numRed → ℤ
  | .black i => w.dot i
  | .red _ => 0

omit [DecidableEq V] in
@[simp] lemma dotDegree_black (i : V) : w.dotDegree (.black i : StrandData V numRed) = w.dot i :=
  rfl

omit [DecidableEq V] in
lemma dotDegree_of_color_eq_red {d : StrandData V numRed} (h : d.color = .red) :
    w.dotDegree d = 0 := by
  cases d with
  | black i => simp at h
  | red m => rfl

variable (P : KLRWStructure Γ numRed)

/-- The degree of the crossing of the strands `a` and `b`. -/
def crossDegree : StrandData V numRed → StrandData V numRed → ℤ
  | .black i, .black j => if i = j ∨ Γ.Adj i j then w.cross i j else 0
  | .black i, .red m => P.redStrands m i * w.red i
  | .red m, .black i => P.redStrands m i * w.red i
  | .red _, .red _ => 0

@[simp] lemma crossDegree_black_self (i : V) :
    w.crossDegree P (.black i) (.black i) = w.cross i i := by simp [crossDegree]

lemma crossDegree_black_black_of_adj {i j : V} (h : Γ.Adj i j) :
    w.crossDegree P (.black i) (.black j) = w.cross i j := by simp [crossDegree, h]

lemma crossDegree_black_black_of_not_adj {i j : V} (hij : i ≠ j) (h : ¬ Γ.Adj i j) :
    w.crossDegree P (.black i) (.black j) = 0 := by simp [crossDegree, hij, h]

@[simp] lemma crossDegree_black_red (i : V) (m : Fin numRed) :
    w.crossDegree P (.black i) (.red m) = P.redStrands m i * w.red i := rfl

@[simp] lemma crossDegree_red_black (m : Fin numRed) (i : V) :
    w.crossDegree P (.red m) (.black i) = P.redStrands m i * w.red i := rfl

@[simp] lemma crossDegree_red_red (m m' : Fin numRed) :
    w.crossDegree P (.red m) (.red m') = 0 := rfl

lemma crossDegree_comm (a b : StrandData V numRed) :
    w.crossDegree P a b = w.crossDegree P b a := by
  cases a <;> cases b <;> simp only [crossDegree, eq_comm, Γ.adj_comm, w.cross_comm]

variable [Fintype V] {P}

/-- The degree of the move `op` applied at the object `M`. -/
def moveDegree (M : KLRWObject P) : StrandGenOp P → ℤ
  | .dot p => w.dotDegree (M.strandSeq p)
  | .cross k => w.crossDegree P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k))
  | .idem => 0

@[simp] lemma moveDegree_dot (M : KLRWObject P) (p : Fin P.numStrands) :
    w.moveDegree M (.dot p) = w.dotDegree (M.strandSeq p) := rfl

@[simp] lemma moveDegree_cross (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    w.moveDegree M (.cross k) =
      w.crossDegree P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) := rfl

@[simp] lemma moveDegree_idem (M : KLRWObject P) : w.moveDegree M .idem = 0 := rfl

/-- The degree of a generator of the KLRW algebra: the degree of its move at its domain. -/
def generatorDegree (g : StrandGenerator P) : ℤ :=
  w.moveDegree g.domain g.op

/-- The degree of the word `ops` started at `M`: the sum of the degrees of its moves, each
evaluated at the object where it is applied. -/
def wordDegree (M : KLRWObject P) : List (StrandGenOp P) → ℤ
  | [] => 0
  | op :: ops => w.moveDegree (strandGenSeqEnd M ops) op + wordDegree M ops

@[simp] lemma wordDegree_nil (M : KLRWObject P) : w.wordDegree M [] = 0 := rfl

@[simp] lemma wordDegree_cons (M : KLRWObject P) (op : StrandGenOp P)
    (ops : List (StrandGenOp P)) :
    w.wordDegree M (op :: ops) = w.moveDegree (strandGenSeqEnd M ops) op + w.wordDegree M ops :=
  rfl

/-- The degree of a word of dots. -/
lemma wordDegree_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    w.wordDegree M (ds.map .dot) = (ds.map fun p => w.dotDegree (M.strandSeq p)).sum := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    rw [List.map_cons, wordDegree_cons, ih, strandGenSeqEnd_map_dot, moveDegree_dot,
      List.map_cons, List.sum_cons]

/-! ## The degrees of the two sides of each relation -/

section Relations

variable (M : KLRWObject P)

/-- Crossing twice at `k` has twice the degree of the crossing. -/
lemma wordDegree_bigon (k : Fin (P.numStrands - 1)) :
    w.wordDegree M [.cross k, .cross k] = 2 * w.moveDegree M (.cross k) := by
  have h : w.moveDegree (M.afterCross k) (.cross k) = w.moveDegree M (.cross k) := by
    simp only [moveDegree_cross, KLRWObject.afterCross_strandSeq_apply, adjSwap_adjLeft,
      adjSwap_adjRight]
    split_ifs
    exacts [rfl, w.crossDegree_comm _ _ _]
  rw [wordDegree_cons, wordDegree_cons, wordDegree_nil]
  simp only [strandGenSeqEnd_cons, strandGenSeqEnd_nil, StrandGenOp.apply_cross, h]
  ring

/-- A crossing does not change the degree of a distant crossing. -/
lemma moveDegree_cross_afterCross_of_far {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    w.moveDegree (M.afterCross k) (.cross l) = w.moveDegree M (.cross l) := by
  simp only [moveDegree_cross, KLRWObject.afterCross_strandSeq_apply,
    adjSwap_adjLeft_of_far h.symm, adjSwap_adjRight_of_far h.symm, ite_self]

lemma wordDegree_cross_cross_comm {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    w.wordDegree M [.cross l, .cross k] = w.wordDegree M [.cross k, .cross l] := by
  simp only [wordDegree_cons, wordDegree_nil, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_cross, moveDegree_cross_afterCross_of_far w M h,
    moveDegree_cross_afterCross_of_far w M h.symm]
  ring

omit [DecidableRel Γ.Adj] in
/-- The degree of a dot does not change along a crossing. -/
lemma dotDegree_afterCross (k : Fin (P.numStrands - 1)) (p : Fin P.numStrands) :
    w.dotDegree ((M.afterCross k).strandSeq p) = w.dotDegree (M.strandSeq (adjSwap k p)) := by
  rw [KLRWObject.afterCross_strandSeq_apply]
  split_ifs with h
  · rcases eq_or_ne p (adjLeft k) with rfl | hl
    · rw [adjSwap_adjLeft, w.dotDegree_of_color_eq_red h.1, w.dotDegree_of_color_eq_red h.2]
    · rcases eq_or_ne p (adjRight k) with rfl | hr
      · rw [adjSwap_adjRight, w.dotDegree_of_color_eq_red h.1, w.dotDegree_of_color_eq_red h.2]
      · rw [adjSwap_apply_of_ne k hl hr]
  · rfl

/-- A dot slides through a crossing without a change of degree. -/
lemma wordDegree_dot_cross (k : Fin (P.numStrands - 1)) (p : Fin P.numStrands) :
    w.wordDegree M [.dot p, .cross k] = w.wordDegree M [.cross k, .dot (adjSwap k p)] := by
  simp only [wordDegree_cons, wordDegree_nil, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_cross, StrandGenOp.apply_dot, moveDegree_dot, dotDegree_afterCross]
  ring

/-- The two sides of a braid relation have the same degree, unless the middle crossing of the
word `[ψ_k, ψ_{k+1}, ψ_k]` is a crossing of two red strands. -/
lemma wordDegree_braid {k : Fin (P.numStrands - 2)}
    (h : ¬ (M.afterCross (braidCrossLeft k)).BothRed (braidCrossRight k)) :
    w.wordDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      w.wordDegree M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] := by
  simp only [wordDegree_cons, wordDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, moveDegree_cross,
    KLRWObject.afterCross_strandSeq_apply, KLRWObject.BothRed, adjLeft_braidCrossLeft,
    adjRight_braidCrossLeft, adjLeft_braidCrossRight, adjRight_braidCrossRight,
    adjSwap_braid_apply] at h ⊢
  rcases ha : M.strandSeq (braidLeft k) with i | m <;>
  rcases hb : M.strandSeq (braidMid k) with j | m' <;>
  rcases hc : M.strandSeq (braidRight k) with l | m'' <;>
  simp only [ha, hb, hc, StrandData.color_black, StrandData.color_red, reduceCtorEq, and_self,
    and_true, and_false, ↓reduceIte, not_false_eq_true, not_true_eq_false, crossDegree_black_red,
    crossDegree_red_black, crossDegree_red_red, add_zero, zero_add] at h ⊢ <;> ring

/-- If the outer strands of a braid are black, the word `[ψ_k, ψ_{k+1}, ψ_k]` has the sum of the
degrees of the crossings of its three pairs of strands as its degree. -/
lemma wordDegree_braid_of_black_black {k : Fin (P.numStrands - 2)} {i j : V}
    {d : StrandData V numRed} (h : M.AtBraid k (.black i) d (.black j)) :
    w.wordDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      w.crossDegree P (.black i) d + w.crossDegree P (.black i) (.black j) +
        w.crossDegree P d (.black j) := by
  simp only [wordDegree_cons, wordDegree_nil, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, moveDegree_cross,
    KLRWObject.afterCross_strandSeq_apply, KLRWObject.BothRed, adjLeft_braidCrossLeft,
    adjRight_braidCrossLeft, adjLeft_braidCrossRight, adjRight_braidCrossRight,
    adjSwap_braid_apply, h.1, h.2.1, h.2.2, StrandData.color_black, reduceCtorEq, false_and,
    and_false, ite_false]
  ring

/-- The word `[ψ_k, ψ_{k+1}, ψ_k]` of a braid whose outer strands are black `i`. -/
lemma wordDegree_braid_of_black {k : Fin (P.numStrands - 2)} {i : V}
    {d : StrandData V numRed} (h : M.AtBraid k (.black i) d (.black i)) :
    w.wordDegree M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      2 * w.crossDegree P (.black i) d + w.cross i i := by
  rw [w.wordDegree_braid_of_black_black M h, w.crossDegree_comm P d, crossDegree_black_self]
  ring

/-- A dot on a strand labeled `i`, before a crossing of two black strands labeled `i`: the degree
of the parameter `r i`. -/
lemma wordDegree_cross_dot_of_sameBlack {k : Fin (P.numStrands - 1)} {i : V}
    (h : M.SameBlack k i) {p : Fin P.numStrands} (hp : M.strandSeq p = .black i) :
    w.wordDegree M [.cross k, .dot p] = w.paramDegree (Γ := Γ) (.r i) := by
  simp [paramDegree, h.1, h.2, hp]

/-- A dot on a strand labeled `i`, after a crossing of two black strands labeled `i`: the degree
of the parameter `r i`. -/
lemma wordDegree_dot_cross_of_sameBlack {k : Fin (P.numStrands - 1)} {i : V}
    (h : M.SameBlack k i) {p : Fin P.numStrands} (hp : M.strandSeq (adjSwap k p) = .black i) :
    w.wordDegree M [.dot p, .cross k] = w.paramDegree (Γ := Γ) (.r i) := by
  rw [w.wordDegree_dot_cross, w.wordDegree_cross_dot_of_sameBlack M h hp]

end Relations

end GeneratorWeights

end KLRW
