/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Interpretation
public import KLRW.Straightening.Normalize

/-! # Soundness of straightening

This file proves that the straightening engine of `KLRW.Straightening.Normalize` is sound for the
interpretation `RawElt.interp θ P` of raw elements in the KLRW algebra `KLRWAlg θ P`
(`KLRW.Straightening.Interpretation`).

## Main statements

* `LocalRule.exists_wordRule`: every local rule is an instance of a defining relation: if
  `rule.rhs θ P N.toList sub = some rhs`, then `rhs` names the terms of a `WordRule` for the moves
  of `sub` at `N`. It is proved rule by rule (`LocalRule.exists_wordRule_dotOnRed`, ...).
* `applyAt_sound`: one rewriting step does not change the value of a raw word. There is no side
  condition: words with an invalid source or an out-of-range generator are `0` on both sides.
* `applySteps_sound`, `interp_addTerm`, `interp_normalizeLoop`, `interp_normalize`: the
  normalization loop does not change the value of a raw element.
* `interp_eq_zero_of_isZero_normalize`: **soundness of straightening**. If `x` straightens to an
  element with vanishing coefficients, then `x` is zero in the KLRW algebra.

The planner (`plan`) needs no proof: every step it proposes goes through `applyAt`, which checks
the side conditions of the rule.
-/

@[expose] public section

namespace KLRW.Straightening

open KLRWObject

variable {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## Raw sub-words of the rules as moves

The moves named by the raw sub-words that the rules rewrite (`toOps?_dot_cross_eq_some`, ...),
and the moves named by the raw generators of their replacements (`RawGen.toOp?_dot_adjLeft`, ...).
-/

section Shapes

lemma toOps?_singleton_eq_some {g : RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P [g] = some ops) : ∃ op, g.toOp? P = some op ∧ ops = [op] := by
  obtain ⟨op, os, h₁, h₂, rfl⟩ := toOps?_cons_eq_some_iff.1 h
  cases h₂
  exact ⟨op, h₁, rfl⟩

lemma toOps?_pair_eq_some {g g' : RawGen} {ops : List (StrandGenOp P)}
    (h : toOps? P [g, g'] = some ops) :
    ∃ op op', g.toOp? P = some op ∧ g'.toOp? P = some op' ∧ ops = [op, op'] := by
  obtain ⟨op, os, h₁, h₂, rfl⟩ := toOps?_cons_eq_some_iff.1 h
  obtain ⟨op', h₃, rfl⟩ := toOps?_singleton_eq_some h₂
  exact ⟨op, op', h₁, h₃, rfl⟩

lemma toOps?_dot_eq_some {p : ℕ} {ops : List (StrandGenOp P)}
    (h : toOps? P [.dot p] = some ops) : ∃ q : Fin P.numStrands, q.val = p ∧ ops = [.dot q] := by
  obtain ⟨_, h₁, rfl⟩ := toOps?_singleton_eq_some h
  obtain ⟨q, rfl, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 h₁
  exact ⟨q, rfl, rfl⟩

lemma toOps?_cross_eq_some {k : ℕ} {ops : List (StrandGenOp P)}
    (h : toOps? P [.cross k] = some ops) :
    ∃ l : Fin (P.numStrands - 1), l.val = k ∧ ops = [.cross l] := by
  obtain ⟨_, h₁, rfl⟩ := toOps?_singleton_eq_some h
  obtain ⟨l, rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 h₁
  exact ⟨l, rfl, rfl⟩

lemma toOps?_dot_dot_eq_some {p q : ℕ} {ops : List (StrandGenOp P)}
    (h : toOps? P [.dot p, .dot q] = some ops) :
    ∃ p' q' : Fin P.numStrands, p'.val = p ∧ q'.val = q ∧ ops = [.dot p', .dot q'] := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := toOps?_pair_eq_some h
  obtain ⟨p', rfl, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 h₁
  obtain ⟨q', rfl, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 h₂
  exact ⟨p', q', rfl, rfl, rfl⟩

lemma toOps?_dot_cross_eq_some {p k : ℕ} {ops : List (StrandGenOp P)}
    (h : toOps? P [.dot p, .cross k] = some ops) :
    ∃ (q : Fin P.numStrands) (l : Fin (P.numStrands - 1)), q.val = p ∧ l.val = k ∧
      ops = [.dot q, .cross l] := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := toOps?_pair_eq_some h
  obtain ⟨q, rfl, rfl⟩ := RawGen.toOp?_dot_eq_some_iff.1 h₁
  obtain ⟨l, rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 h₂
  exact ⟨q, l, rfl, rfl, rfl⟩

lemma toOps?_cross_cross_eq_some {k l : ℕ} {ops : List (StrandGenOp P)}
    (h : toOps? P [.cross k, .cross l] = some ops) :
    ∃ k' l' : Fin (P.numStrands - 1), k'.val = k ∧ l'.val = l ∧ ops = [.cross k', .cross l'] := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := toOps?_pair_eq_some h
  obtain ⟨k', rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 h₁
  obtain ⟨l', rfl, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 h₂
  exact ⟨k', l', rfl, rfl, rfl⟩

/-- The sub-word of a bigon: two crossings at the same position. -/
lemma toOps?_bigon_eq_some {k : ℕ} {ops : List (StrandGenOp P)}
    (h : toOps? P [.cross k, .cross k] = some ops) :
    ∃ l : Fin (P.numStrands - 1), l.val = k ∧ ops = [.cross l, .cross l] := by
  obtain ⟨l, l', rfl, hl', rfl⟩ := toOps?_cross_cross_eq_some h
  obtain rfl : l = l' := Fin.ext hl'.symm
  exact ⟨l, rfl, rfl⟩

/-- The sub-word of a braid: the crossings `k + 1`, `k`, `k + 1` (in list order). -/
lemma toOps?_braid_eq_some {k : ℕ} {ops : List (StrandGenOp P)}
    (h : toOps? P [.cross (k + 1), .cross k, .cross (k + 1)] = some ops) :
    ∃ b : Fin (P.numStrands - 2), b.val = k ∧
      ops = [.cross (braidCrossRight b), .cross (braidCrossLeft b),
        .cross (braidCrossRight b)] := by
  obtain ⟨_, os, h₁, h₂, rfl⟩ := toOps?_cons_eq_some_iff.1 h
  obtain ⟨l₂, l₃, hl₂, hl₃, rfl⟩ := toOps?_cross_cross_eq_some h₂
  obtain ⟨l₁, hl₁, rfl⟩ := RawGen.toOp?_cross_eq_some_iff.1 h₁
  refine ⟨⟨k, by omega⟩, rfl, ?_⟩
  simp only [List.cons.injEq, StrandGenOp.cross.injEq, Fin.ext_iff, val_braidCrossRight,
    val_braidCrossLeft, and_true]
  omega

@[simp] lemma RawGen.toOp?_dot_adjLeft (k : Fin (P.numStrands - 1)) :
    (RawGen.dot k.val).toOp? P = some (.dot (adjLeft k)) :=
  RawGen.toOp?_dot_val (adjLeft k)

@[simp] lemma RawGen.toOp?_dot_adjRight (k : Fin (P.numStrands - 1)) :
    (RawGen.dot (k.val + 1)).toOp? P = some (.dot (adjRight k)) :=
  RawGen.toOp?_dot_val (adjRight k)

@[simp] lemma RawGen.toOp?_dot_braidLeft (k : Fin (P.numStrands - 2)) :
    (RawGen.dot k.val).toOp? P = some (.dot (braidLeft k)) :=
  RawGen.toOp?_dot_val (braidLeft k)

@[simp] lemma RawGen.toOp?_dot_braidRight (k : Fin (P.numStrands - 2)) :
    (RawGen.dot (k.val + 2)).toOp? P = some (.dot (braidRight k)) :=
  RawGen.toOp?_dot_val (braidRight k)

@[simp] lemma RawGen.toOp?_cross_braidCrossLeft (k : Fin (P.numStrands - 2)) :
    (RawGen.cross k.val).toOp? P = some (.cross (braidCrossLeft k)) :=
  RawGen.toOp?_cross_val (braidCrossLeft k)

@[simp] lemma RawGen.toOp?_cross_braidCrossRight (k : Fin (P.numStrands - 2)) :
    (RawGen.cross (k.val + 1)).toOp? P = some (.cross (braidCrossRight k)) :=
  RawGen.toOp?_cross_val (braidCrossRight k)

end Shapes

variable [DecidableEq V] {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## Soundness of the local rules

For each rule, `LocalRule.exists_wordRule_<rule>` takes the raw sub-word and the side conditions in
the form in which `LocalRule.rhs` tests them at the strands `N.toList` of an object, and produces
the matching `wordRule_*` lemma of `KLRW.Straightening.WordRelations`, together with the
correspondence between the raw replacement words and its words of moves. -/

section Rules

variable (N : KLRWObject P) {osub : List (StrandGenOp P)}

lemma LocalRule.exists_wordRule_dotOnRed {p : ℕ} (hsub : toOps? P [.dot p] = some osub)
    (h : isRedAt N.toList p = true) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      ([] : List (S × List RawGen)) y := by
  obtain ⟨q, rfl, rfl⟩ := toOps?_dot_eq_some hsub
  exact ⟨[], wordRule_dot_on_red θ (by simpa [isRedAt_toList N _ q.2] using h), .nil⟩

lemma LocalRule.exists_wordRule_crossTwoRed {k : ℕ} (hsub : toOps? P [.cross k] = some osub)
    (h : (isRedAt N.toList k && isRedAt N.toList (k + 1)) = true) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      ([] : List (S × List RawGen)) y := by
  obtain ⟨l, rfl, rfl⟩ := toOps?_cross_eq_some hsub
  exact ⟨[], wordRule_cross_two_red θ ((bothRed_iff_isRedAt N l).2 h), .nil⟩

lemma LocalRule.exists_wordRule_dotDotComm {p q : ℕ}
    (hsub : toOps? P [.dot q, .dot p] = some osub) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.dot p, .dot q])] y := by
  obtain ⟨q', p', rfl, rfl, rfl⟩ := toOps?_dot_dot_eq_some hsub
  exact ⟨_, wordRule_dot_dot_comm θ N p' q', .cons ⟨rfl, by simp⟩ .nil⟩

lemma LocalRule.exists_wordRule_crossCrossComm {k l : ℕ}
    (hsub : toOps? P [.cross l, .cross k] = some osub)
    (h : k + 1 < l ∨ l + 1 < k) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .cross l])] y := by
  obtain ⟨l', k', rfl, rfl, rfl⟩ := toOps?_cross_cross_eq_some hsub
  exact ⟨_, wordRule_cross_cross_comm θ h, .cons ⟨rfl, by simp⟩ .nil⟩

lemma LocalRule.exists_wordRule_crossDotFarComm {p k : ℕ}
    (hsub : toOps? P [.dot p, .cross k] = some osub) (h : p ≠ k ∧ p ≠ k + 1) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .dot p])] y := by
  obtain ⟨q, l, rfl, rfl, rfl⟩ := toOps?_dot_cross_eq_some hsub
  refine ⟨_, wordRule_cross_dot_far_comm θ (p := q) (k := l) ?_ ?_, .cons ⟨rfl, by simp⟩ .nil⟩ <;>
    rintro rfl <;> simp at h

lemma LocalRule.exists_wordRule_dotSlideLeft {p k : ℕ}
    (hsub : toOps? P [.dot p, .cross k] = some osub)
    (h : p = k ∧ (sameBlackAt N.toList k).isNone = true) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .dot (k + 1)])] y := by
  obtain ⟨q, l, rfl, rfl, rfl⟩ := toOps?_dot_cross_eq_some hsub
  obtain rfl : q = adjLeft l := Fin.ext h.1
  exact ⟨_, wordRule_dot_slide_left θ ((isNone_sameBlackAt_toList_iff N l).1 h.2),
    .cons ⟨rfl, by simp⟩ .nil⟩

lemma LocalRule.exists_wordRule_dotSlideRight {p k : ℕ}
    (hsub : toOps? P [.dot p, .cross k] = some osub)
    (h : p = k + 1 ∧ (sameBlackAt N.toList k).isNone = true) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .dot k])] y := by
  obtain ⟨q, l, rfl, rfl, rfl⟩ := toOps?_dot_cross_eq_some hsub
  obtain rfl : q = adjRight l := Fin.ext h.1
  exact ⟨_, wordRule_dot_slide_right θ ((isNone_sameBlackAt_toList_iff N l).1 h.2),
    .cons ⟨rfl, by simp⟩ .nil⟩

lemma LocalRule.exists_wordRule_dotCrossLeft {k : ℕ} {i : V}
    (hsub : toOps? P [.dot k, .cross k] = some osub) (h : sameBlackAt N.toList k = some i) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .dot (k + 1)]), (θ.r i, [])] y := by
  obtain ⟨q, l, hq, rfl, rfl⟩ := toOps?_dot_cross_eq_some hsub
  obtain rfl : q = adjLeft l := Fin.ext hq
  exact ⟨_, wordRule_dot_cross_left θ ((sameBlackAt_toList_eq_some_iff N l i).1 h),
    .cons ⟨rfl, by simp⟩ (.cons ⟨rfl, rfl⟩ .nil)⟩

lemma LocalRule.exists_wordRule_dotCrossRight {k : ℕ} {i : V}
    (hsub : toOps? P [.dot (k + 1), .cross k] = some osub) (h : sameBlackAt N.toList k = some i) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .dot k]), (-θ.r i, [])] y := by
  obtain ⟨q, l, hq, rfl, rfl⟩ := toOps?_dot_cross_eq_some hsub
  obtain rfl : q = adjRight l := Fin.ext hq
  exact ⟨_, wordRule_dot_cross_right θ ((sameBlackAt_toList_eq_some_iff N l i).1 h),
    .cons ⟨rfl, by simp⟩ (.cons ⟨rfl, rfl⟩ .nil)⟩

lemma LocalRule.exists_wordRule_bigonFar {k k' : ℕ} {i j : V}
    (hsub : toOps? P [.cross k, .cross k'] = some osub) (h : k' = k ∧ i ≠ j ∧ ¬ Γ.Adj i j)
    (hc : atCross N.toList k = some (.black i, .black j)) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), ([] : List RawGen))] y := by
  obtain ⟨rfl, hij, hadj⟩ := h
  obtain ⟨l, rfl, rfl⟩ := toOps?_bigon_eq_some hsub
  exact ⟨_, wordRule_bigon_far θ ((atCross_toList_eq_some_iff N l _ _).1 hc) hij hadj,
    .cons ⟨rfl, rfl⟩ .nil⟩

lemma LocalRule.exists_wordRule_bigonSame {k k' : ℕ}
    (hsub : toOps? P [.cross k, .cross k'] = some osub)
    (h : k' = k ∧ (sameBlackAt N.toList k).isSome = true) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      ([] : List (S × List RawGen)) y := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨l, rfl, rfl⟩ := toOps?_bigon_eq_some hsub
  obtain ⟨i, hi⟩ := (isSome_sameBlackAt_toList_iff N l).1 h
  exact ⟨[], wordRule_bigon_same θ hi, .nil⟩

lemma LocalRule.exists_wordRule_bigonAdjacent {k k' : ℕ} {i j : V}
    (hsub : toOps? P [.cross k, .cross k'] = some osub) (h : k' = k ∧ Γ.Adj i j)
    (hc : atCross N.toList k = some (.black i, .black j)) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [(θ.t ⟨(i, j), h.2⟩, [RawGen.dot k]), (θ.t ⟨(j, i), h.2.symm⟩, [RawGen.dot (k + 1)])] y := by
  obtain ⟨rfl, hij⟩ := h
  obtain ⟨l, rfl, rfl⟩ := toOps?_bigon_eq_some hsub
  exact ⟨_, wordRule_bigon_adjacent θ hij ((atCross_toList_eq_some_iff N l _ _).1 hc),
    .cons ⟨rfl, by simp⟩ (.cons ⟨rfl, by simp⟩ .nil)⟩

lemma LocalRule.exists_wordRule_bigonRedLeft {k : ℕ} {m : Fin numRed} {i : V}
    (hsub : toOps? P [.cross k, .cross k] = some osub)
    (hc : atCross N.toList k = some (.red m, .black i)) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [(θ.u i ^ P.redStrands m i, List.replicate (P.redStrands m i) (RawGen.dot (k + 1)))] y := by
  obtain ⟨l, rfl, rfl⟩ := toOps?_bigon_eq_some hsub
  exact ⟨_, wordRule_bigon_red_left θ ((atCross_toList_eq_some_iff N l _ _).1 hc),
    .cons ⟨rfl, toOps?_replicate (RawGen.toOp?_dot_adjRight l) _⟩ .nil⟩

lemma LocalRule.exists_wordRule_bigonRedRight {k : ℕ} {m : Fin numRed} {i : V}
    (hsub : toOps? P [.cross k, .cross k] = some osub)
    (hc : atCross N.toList k = some (.black i, .red m)) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [(θ.u i ^ P.redStrands m i, List.replicate (P.redStrands m i) (RawGen.dot k))] y := by
  obtain ⟨l, rfl, rfl⟩ := toOps?_bigon_eq_some hsub
  exact ⟨_, wordRule_bigon_red_right θ ((atCross_toList_eq_some_iff N l _ _).1 hc),
    .cons ⟨rfl, toOps?_replicate (RawGen.toOp?_dot_adjLeft l) _⟩ .nil⟩

lemma LocalRule.exists_wordRule_braidAdjacent {a k b : ℕ} {i j i' : V}
    (hsub : toOps? P [.cross a, .cross k, .cross b] = some osub)
    (h : a = k + 1 ∧ b = k + 1 ∧ i' = i ∧ Γ.Adj i j)
    (hc : atBraid N.toList k = some (.black i, .black j, .black i')) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .cross (k + 1), .cross k]),
        (-(θ.r i * θ.t ⟨(i, j), h.2.2.2⟩), [])] y := by
  obtain ⟨rfl, rfl, hi, hij⟩ := h
  subst i'
  obtain ⟨b, rfl, rfl⟩ := toOps?_braid_eq_some hsub
  exact ⟨_, wordRule_braid_adjacent θ ((braidAdjacent_iff_atBraid N b i j).2 ⟨hij, hc⟩),
    .cons ⟨rfl, by simp⟩ (.cons ⟨rfl, rfl⟩ .nil)⟩

lemma LocalRule.exists_wordRule_braidRed {a k b : ℕ} {i i' : V} {m : Fin numRed}
    (hsub : toOps? P [.cross a, .cross k, .cross b] = some osub)
    (h : a = k + 1 ∧ b = k + 1 ∧ i' = i)
    (hc : atBraid N.toList k = some (.black i, .red m, .black i')) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      ((1, [RawGen.cross k, .cross (k + 1), .cross k]) ::
        (List.range (P.redStrands m i)).map fun e => (-(θ.r i * θ.u i ^ P.redStrands m i),
          List.replicate e (RawGen.dot k) ++
            List.replicate (P.redStrands m i - 1 - e) (RawGen.dot (k + 2)))) y := by
  obtain ⟨rfl, rfl, hi⟩ := h
  subst i'
  obtain ⟨b, rfl, rfl⟩ := toOps?_braid_eq_some hsub
  refine ⟨_, wordRule_braid_red θ ((braidRed_iff_atBraid N b m i).2 hc), .cons ⟨rfl, by simp⟩
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 ?_)))⟩
  exact fun e _ => ⟨rfl, toOps?_append_of_eq (toOps?_replicate (by simp) _)
    (toOps?_replicate (by simp) _)⟩

variable [DecidableRel Γ.Adj]

/-- `braidHasCorrection` tests `KLRWObject.BraidHasCorrection` on the strands of an object. -/
lemma braidHasCorrection_toList (M : KLRWObject P) (k : Fin (P.numStrands - 2)) :
    braidHasCorrection (Γ := Γ) M.toList k = true ↔ M.BraidHasCorrection k := by
  rw [KLRWObject.braidHasCorrection_iff, braidHasCorrection, atBraid_toList]
  rcases M.strandSeq (braidLeft k) with i | _ <;> rcases M.strandSeq (braidMid k) with j | _ <;>
    rcases M.strandSeq (braidRight k) with i' | _ <;> simp <;> grind

lemma LocalRule.exists_wordRule_braid {a k b : ℕ}
    (hsub : toOps? P [.cross a, .cross k, .cross b] = some osub)
    (h : a = k + 1 ∧ b = k + 1 ∧ (!braidHasCorrection (Γ := Γ) N.toList k) = true) :
    ∃ y, WordRule θ N osub y ∧ List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2)
      [((1 : S), [RawGen.cross k, .cross (k + 1), .cross k])] y := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨b, rfl, rfl⟩ := toOps?_braid_eq_some hsub
  refine ⟨_, wordRule_braid θ ?_, .cons ⟨rfl, by simp⟩ .nil⟩
  simpa [← braidHasCorrection_toList] using h

/-- **The local rules are sound.** If the rule `rule` rewrites the raw sub-word `sub`, applied at
the object `N`, into the raw combination `rhs`, then `rhs` names the terms of a `WordRule` at `N`
for the moves of `sub`: an instance of a defining relation of the KLRW algebra. -/
theorem LocalRule.exists_wordRule (rule : LocalRule) {sub : List RawGen}
    {rhs : List (S × List RawGen)} (hsub : toOps? P sub = some osub)
    (h : rule.rhs θ P N.toList sub = some rhs) :
    ∃ y, WordRule θ N osub y ∧
      List.Forall₂ (fun t u => t.1 = u.1 ∧ toOps? P t.2 = some u.2) rhs y := by
  generalize hst : N.toList = st at h
  revert hsub h
  fun_cases LocalRule.rhs θ P rule st sub <;> intro hsub h <;>
    simp only [reduceCtorEq, Option.some.injEq] at h <;> subst hst h
  · exact LocalRule.exists_wordRule_dotOnRed θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_crossTwoRed θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_dotDotComm θ N hsub
  · exact LocalRule.exists_wordRule_crossCrossComm θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_crossDotFarComm θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_dotSlideLeft θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_dotSlideRight θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_dotCrossLeft θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_dotCrossRight θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_bigonFar θ N hsub ‹_› ‹_›
  · exact LocalRule.exists_wordRule_bigonSame θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_bigonAdjacent θ N hsub ‹_› ‹_›
  · exact LocalRule.exists_wordRule_bigonRedLeft θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_bigonRedRight θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_braid θ N hsub ‹_›
  · exact LocalRule.exists_wordRule_braidAdjacent θ N hsub ‹_› ‹_›
  · exact LocalRule.exists_wordRule_braidRed θ N hsub ‹_› ‹_›

end Rules

/-! ## Values of raw elements -/

/-- Adding a term to a raw element adds its value. -/
theorem interp_addTerm (t : S × RawWord V numRed) (x : RawElt S V numRed) :
    RawElt.interp θ P (addTerm t x) = t.1 • t.2.interp θ P + RawElt.interp θ P x := by
  induction x with
  | nil => simp [addTerm]
  | cons u x ih =>
    simp only [addTerm]
    split_ifs with hu
    · rw [RawElt.interp_cons, RawElt.interp_cons, add_smul, hu]
      abel
    · rw [RawElt.interp_cons, RawElt.interp_cons, ih]
      abel

section IsZero

variable [DecidableEq S]

/-- A raw element all of whose coefficients vanish is zero. -/
theorem RawElt.interp_eq_zero_of_isZero {x : RawElt S V numRed} (h : RawElt.IsZero x = true) :
    RawElt.interp θ P x = 0 := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    simp only [RawElt.IsZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [RawElt.interp_cons, h.1, zero_smul, zero_add, ih h.2]

end IsZero

/-- Raw words whose source is not an object are zero. -/
lemma interp_map_of_forall_ne {src : List (StrandData V numRed)}
    (h : ¬ ∃ M : KLRWObject P, M.toList = src) (f : List RawGen → List RawGen)
    (x : List (S × List RawGen)) : RawElt.interp θ P (x.map fun t => (t.1, ⟨src, f t.2⟩)) = 0 := by
  refine RawElt.interp_eq_zero θ fun t ht => RawWord.interp_of_forall_ne θ fun M hM => h ⟨M, ?_⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
  exact hM

/-! ## Soundness of a rewriting step -/

variable [DecidableRel Γ.Adj]

/-- **Soundness of one rewriting step on raw words.** If `post` runs from `src` to `st`, `sub` runs
from `st`, and the rule `rule` rewrites `sub` at `st` into `rhs`, then replacing `sub` by `rhs` in
the raw word `pre ++ sub ++ post` started at `src` does not change its value. -/
theorem interp_map_rhs {rule : LocalRule} {src st tgt : List (StrandData V numRed)}
    {pre sub post : List RawGen} {rhs : List (S × List RawGen)}
    (hpost : runGens src post = some st) (hsub : runGens st sub = some tgt)
    (h : rule.rhs θ P st sub = some rhs) :
    RawElt.interp θ P (rhs.map fun t => (t.1, ⟨src, pre ++ t.2 ++ post⟩)) =
      (⟨src, pre ++ sub ++ post⟩ : RawWord V numRed).interp θ P := by
  rcases em (∃ M : KLRWObject P, M.toList = src) with ⟨M, rfl⟩ | hex
  · obtain ⟨opost, hopost, rfl⟩ := (runGens_toList_eq_some_iff M post st).1 hpost
    obtain ⟨osub, hosub, -⟩ := (runGens_toList_eq_some_iff _ sub tgt).1 hsub
    obtain ⟨y, hy, hxy⟩ := LocalRule.exists_wordRule θ _ rule hosub h
    cases hpre : toOps? P pre with
    | none =>
      rw [RawElt.interp_map_append_append_of_toOps?_eq_none θ _ (.inl hpre),
        RawWord.interp_of_toOps?_eq_none θ (by simp [toOps?_append_eq_none_iff, hpre])]
    | some opre => exact WordRule.interp_context θ hpre hosub hopost hy hxy
  · rw [interp_map_of_forall_ne θ hex (fun g => pre ++ g ++ post),
      RawWord.interp_of_forall_ne θ fun M hM => hex ⟨M, hM⟩]

/-- A list is the concatenation of its first `pos` entries, the next `len` entries, and the
rest. -/
lemma _root_.List.take_append_take_drop_append_drop {α : Type*} (l : List α) (pos len : ℕ) :
    l.take pos ++ (l.drop pos).take len ++ l.drop (pos + len) = l := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

/-- **Soundness of `applyAt`.** Applying a local rule inside a raw word does not change its
value. There is no side condition on `w`: if its source is not an object, or one of its
generators is out of range, both sides are `0`. -/
theorem applyAt_sound {rule : LocalRule} {pos len : ℕ} {w : RawWord V numRed}
    {x : RawElt S V numRed} (h : applyAt θ P rule pos len w = some x) :
    RawElt.interp θ P x = w.interp θ P := by
  simp only [applyAt] at h
  split at h
  · simp at h
  · rename_i st hpost
    split at h
    · rename_i tgt rhs hsub hrhs
      split_ifs at h
      cases h
      refine (interp_map_rhs θ hpost hsub hrhs).trans ?_
      rw [List.take_append_take_drop_append_drop]
    · simp at h

/-! ## Soundness of normalization -/

/-- **Soundness of `applySteps`.** Applying a list of steps to the term `t` gives a raw element with
the value of `t`. -/
theorem applySteps_sound {steps : List (ℕ × ℕ × LocalRule)} {t : S × RawWord V numRed}
    {x : RawElt S V numRed} (h : applySteps θ P steps t = some x) :
    RawElt.interp θ P x = t.1 • t.2.interp θ P := by
  induction steps generalizing t x with
  | nil =>
    cases h
    simp
  | cons s steps ih =>
    simp only [applySteps] at h
    split at h
    · simp at h
    · rename_i hs
      cases h
      rw [← applyAt_sound θ hs, RawElt.interp_nil, smul_zero]
    · rename_i u corr hs
      obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [RawElt.interp_append, ih hx', RawElt.interp_smul, ← applyAt_sound θ hs,
        RawElt.interp_cons, smul_add, mul_smul]

variable [DecidableEq S]

/-- **Soundness of the normalization loop.** The result has the value of the work list and the
done list together. -/
theorem interp_normalizeLoop (n : ℕ) (work done : RawElt S V numRed) :
    RawElt.interp θ P (normalizeLoop θ P n work done) =
      RawElt.interp θ P work + RawElt.interp θ P done := by
  fun_induction normalizeLoop θ P n work done with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ _ ht ih => rw [ih, RawElt.interp_cons, ht, zero_smul, zero_add]
  | case4 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ _ ih =>
    rw [ih, interp_addTerm, RawElt.interp_cons]
    abel
  | case5 _ _ _ _ _ _ _ _ hx ih =>
    rw [ih, RawElt.interp_append, applySteps_sound θ hx, RawElt.interp_cons, add_assoc]

/-- **Soundness of normalization.** Straightening does not change the value of a raw element. -/
theorem interp_normalize (fuel : ℕ) (x : RawElt S V numRed) :
    RawElt.interp θ P (normalize θ P fuel x) = RawElt.interp θ P x := by
  rw [normalize, interp_normalizeLoop, RawElt.interp_nil, add_zero]

/-- **Soundness of straightening.** If the raw element `x` straightens to an element all of
whose coefficients vanish, then `x` is zero in the KLRW algebra. -/
theorem interp_eq_zero_of_isZero_normalize {x : RawElt S V numRed} {fuel : ℕ}
    (h : RawElt.IsZero (normalize θ P fuel x) = true) : RawElt.interp θ P x = 0 := by
  rw [← interp_normalize θ fuel x]
  exact RawElt.interp_eq_zero_of_isZero θ h

end KLRW.Straightening
