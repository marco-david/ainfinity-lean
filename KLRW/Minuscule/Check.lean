/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Basic
public import KLRW.Straightening.Interpretation

/-! # Checking that a state is minuscule

A state given as a list of strands is minuscule if a computation on the list says so. The
computation is small enough for the kernel, so a concrete state is shown to be minuscule by
`decide +kernel`, with no compiled evaluation.

## Main definitions

* `KLRW.Straightening.RawState.pairingBefore P st p j`: the pairing `⟨αⱼ^∨, μ⟩` with the weight
  `μ` of the first `p` strands of the list `st`.
* `KLRW.Straightening.RawState.isMinuscule P st`: the first entry of `st` is red, a red entry is
  the first or the last one, and every black strand has pairing `1` with the weight of the strands
  before it.

## Main statements

* `KLRW.KLRWObject.pairingBefore_eq_rawState`: the pairing of an object is the pairing of its
  list of strands.
* `KLRW.KLRWObject.isMinuscule_iff_rawState`: an object is minuscule if and only if its list of
  strands passes the check.
* `KLRW.KLRWObject.isMinuscule_ofList`: the object of a list that passes the check is minuscule.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} (P : KLRWStructure Γ numRed)

namespace Straightening.RawState

omit [Fintype V] in
/-- The pairing `⟨αⱼ^∨, μ⟩` of the simple coroot of `j` with the weight `μ` of the first `p`
strands of the list `st`. -/
def pairingBefore (st : List (StrandData V numRed)) (p : ℕ) (j : V) : ℤ :=
  ((st.take p).map (StrandData.pairing P j)).sum

omit [Fintype V] in
/-- The check that the entry of `st` at the position `p` is as in a minuscule state: a red
strand at the first or the last position, or a black strand that is not at the first position and
has pairing `1` with the weight of the strands before it. -/
def isMinusculeAt (st : List (StrandData V numRed)) (p : ℕ) : Bool :=
  match st[p]? with
  | some (.black i) => decide (p ≠ 0 ∧ pairingBefore P st p i = 1)
  | some (.red _) => decide (p = 0 ∨ p + 1 = st.length)
  | none => true

omit [Fintype V] in
/-- The check that a list of strands is a minuscule state: the first entry is red, a red
entry is the first or the last one, and every black strand has pairing `1` with the weight of the
strands before it. -/
def isMinuscule (st : List (StrandData V numRed)) : Bool :=
  (List.range st.length).all (isMinusculeAt P st)

end Straightening.RawState

open Straightening

namespace KLRWObject

variable {P} (M : KLRWObject P)

/-- The pairing at the position `p + 1` is the pairing at `p` plus the pairing of the strand at
`p`. -/
lemma pairingBefore_succ {p : ℕ} (hp : p + 1 < P.numStrands) (j : V) :
    M.pairingBefore ⟨p + 1, hp⟩ j =
      M.pairingBefore ⟨p, by omega⟩ j + (M.strandSeq ⟨p, by omega⟩).pairing P j :=
  M.pairingBefore_adjRight ⟨p, by omega⟩ j

/-- The pairing of an object is the pairing of its list of strands. -/
lemma pairingBefore_eq_rawState (p : Fin P.numStrands) (j : V) :
    M.pairingBefore p j = RawState.pairingBefore P M.toList p.val j := by
  obtain ⟨p, hp⟩ := p
  induction p with
  | zero => simp [M.pairingBefore_of_val_eq_zero, RawState.pairingBefore]
  | succ p ih =>
    rw [M.pairingBefore_succ hp, ih (by omega), RawState.pairingBefore, RawState.pairingBefore,
      List.map_take, List.map_take, List.sum_take_succ _ _ (by simpa using by omega)]
    simp

/-- The list of strands of an object passes the check at the position `p` if and only if the
three conditions of `IsMinuscule` hold at `p`. -/
lemma isMinusculeAt_toList_iff (p : Fin P.numStrands) :
    RawState.isMinusculeAt P M.toList p.val = true ↔
      (p.val = 0 → (M.strandSeq p).color = .red) ∧
        ((M.strandSeq p).color = .red → p.val = 0 ∨ p.val + 1 = P.numStrands) ∧
          ∀ i, M.strandSeq p = .black i → M.pairingBefore p i = 1 := by
  rw [RawState.isMinusculeAt, M.getElem?_toList_fin, M.length_toList]
  rcases hs : M.strandSeq p with i | m
  · simp [← M.pairingBefore_eq_rawState]
  · simp

/-- An object is minuscule if and only if its list of strands passes the check. -/
theorem isMinuscule_iff_rawState :
    M.IsMinuscule ↔ RawState.isMinuscule P M.toList = true := by
  rw [RawState.isMinuscule, List.all_eq_true, M.length_toList]
  refine ⟨fun h p hp => ?_, fun h => ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩⟩
  · exact (M.isMinusculeAt_toList_iff ⟨p, List.mem_range.1 hp⟩).2
      ⟨h.color_eq_red_of_val_eq_zero _, h.val_eq_zero_or_of_color_eq_red _,
        h.pairingBefore_eq_one _⟩
  · exact ((M.isMinusculeAt_toList_iff p).1 (h p (List.mem_range.2 p.2))).1
  · exact ((M.isMinusculeAt_toList_iff p).1 (h p (List.mem_range.2 p.2))).2.1
  · exact ((M.isMinusculeAt_toList_iff p).1 (h p (List.mem_range.2 p.2))).2.2

/-- The object of a list of strands that passes the check is minuscule. -/
theorem isMinuscule_ofList {st : List (StrandData V numRed)}
    (hv : RawState.isValid P st = true) (h : RawState.isMinuscule P st = true) :
    (ofList st hv).IsMinuscule :=
  (isMinuscule_iff_rawState _).2 (by rwa [toList_ofList])

end KLRWObject

end KLRW
