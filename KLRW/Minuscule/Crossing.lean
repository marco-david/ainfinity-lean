/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations

/-! # Positions and strands at a crossing

General facts about adjacent positions, and about the strands of an object after one crossing or
after the crossings of a braid. They hold for every object of a KLRW structure.

## Main statements

* `KLRW.exists_adjRight_eq`: every position except the first one is the right strand of a crossing.
* `KLRW.exists_braidCross_eq`: two adjacent crossings are the two crossings of a braid.
* `KLRW.KLRWObject.afterCross_strandSeq_of_ne`: a crossing does not move the other strands.
* `KLRW.KLRWObject.AtBraid.afterCross_left_of_not_bothRed`,
  `KLRW.KLRWObject.AtBraid.afterCross_right_of_not_bothRed`: the strands at a braid after one of its
  crossings.
-/

@[expose] public section

namespace KLRW

/-! ## Adjacent positions -/

/-- Every position except the first one is the right strand of a crossing. -/
lemma exists_adjRight_eq {n : ℕ} {p : Fin n} (hp : 0 < p.val) :
    ∃ k : Fin (n - 1), adjRight k = p :=
  ⟨⟨p.val - 1, by omega⟩, Fin.ext (Nat.sub_add_cancel hp)⟩

section Positions

variable {n : ℕ} {k l : Fin (n - 1)}

/-- Two adjacent crossings are the two crossings of a braid. -/
lemma exists_braidCross_eq (h : l.val + 1 = k.val) :
    ∃ b : Fin (n - 2), braidCrossLeft b = l ∧ braidCrossRight b = k :=
  ⟨⟨l.val, by omega⟩, rfl, Fin.ext h⟩

/-- The swaps at two adjacent crossings `l` and `k` move the left position of `l` to the left
position of `k`. -/
lemma adjSwap_adjSwap_adjLeft (h : l.val + 1 = k.val ∨ k.val + 1 = l.val) :
    adjSwap l (adjSwap k (adjLeft l)) = adjLeft k := by
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h <;>
    simp [adjSwap_braid_apply]

/-- The swaps at two adjacent crossings `l` and `k` move the right position of `l` to the right
position of `k`. -/
lemma adjSwap_adjSwap_adjRight (h : l.val + 1 = k.val ∨ k.val + 1 = l.val) :
    adjSwap l (adjSwap k (adjRight l)) = adjRight k := by
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h <;>
    simp [adjSwap_braid_apply]

end Positions

/-! ## The strands after a crossing -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

section OneCrossing

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}

/-- A crossing does not move the other strands. -/
lemma afterCross_strandSeq_of_ne (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) :
    (M.afterCross k).strandSeq p = M.strandSeq p := by
  rw [afterCross_strandSeq_apply, adjSwap_apply_of_ne k h₁ h₂, ite_self]

/-- A crossing does not move the strands to its right. -/
lemma afterCross_strandSeq_of_lt (h : adjRight k < p) :
    (M.afterCross k).strandSeq p = M.strandSeq p :=
  have hk : adjLeft k < p := (Nat.lt_succ_self k.val).trans h
  afterCross_strandSeq_of_ne hk.ne' h.ne'

/-- After a crossing whose right strand is black, this strand is the left one. -/
lemma afterCross_strandSeq_adjLeft {j : V} (h : M.strandSeq (adjRight k) = .black j) :
    (M.afterCross k).strandSeq (adjLeft k) = .black j := by
  rw [M.afterCross_strandSeq (by simp [BothRed, h]), Function.comp_apply, adjSwap_adjLeft, h]

end OneCrossing

variable {M : KLRWObject P} {k l : Fin (P.numStrands - 1)}

/-- Whether a crossing crosses two red strands depends only on the two strands. -/
lemma bothRed_congr {M' : KLRWObject P}
    (hl : M.strandSeq (adjLeft k) = M'.strandSeq (adjLeft l))
    (hr : M.strandSeq (adjRight k) = M'.strandSeq (adjRight l)) :
    M.BothRed k ↔ M'.BothRed l := by
  simp only [BothRed, hl, hr]

/-! ## The strands at a braid -/

/-- A braid whose outer strands are different has no correction term. -/
lemma not_braidHasCorrection_of_ne {b : Fin (P.numStrands - 2)}
    (h : M.strandSeq (braidLeft b) ≠ M.strandSeq (braidRight b)) : ¬ M.BraidHasCorrection b := by
  rintro (⟨i, j, -, h₁, -, h₂⟩ | ⟨m, i, h₁, -, h₂⟩) <;> exact h (h₁.trans h₂.symm)

/-- The object after the three crossings of a braid, for two adjacent crossings `k` and `l` in
either order. -/
lemma afterCross_braid_of_adjacent (M : KLRWObject P)
    (h : l.val + 1 = k.val ∨ k.val + 1 = l.val) :
    ((M.afterCross l).afterCross k).afterCross l =
      ((M.afterCross k).afterCross l).afterCross k := by
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h
  · exact M.afterCross_braid b
  · exact (M.afterCross_braid b).symm

/-- Crossing the left two strands of a braid, if they are not both red. -/
lemma AtBraid.afterCross_left_of_not_bothRed {k : Fin (P.numStrands - 2)}
    {a b c : StrandData V numRed} (h : M.AtBraid k a b c)
    (hk : ¬ M.BothRed (braidCrossLeft k)) :
    (M.afterCross (braidCrossLeft k)).AtBraid k b a c := by
  simpa [AtBraid, M.afterCross_strandSeq hk, adjSwap_braid_apply] using ⟨h.2.1, h.1, h.2.2⟩

/-- Crossing the right two strands of a braid, if they are not both red. -/
lemma AtBraid.afterCross_right_of_not_bothRed {k : Fin (P.numStrands - 2)}
    {a b c : StrandData V numRed} (h : M.AtBraid k a b c)
    (hk : ¬ M.BothRed (braidCrossRight k)) :
    (M.afterCross (braidCrossRight k)).AtBraid k a c b := by
  simpa [AtBraid, M.afterCross_strandSeq hk, adjSwap_braid_apply] using ⟨h.1, h.2.2, h.2.1⟩

end KLRWObject

end KLRW
