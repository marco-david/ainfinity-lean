/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.WordRelations

/-! # The strands at a crossing and at a braid

Facts about the positions and the strands of an object at one crossing, at two distant crossings
and at a braid, and about the ends of the words in the relations of the KLRW algebra. They are
used to compute the operators of these words in the polynomial representation
(`KLRW/PolynomialRep/WordAction.lean`, `KLRW/PolynomialRep/Relations.lean`).
-/

@[expose] public section

namespace KLRW

/-! ## Positions -/

/-- The positions of two distant crossings are distinct. -/
lemma adj_positions_ne_of_far {n : ℕ} {k l : Fin (n - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    adjLeft k ≠ adjLeft l ∧ adjLeft k ≠ adjRight l ∧ adjRight k ≠ adjLeft l ∧
      adjRight k ≠ adjRight l := by
  simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]
  omega

/-- The positions of a braid are distinct. -/
lemma braid_positions_ne {n : ℕ} (k : Fin (n - 2)) :
    braidLeft k ≠ braidMid k ∧ braidLeft k ≠ braidRight k ∧ braidMid k ≠ braidRight k := by
  simp [Fin.ext_iff]

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed}

/-! ## Strands after a crossing -/

section Strands

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- After a crossing that is not red–red, the right strand is on the left. -/
lemma strandSeq_afterCross_adjLeft (h : ¬ M.BothRed k) :
    (M.afterCross k).strandSeq (adjLeft k) = M.strandSeq (adjRight k) := by
  rw [KLRWObject.afterCross_strandSeq_apply, ite_eq_right h, adjSwap_adjLeft]

/-- After a crossing that is not red–red, the left strand is on the right. -/
lemma strandSeq_afterCross_adjRight (h : ¬ M.BothRed k) :
    (M.afterCross k).strandSeq (adjRight k) = M.strandSeq (adjLeft k) := by
  rw [KLRWObject.afterCross_strandSeq_apply, ite_eq_right h, adjSwap_adjRight]

/-- A crossing does not move the other strands. -/
lemma strandSeq_afterCross_of_ne {p : Fin P.numStrands} (hl : p ≠ adjLeft k)
    (hr : p ≠ adjRight k) : (M.afterCross k).strandSeq p = M.strandSeq p :=
  KLRWObject.afterCross_strandSeq_of_ne hl hr

/-- Two strands crossing at `k` that are not both red, nor black with the same label, are
distinct. -/
lemma strandSeq_adjLeft_ne (h : ∀ i, ¬ M.SameBlack k i) (hr : ¬ M.BothRed k) :
    M.strandSeq (adjLeft k) ≠ M.strandSeq (adjRight k) := by
  intro e
  cases hd : M.strandSeq (adjLeft k) with
  | black i => exact h i ⟨hd, e ▸ hd⟩
  | red m => exact hr ⟨by rw [hd]; rfl, by rw [← e, hd]; rfl⟩

/-- A crossing whose left strand is black is not red–red. -/
lemma not_bothRed_of_atCross_black_left {k : Fin (P.numStrands - 1)} {i : V}
    {d : StrandData V numRed} (h : M.AtCross k (.black i) d) : ¬ M.BothRed k := fun hr => by
  simpa [h.1] using hr.1

end Strands

/-! ## Strands of a braid -/

section BraidStrands

variable {M : KLRWObject P} {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}

/-- The left crossing of a braid of `a`, `b`, `c` is red–red iff `a` and `b` are red. -/
lemma bothRed_braidCrossLeft_iff (h : M.AtBraid k a b c) :
    M.BothRed (braidCrossLeft k) ↔ a.color = .red ∧ b.color = .red := by
  rw [KLRWObject.BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, h.1, h.2.1]

/-- The right crossing of a braid of `a`, `b`, `c` is red–red iff `b` and `c` are red. -/
lemma bothRed_braidCrossRight_iff (h : M.AtBraid k a b c) :
    M.BothRed (braidCrossRight k) ↔ b.color = .red ∧ c.color = .red := by
  rw [KLRWObject.BothRed, adjLeft_braidCrossRight, adjRight_braidCrossRight, h.2.1, h.2.2]

/-- Crossing the left two strands of a braid. -/
lemma atBraid_afterCross_left (h : M.AtBraid k a b c) (hab : ¬ M.BothRed (braidCrossLeft k)) :
    (M.afterCross (braidCrossLeft k)).AtBraid k b a c :=
  h.afterCross_left_of_not_bothRed hab

/-- Crossing the right two strands of a braid. -/
lemma atBraid_afterCross_right (h : M.AtBraid k a b c) (hbc : ¬ M.BothRed (braidCrossRight k)) :
    (M.afterCross (braidCrossRight k)).AtBraid k a c b :=
  h.afterCross_right_of_not_bothRed hbc

end BraidStrands

/-! ## The ends of words -/

section Ends

variable {M : KLRWObject P}

/-- Crossing twice returns to the start. -/
@[simp] lemma strandGenSeqEnd_cross_cross (k : Fin (P.numStrands - 1)) :
    strandGenSeqEnd M [.cross k, .cross k] = M :=
  M.afterCross_afterCross k

/-- The end of the braid word `[L, R, L]`. -/
lemma strandGenSeqEnd_braid_left (k : Fin (P.numStrands - 2)) :
    strandGenSeqEnd M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
        (braidCrossLeft k) :=
  rfl

/-- The braid word `[R, L, R]` ends where `[L, R, L]` ends. -/
lemma strandGenSeqEnd_braid_right (k : Fin (P.numStrands - 2)) :
    strandGenSeqEnd M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] =
      ((M.afterCross (braidCrossLeft k)).afterCross (braidCrossRight k)).afterCross
        (braidCrossLeft k) :=
  (M.afterCross_braid k).symm

end Ends

end KLRW
