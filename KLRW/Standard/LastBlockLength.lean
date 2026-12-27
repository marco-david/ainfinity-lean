/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Basic

/-! # The number of black strands of the last block

The last block of a state consists of its last red strand and the black strands to the right of it.
The number of these black strands is the degree of the summand of the state in the complex of
standard modules (`KLRW/Standard/GradedExact.lean`).

## Main definitions

* `KLRW.KLRWObject.lastBlockLength Y`: the number of black strands of `Y` to the right of its last
  red strand.

## Main statements

* `KLRW.KLRWObject.IsLastRed.lastBlockLength_eq`: the degree is determined by the position of the
  last red strand.
* `KLRW.KLRWObject.IsFarReachable.lastBlockLength_eq`: the states of a far class have the same
  degree.
* `KLRW.KLRWObject.lastBlockLength_pos_iff`: the degree is positive if and only if the last strand
  is black.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

namespace KLRWObject

variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {W Y : KLRWObject P}
variable {a ℓ : Fin P.numStrands}

/-- The number of black strands of `Y` to the right of its last red strand: the number of black
strands of the last block. It is the degree of the summand of `Y` in the complex of standard
modules. -/
def lastBlockLength (Y : KLRWObject P) : ℕ :=
  (Finset.univ.filter fun p => (Y.strandSeq p).color = .black ∧ Y.redBlock p = numRed).card

/-- If the last red strand is at the position `a`, all strands to the right of `a` are counted. -/
theorem IsLastRed.lastBlockLength_eq (ha : Y.IsLastRed a) :
    Y.lastBlockLength = P.numStrands - 1 - a := by
  rw [← Fin.card_Ioi, lastBlockLength]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
  refine ⟨fun ⟨hp, hb⟩ => ?_, fun h => ⟨ha.2 p h, ?_⟩⟩
  · by_contra! h
    obtain rfl | h := h.eq_or_lt
    · simp [ha.1] at hp
    · exact ((redBlock_lt_of_color_eq_red h ha.1).trans_le (Y.redBlock_le a)).ne hb
  · rw [redBlock_eq_of_le ha.2 h.le, redBlock_eq_numRed ha.2]

/-- **The states of a far class have the same degree.** -/
theorem IsFarReachable.lastBlockLength_eq (h : W.IsFarReachable Y) :
    W.lastBlockLength = Y.lastBlockLength := by
  simp only [lastBlockLength, h.color_eq, h.redBlock_eq]

/-- The chosen state of a far class has the degree of the states of the class. -/
lemma lastBlockLength_farRep (Y : KLRWObject P) :
    Y.farRep.lastBlockLength = Y.lastBlockLength :=
  Y.isFarReachable_farRep.lastBlockLength_eq

/-- The degree is at most the number of black strands. -/
lemma lastBlockLength_le (Y : KLRWObject P) :
    Y.lastBlockLength ≤ BasisSpan.height P.blackStrands := by
  rw [← Y.content_eq, height_content]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)

/-- The degree is positive if and only if the last strand is black. -/
theorem lastBlockLength_pos_iff (hℓ : ℓ.val + 1 = P.numStrands) :
    0 < Y.lastBlockLength ↔ (Y.strandSeq ℓ).color = .black := by
  refine Finset.card_pos.trans ⟨fun ⟨p, hp⟩ => ?_, fun h => ⟨ℓ, ?_⟩⟩
  · obtain ⟨hp, hb⟩ := (Finset.mem_filter.1 hp).2
    refine (StrandColor.eq_black_or_eq_red _).resolve_right fun hr => ?_
    obtain rfl | h := (Fin.le_def.2 (by omega) : p ≤ ℓ).eq_or_lt
    · simp [hr] at hp
    · exact ((redBlock_lt_of_color_eq_red h hr).trans_le (Y.redBlock_le ℓ)).ne hb
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, h, Y.redBlock_last hℓ⟩

end KLRWObject

end KLRW
