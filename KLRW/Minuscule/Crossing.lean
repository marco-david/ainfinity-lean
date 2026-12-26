/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.NormalWord

/-! # Positions and strands at a crossing

General facts about adjacent positions, and about the strands of an object after one crossing, after
a word, or after the crossings of a braid. They hold for every object of a KLRW structure.

## Main statements

* `KLRW.exists_adjRight_eq`: every position except the first one is the right strand of a crossing.
* `KLRW.KLRWObject.AtCross.afterCross`: the strands after a crossing whose right strand is black.
* `KLRW.KLRWObject.strandSeq_strandGenSeqEnd_of_forall`: a word whose crossings are away from a
  position keeps the strand at this position.
* `KLRW.KLRWObject.AtBraid.not_braidHasCorrection`: a braid without a correction term.
* `KLRW.KLRWObject.atBraid_afterCross_afterCross_of_black`: the strands after the black strand at
  the left of a braid has crossed the other two.
-/

@[expose] public section

namespace KLRW

/-! ## Adjacent positions -/

/-- The left strand of a crossing is to the left of its right strand. -/
lemma adjLeft_lt_adjRight {n : ℕ} (k : Fin (n - 1)) : adjLeft k < adjRight k :=
  Nat.lt_succ_self k.val

/-- Different crossings have different right strands. -/
lemma adjRight_injective {n : ℕ} : Function.Injective (adjRight : Fin (n - 1) → Fin n) :=
  fun k k' h => Fin.ext (by simpa [Fin.ext_iff] using h)

/-- Every position except the first one is the right strand of a crossing. -/
lemma exists_adjRight_eq {n : ℕ} {p : Fin n} (hp : 0 < p.val) :
    ∃ k : Fin (n - 1), adjRight k = p :=
  ⟨⟨p.val - 1, by omega⟩, Fin.ext (Nat.sub_add_cancel hp)⟩

section Positions

variable {n : ℕ} {k l : Fin (n - 1)}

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

/-! ## Labels -/

/-- A black strand has a label. -/
lemma StrandData.exists_eq_black {V : Type*} {n : ℕ} {d : StrandData V n} (h : d.color = .black) :
    ∃ i, d = .black i := by
  cases d with
  | black i => exact ⟨i, rfl⟩
  | red m => cases h

/-! ## The strands after a crossing -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

section OneCrossing

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}

/-- A crossing does not move the strands to its right. -/
lemma afterCross_strandSeq_of_lt (h : adjRight k < p) :
    (M.afterCross k).strandSeq p = M.strandSeq p :=
  have hk : adjLeft k < p := (adjLeft_lt_adjRight k).trans h
  afterCross_strandSeq_of_ne hk.ne' h.ne'

/-- After a crossing whose right strand is black, this strand is the left one. -/
lemma afterCross_strandSeq_adjLeft {j : V} (h : M.strandSeq (adjRight k) = .black j) :
    (M.afterCross k).strandSeq (adjLeft k) = .black j := by
  rw [M.afterCross_strandSeq (by simp [BothRed, h]), Function.comp_apply, adjSwap_adjLeft, h]

/-- A crossing whose right strand is black exchanges its two strands. -/
lemma AtCross.afterCross {d : StrandData V numRed} {j : V} (h : M.AtCross k d (.black j)) :
    (M.afterCross k).AtCross k (.black j) d := by
  have hred : ¬ M.BothRed k := by simp [BothRed, h.2]
  simp [AtCross, M.afterCross_strandSeq hred, h.1, h.2]

end OneCrossing

variable {M : KLRWObject P} {k l : Fin (P.numStrands - 1)}

/-- Whether a crossing crosses two red strands depends only on the two strands. -/
lemma bothRed_congr {M' : KLRWObject P}
    (hl : M.strandSeq (adjLeft k) = M'.strandSeq (adjLeft l))
    (hr : M.strandSeq (adjRight k) = M'.strandSeq (adjRight l)) :
    M.BothRed k ↔ M'.BothRed l := by
  simp only [BothRed, hl, hr]

/-- A crossing at `l` does not change whether the strands at a distant crossing `k` are black with
the label `i`. -/
lemma sameBlack_afterCross_of_far {i : V} (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    (M.afterCross l).SameBlack k i ↔ M.SameBlack k i := by
  simp only [SameBlack, AtCross, afterCross_strandSeq_apply, adjSwap_adjLeft_of_far h,
    adjSwap_adjRight_of_far h, ite_self]

/-- A word none of whose crossings involves the position `q` keeps the strand at `q`. -/
lemma strandSeq_strandGenSeqEnd_of_forall {W : KLRWObject P} {q : Fin P.numStrands}
    {ops : List (StrandGenOp P)} (h : ∀ k, .cross k ∈ ops → k.val + 1 < q.val ∨ q.val < k.val) :
    (strandGenSeqEnd W ops).strandSeq q = W.strandSeq q := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have ih' := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    cases op with
    | dot p => exact ih'
    | idem => exact ih'
    | cross k =>
      have hk := h k List.mem_cons_self
      rw [strandGenSeqEnd_cons, StrandGenOp.apply_cross, afterCross_strandSeq_apply,
        adjSwap_apply_of_ne k, ite_self, ih'] <;>
        simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight] <;> omega

/-! ## The strands at a braid -/

/-- A braid whose outer strands are different has no correction term. -/
lemma not_braidHasCorrection_of_ne {b : Fin (P.numStrands - 2)}
    (h : M.strandSeq (braidLeft b) ≠ M.strandSeq (braidRight b)) : ¬ M.BraidHasCorrection b := by
  rintro (⟨i, j, -, h₁, -, h₂⟩ | ⟨m, i, h₁, -, h₂⟩) <;> exact h (h₁.trans h₂.symm)

/-- A braid has no correction term if, whenever its outer strands have the same label `i`, its
middle strand is black with a label that is not adjacent to `i`. -/
lemma AtBraid.not_braidHasCorrection {N : KLRWObject P} {b : Fin (P.numStrands - 2)}
    {d₁ d₂ d₃ : StrandData V numRed} (hN : N.AtBraid b d₁ d₂ d₃)
    (h : ∀ i, d₃ = .black i → d₁ = .black i → ∃ j, d₂ = .black j ∧ ¬ Γ.Adj i j) :
    ¬ N.BraidHasCorrection b := by
  obtain ⟨rfl, rfl, rfl⟩ := hN
  rintro (⟨i, j, hij, h₁, h₂, h₃⟩ | ⟨m, i, h₁, h₂, h₃⟩) <;>
    obtain ⟨j', hj', hn⟩ := h i h₃ h₁
  · exact hn (StrandData.black.inj (hj'.symm.trans h₂) ▸ hij)
  · simp [h₂] at hj'

/-- The object after the three crossings of a braid, for two adjacent crossings `k` and `l` in
either order. -/
lemma afterCross_braid_of_adjacent (M : KLRWObject P)
    (h : l.val + 1 = k.val ∨ k.val + 1 = l.val) :
    ((M.afterCross l).afterCross k).afterCross l =
      ((M.afterCross k).afterCross l).afterCross k := by
  rcases h with h | h <;> obtain ⟨b, rfl, rfl⟩ := exists_braidCross_eq h
  · exact M.afterCross_braid b
  · exact (M.afterCross_braid b).symm

section BlackAtBraid

variable {N : KLRWObject P} {b : Fin (P.numStrands - 2)}

/-- The black strand at the left position of a braid crosses the middle strand. -/
lemma atBraid_afterCross_left_of_black
    (hb : (N.strandSeq (braidLeft b)).color = .black) :
    (N.afterCross (braidCrossLeft b)).AtBraid b (N.strandSeq (braidMid b))
      (N.strandSeq (braidLeft b)) (N.strandSeq (braidRight b)) :=
  AtBraid.afterCross_left_of_not_bothRed ⟨rfl, rfl, rfl⟩ (by simp [BothRed, hb])

/-- The black strand at the middle position of a braid crosses the right strand. -/
lemma atBraid_afterCross_right_of_black
    (hb : (N.strandSeq (braidMid b)).color = .black) :
    (N.afterCross (braidCrossRight b)).AtBraid b (N.strandSeq (braidLeft b))
      (N.strandSeq (braidRight b)) (N.strandSeq (braidMid b)) :=
  AtBraid.afterCross_right_of_not_bothRed ⟨rfl, rfl, rfl⟩ (by simp [BothRed, hb])

/-- The black strand at the left position of a braid crosses the middle and the right strand. -/
lemma atBraid_afterCross_afterCross_of_black
    (hb : (N.strandSeq (braidLeft b)).color = .black) :
    ((N.afterCross (braidCrossLeft b)).afterCross (braidCrossRight b)).AtBraid b
      (N.strandSeq (braidMid b)) (N.strandSeq (braidRight b)) (N.strandSeq (braidLeft b)) := by
  obtain ⟨h₁, h₂, h₃⟩ := atBraid_afterCross_left_of_black hb
  simpa only [h₁, h₂, h₃] using atBraid_afterCross_right_of_black
    (N := N.afterCross (braidCrossLeft b)) (b := b) (by rw [h₂, hb])

end BlackAtBraid

end KLRWObject

/-- The three crossings of a braid lead to the same state in both orders. -/
lemma strandGenSeqEnd_braid (M : KLRWObject P) (b : Fin (P.numStrands - 2)) :
    strandGenSeqEnd M [.cross (braidCrossRight b), .cross (braidCrossLeft b),
        .cross (braidCrossRight b)] =
      strandGenSeqEnd M [.cross (braidCrossLeft b), .cross (braidCrossRight b),
        .cross (braidCrossLeft b)] :=
  (M.afterCross_braid b).symm

end KLRW
