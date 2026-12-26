/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Basic

/-! # Pairings and minuscule states after a crossing

This file describes how a crossing changes the pairings of the strands of a state, and shows that
far crossings preserve minuscule states. It also lists the configurations of neighbouring strands
that a minuscule state does not have.

## Main statements

* `KLRW.KLRWObject.IsFarCross.pairingBefore_afterCross`: a far crossing does not change the pairing
  of the strands.
* `KLRW.KLRWObject.IsMinusculeBefore.neg_one_le_pairingBefore`: if the first strand is red, then to
  the right of minuscule strands every pairing is at least `-1`. It is `-1` only if there is an
  earlier strand with the same label, followed by strands far from it.
* `KLRW.KLRWObject.IsMinuscule.afterCross`: far crossings preserve minuscule states.
* `KLRW.KLRWObject.IsMinuscule.not_sameBlack`, `KLRW.KLRWObject.IsMinuscule.not_braidAdjacent`,
  `KLRW.KLRWObject.IsMinuscule.not_braidRed`: excluded configurations of neighbours.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

namespace KLRWObject

section PairingBefore

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}

variable [DecidableRel Γ.Adj]

/-- A far crossing does not change the pairing of the strands: the pairing of the strand at `q`
after the crossing is its pairing before the crossing, at its previous position. -/
lemma IsFarCross.pairingBefore_afterCross (hk : M.IsFarCross k) {q : Fin P.numStrands} {i : V}
    (hq : M.strandSeq (adjSwap k q) = .black i) :
    (M.afterCross k).pairingBefore q i = M.pairingBefore (adjSwap k q) i := by
  have hred := hk.not_bothRed
  obtain ⟨a, b, ⟨hL, hR⟩, hne, hadj⟩ := hk
  rcases eq_or_ne q (adjRight k) with rfl | hqR
  · rw [adjSwap_adjRight, hL] at hq
    rw [M.pairingBefore_afterCross_adjRight hred, adjSwap_adjRight, hR, ← StrandData.black.inj hq,
      StrandData.pairing_black_of_far hne.symm (fun h => hadj h.symm), add_zero]
  rw [M.pairingBefore_afterCross_of_ne hqR]
  rcases eq_or_ne q (adjLeft k) with rfl | hqL
  · rw [adjSwap_adjLeft, hR] at hq
    rw [adjSwap_adjLeft, pairingBefore_adjRight, hL, ← StrandData.black.inj hq,
      StrandData.pairing_black_of_far hne hadj, add_zero]
  · rw [adjSwap_apply_of_ne k hqL hqR]

/-- Let `x` be the pairing for `j` to the left of a black strand with label `i`, with `x = 1` if
`i = j`. If `x ≥ -1`, and `x = -1` forces an earlier strand with label `j` followed only by strands
far from `j`, then the same holds one position further to the right. The earlier strand is one of
the strands with the property `C`. -/
lemma neg_one_le_add_pairing {i j : V} {x : ℤ} {C : Fin P.numStrands → Prop}
    (hi : M.strandSeq (adjLeft k) = .black i) (hx : i = j → x = 1) (hC : C (adjLeft k))
    (h : -1 ≤ x ∧ (x = -1 → ∃ q < adjLeft k, C q ∧ M.strandSeq q = .black j ∧
      ∀ s, q < s → s < adjLeft k → ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j)) :
    -1 ≤ x + (StrandData.black i : StrandData V numRed).pairing P j ∧
      (x + (StrandData.black i : StrandData V numRed).pairing P j = -1 →
        ∃ q < adjRight k, C q ∧ M.strandSeq q = .black j ∧
          ∀ s, q < s → s < adjRight k →
            ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j) := by
  have hlt (s : Fin P.numStrands) : s < adjRight k ↔ s < adjLeft k ∨ s = adjLeft k := by
    simp only [Fin.lt_def, Fin.ext_iff, val_adjLeft, val_adjRight]; omega
  rcases eq_or_ne i j with rfl | hij
  · rw [hx rfl, StrandData.pairing_black_self]
    exact ⟨by decide, fun _ => ⟨adjLeft k, (hlt _).2 (.inr rfl), hC, hi, fun s h₁ h₂ =>
      (((hlt s).1 h₂).elim h₁.not_gt h₁.ne').elim⟩⟩
  by_cases hadj : Γ.Adj i j
  · rw [StrandData.pairing_black_of_adj hadj]
    exact ⟨by omega, fun h' => by omega⟩
  rw [StrandData.pairing_black_of_far hij hadj, add_zero]
  refine ⟨h.1, fun h' => ?_⟩
  obtain ⟨q, hq, hCq, hqj, hfar⟩ := h.2 h'
  exact ⟨q, (hlt q).2 (.inl hq), hCq, hqj, fun s h₁ h₂ => ((hlt s).1 h₂).elim (hfar s h₁)
    fun e => ⟨i, e ▸ hi, hij, hadj⟩⟩

namespace IsMinusculeBefore

/-- A crossing to the right of the strands before `p` does not change that they are minuscule. -/
lemma afterCross_of_le (hM : M.IsMinusculeBefore p) (hp : p ≤ adjLeft k) :
    (M.afterCross k).IsMinusculeBefore p := by
  intro q hq hq0
  have hqk : q.val < k.val := hq.trans_le hp
  have hqR : q ≠ adjRight k := Fin.ne_of_val_ne (by rw [val_adjRight]; omega)
  rw [afterCross_strandSeq_of_ne (Fin.ne_of_val_ne hqk.ne) hqR]
  simpa only [M.pairingBefore_afterCross_of_ne hqR] using hM q hq hq0

/-- A far crossing of two strands before `p`, not of the first strand, preserves that the strands
before `p` are minuscule. -/
lemma afterCross_of_isFarCross (hM : M.IsMinusculeBefore p) (hk : M.IsFarCross k)
    (hk0 : 0 < k.val) (hp : adjRight k < p) : (M.afterCross k).IsMinusculeBefore p := by
  intro q hq hq0
  rw [Fin.lt_def, val_adjRight] at hp
  have hval := adjSwap_val k q
  obtain ⟨i, hi, hi1⟩ := hM (adjSwap k q) (by rw [Fin.lt_def] at hq ⊢; split_ifs at hval <;> omega)
    (by split_ifs at hval <;> omega)
  refine ⟨i, ?_, (hk.pairingBefore_afterCross hi).trans hi1⟩
  rw [hk.strandSeq_afterCross, hi]

/-- One step of `neg_one_le_pairingBefore`, past a black strand. -/
lemma neg_one_le_pairingBefore_adjRight {i j : V} (hi : M.strandSeq (adjLeft k) = .black i)
    (hi1 : M.pairingBefore (adjLeft k) i = 1) (hk0 : 0 < k.val)
    (h : -1 ≤ M.pairingBefore (adjLeft k) j ∧ (M.pairingBefore (adjLeft k) j = -1 →
      ∃ q < adjLeft k, 0 < q.val ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < adjLeft k →
        ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j)) :
    -1 ≤ M.pairingBefore (adjRight k) j ∧ (M.pairingBefore (adjRight k) j = -1 →
      ∃ q < adjRight k, 0 < q.val ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < adjRight k →
        ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j) := by
  rw [pairingBefore_adjRight, hi]
  exact neg_one_le_add_pairing (C := fun q => 0 < q.val) hi (fun e => e ▸ hi1) hk0 h

/-- Let the first strand of `M` be red, and let the strands before `p` be minuscule. Then every
simple coroot has pairing at least `-1` with the weight before `p`. If the pairing for `j` is
`-1`, then some strand before `p` is black with label `j`, and all the strands between it and `p`
are black with labels far from `j`. -/
lemma neg_one_le_pairingBefore (hM : M.IsMinusculeBefore p)
    (h0 : ∀ q : Fin P.numStrands, q.val = 0 → (M.strandSeq q).color = .red) (j : V) :
    -1 ≤ M.pairingBefore p j ∧ (M.pairingBefore p j = -1 →
      ∃ q < p, 0 < q.val ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < p →
        ∃ a, M.strandSeq s = .black a ∧ a ≠ j ∧ ¬ Γ.Adj a j) := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p.val with hp | hp
    · rw [M.pairingBefore_of_val_eq_zero hp]
      exact ⟨by decide, fun h => absurd h (by decide)⟩
    obtain ⟨k, rfl⟩ := exists_adjRight_eq hp
    have hlt := adjLeft_lt_adjRight k
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · have := StrandData.pairing_nonneg_of_color_eq_red (P := P) (h0 (adjLeft k) hk) j
      rw [M.pairingBefore_adjRight_of_val_eq_zero hk]
      exact ⟨by omega, fun h => by omega⟩
    obtain ⟨i, hi, hi1⟩ := hM (adjLeft k) hlt hk
    exact neg_one_le_pairingBefore_adjRight hi hi1 hk (ih _ hlt (hM.of_le hlt.le))

end IsMinusculeBefore

end PairingBefore

/-! ## Minuscule states -/

namespace IsMinuscule

section FarCrossings

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable [DecidableRel Γ.Adj] {M : KLRWObject P}

/-- A far crossing of a minuscule state leads to a minuscule state. -/
lemma afterCross (hM : M.IsMinuscule) {k : Fin (P.numStrands - 1)} (hk : M.IsFarCross k) :
    (M.afterCross k).IsMinuscule := by
  obtain ⟨i, j, ⟨hL, hR⟩, -⟩ := id hk
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p i hp => ?_⟩
  · have hk0 : k.val ≠ 0 := fun h => by
      simpa [hL] using hM.color_eq_red_of_val_eq_zero (adjLeft k) h
    rw [hk.strandSeq_afterCross, adjSwap_apply_of_ne k
      (Fin.ne_of_val_ne (by rw [val_adjLeft]; omega))
      (Fin.ne_of_val_ne (by rw [val_adjRight]; omega))]
    exact hM.color_eq_red_of_val_eq_zero p hp
  · rw [hk.strandSeq_afterCross] at hp
    have h₁ : p ≠ adjLeft k := by rintro rfl; simp [hR] at hp
    have h₂ : p ≠ adjRight k := by rintro rfl; simp [hL] at hp
    rw [adjSwap_apply_of_ne k h₁ h₂] at hp
    exact hM.val_eq_zero_or_of_color_eq_red p hp
  · rw [hk.strandSeq_afterCross] at hp
    rw [hk.pairingBefore_afterCross hp, hM.pairingBefore_eq_one _ i hp]

/-- A word of far crossings of a minuscule state leads to a minuscule state. -/
lemma strandGenSeqEnd (hM : M.IsMinuscule) {w : List (Fin (P.numStrands - 1))}
    (hw : M.IsFarWord w) : (strandGenSeqEnd M (w.map .cross)).IsMinuscule := by
  induction w with
  | nil => exact hM
  | cons k w ih => exact (ih hw.1).afterCross hw.2

/-- Two neighbouring black strands of a minuscule state have distinct labels. -/
lemma not_sameBlack (hM : M.IsMinuscule) (k : Fin (P.numStrands - 1)) (i : V) :
    ¬ M.SameBlack k i := by
  rintro ⟨hL, hR⟩
  have h := hM.pairingBefore_eq_one _ i hR
  rw [M.pairingBefore_adjRight, hM.pairingBefore_eq_one _ i hL, hL,
    StrandData.pairing_black_self] at h
  exact absurd h (by decide)

/-- A crossing of a red and a black strand of a minuscule state leads to a violated state, because
a red strand of a minuscule state is the first or the last strand. -/
lemma isViolated_afterCross (hM : M.IsMinuscule) {k : Fin (P.numStrands - 1)}
    (h : (M.strandSeq (adjLeft k)).color ≠ (M.strandSeq (adjRight k)).color) :
    IsViolated (M.afterCross k) := by
  have hL := hM.val_eq_zero_or_of_color_eq_red (adjLeft k)
  have hR := hM.val_eq_zero_or_of_color_eq_red (adjRight k)
  rw [val_adjLeft] at hL
  rw [val_adjRight] at hR
  rcases StrandColor.eq_black_or_eq_red (M.strandSeq (adjLeft k)).color with hc | hc
  · have hred := (StrandColor.eq_black_or_eq_red _).resolve_left (hc ▸ h).symm
    exact .inl ((isRightViolated_afterCross_iff_of_add_two_eq M (by have := hR hred; omega)).2 hc)
  · have hblack := (StrandColor.eq_black_or_eq_red _).resolve_right (hc ▸ h).symm
    exact .inr ((isLeftViolated_afterCross_iff_of_eq_zero M (by have := hL hc; omega)).2 hblack)

end FarCrossings

section Braids

variable [DecidableRel Γ.Adj] {numRed : ℕ} {P : KLRWStructure Γ numRed} {X : KLRWObject P}

/-- A minuscule state has no neighbouring black strands labeled `i`, `j`, `i` with `i` and `j`
adjacent. -/
lemma not_braidAdjacent (hX : X.IsMinuscule) (k : Fin (P.numStrands - 2)) (i j : V) :
    ¬ X.BraidAdjacent k i j := by
  rintro ⟨hadj, h₁, h₂, h₃⟩
  have hL := X.pairingBefore_adjRight (braidCrossLeft k) i
  have hR := X.pairingBefore_adjRight (braidCrossRight k) i
  rw [adjRight_braidCrossLeft, adjLeft_braidCrossLeft,
    hX.pairingBefore_eq_one _ i h₁, h₁, StrandData.pairing_black_self] at hL
  rw [adjRight_braidCrossRight, adjLeft_braidCrossRight, hX.pairingBefore_eq_one _ i h₃, h₂,
    StrandData.pairing_black_of_adj hadj.symm, hL] at hR
  exact absurd hR (by decide)

/-- A minuscule state has no red strand between two black strands. -/
lemma not_braidRed (hX : X.IsMinuscule) (k : Fin (P.numStrands - 2)) (m : Fin numRed) (i : V) :
    ¬ X.BraidRed k m i := by
  intro h
  have hmid := hX.val_eq_zero_or_of_color_eq_red (braidMid k) (by rw [h.2.1]; rfl)
  rw [val_braidMid] at hmid
  omega

end Braids

end IsMinuscule

end KLRWObject

end KLRW
