/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.FarClass

/-! # Cycles of far crossings

The word `cycleWord s m` moves the strand at the position `m` to the left to the position `s`, and
its reverse moves the strand at `s` to the right to `m`. This file shows when such a cycle is a word
of far crossings, and describes the strands after a far cycle to the right.

## Main statements

* `KLRW.KLRWObject.isFarWord_cycleWord_iff`, `KLRW.KLRWObject.isFarWord_reverse_cycleWord_iff`: the
  cycle that moves a strand to the left, or to the right, is a far word if and only if the strand is
  far from the strands that it crosses.
* `KLRW.KLRWObject.exists_isFarReachable_strandSeq_eq`: a strand moves to the right by far crossings
  across strands that are far from it.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

/-! ## The cycle that moves a strand to the right -/

section ReverseCycle

variable {p q : Fin P.numStrands} {W : KLRWObject P} {s m : Fin P.numStrands}

/-- After the far cycle, the strand from the position `s` is at the position `m`. -/
lemma strandSeq_reverse_cycleWord_right (hsm : s ≤ m)
    (hw : W.IsFarWord (cycleWord s m).reverse) :
    (strandGenSeqEnd W ((cycleWord s m).reverse.map .cross)).strandSeq m = W.strandSeq s := by
  simpa only [wordPerm_reverse_cycleWord_left hsm] using hw.strandSeq_wordPerm s

/-- After the far cycle, a position `p` with `s ≤ p < m` holds the strand from the position
`q = p + 1`. -/
lemma strandSeq_reverse_cycleWord_of_lt (hsp : s ≤ p) (hq : p.val + 1 = q.val) (hqm : q ≤ m)
    (hw : W.IsFarWord (cycleWord s m).reverse) :
    (strandGenSeqEnd W ((cycleWord s m).reverse.map .cross)).strandSeq p = W.strandSeq q := by
  have hsq : s < q := Fin.lt_def.2 (by omega)
  have hp : wordPerm (cycleWord s m).reverse q = p :=
    Fin.ext (by have := val_wordPerm_reverse_cycleWord hsq hqm; omega)
  simpa only [hp] using hw.strandSeq_wordPerm q

/-- The far cycle does not change the strands to the right of the position `m`. -/
lemma strandSeq_reverse_cycleWord_of_gt (hmp : m < p)
    (hw : W.IsFarWord (cycleWord s m).reverse) :
    (strandGenSeqEnd W ((cycleWord s m).reverse.map .cross)).strandSeq p = W.strandSeq p := by
  simpa only [wordPerm_reverse_cycleWord_of_lt hmp] using hw.strandSeq_wordPerm p

/-- The word that moves the strand at `s` one position further, to the right of the crossing `k`,
is far if and only if the word up to the left strand of `k` is far and the strand at `s` is far
from the right strand of `k`. -/
lemma isFarWord_reverse_cycleWord_succ_iff {k : Fin (P.numStrands - 1)} (hsk : s ≤ adjLeft k) :
    W.IsFarWord (cycleWord s (k.val + 1)).reverse ↔ W.IsFarWord (cycleWord s k.val).reverse ∧
      StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq (adjRight k)) := by
  rw [reverse_cycleWord_succ hsk, isFarWord_cons, isFarCross_iff_isFar]
  refine and_congr_right fun hw => ?_
  rw [← strandSeq_reverse_cycleWord_right hsk hw,
    ← strandSeq_reverse_cycleWord_of_gt (adjLeft_lt_adjRight k) hw]
  rfl

/-- **When the cycle to the right is a far word.** The word that moves the strand at the position
`s` to the right to the position `m` is a word of far crossings if and only if this strand is far
from the strands at the positions `s + 1, …, m`. -/
theorem isFarWord_reverse_cycleWord_iff (hsm : s ≤ m) :
    W.IsFarWord (cycleWord s m).reverse ↔
      ∀ r, s < r → r ≤ m → StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq r) := by
  obtain ⟨m, hm⟩ := m
  have hsm' : s.val ≤ m := hsm
  induction m, hsm' using Nat.le_induction with
  | base => simpa using fun r hr hr' => absurd hr hr'.not_gt
  | succ m hsm' ih =>
    refine (isFarWord_reverse_cycleWord_succ_iff (k := ⟨m, by omega⟩) hsm').trans
      ((and_congr_left' (ih (Nat.lt_of_succ_lt hm) hsm')).trans ?_)
    refine ⟨fun ⟨h, h'⟩ r hsr hr => ?_, fun h => ⟨fun r hsr hr => h r hsr ?_, h _ ?_ le_rfl⟩⟩
    · rcases (Fin.le_def.1 hr).eq_or_lt with hr | hr
      · exact Fin.ext hr ▸ h'
      · exact h r hsr (Nat.le_of_lt_succ hr)
    · exact hr.trans (Nat.le_succ m)
    · exact Nat.lt_succ_of_le hsm'

/-- A strand that is far from the strands at the positions `s + 1, …, m` can move to the position
`m` by far crossings. The strands to the right of `m` do not change. -/
lemma exists_isFarReachable_strandSeq_eq (hsm : s ≤ m)
    (h : ∀ r, s < r → r ≤ m → StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq r)) :
    ∃ W' : KLRWObject P, W'.IsFarReachable W ∧ W'.strandSeq m = W.strandSeq s ∧
      ∀ r, m < r → W'.strandSeq r = W.strandSeq r :=
  have hw := (isFarWord_reverse_cycleWord_iff hsm).2 h
  ⟨_, ⟨_, hw, rfl⟩, strandSeq_reverse_cycleWord_right hsm hw,
    fun _ hr => strandSeq_reverse_cycleWord_of_gt hr hw⟩

end ReverseCycle

/-! ## The cycle that moves a strand to the left -/

section Cycle

variable {W : KLRWObject P} {s m : Fin P.numStrands}

/-- The word that moves the strand at `m` one position further to the left, past the left strand of
the crossing `k`, is far if and only if the word down to the right strand of `k` is far and the left
strand of `k` is far from the strand at `m`. -/
lemma isFarWord_cycleWord_val_iff {k : Fin (P.numStrands - 1)} (hk : adjRight k ≤ m) :
    W.IsFarWord (cycleWord k.val m) ↔ W.IsFarWord (cycleWord (k.val + 1) m) ∧
      StrandData.IsFar Γ (W.strandSeq (adjLeft k)) (W.strandSeq m) := by
  rw [cycleWord_eq_cons hk, isFarWord_cons, isFarCross_iff_isFar]
  refine and_congr_right fun hw => ?_
  have hl : wordPerm (cycleWord (k.val + 1) m) (adjLeft k) = adjLeft k := by
    rw [wordPerm_cycleWord, cyclePerm_apply_of_lt (by simp)]
  have hr : wordPerm (cycleWord (k.val + 1) m) m = adjRight k :=
    Fin.ext (by rw [wordPerm_cycleWord]; exact val_cyclePerm_apply hk m.isLt)
  rw [← hw.strandSeq_wordPerm (adjLeft k), ← hw.strandSeq_wordPerm m, hl, hr]

/-- **When the cycle to the left is a far word.** The word that moves the strand at the position `m`
to the left to the position `s` is a word of far crossings if and only if this strand is far from
the strands at the positions `s, …, m - 1`. -/
theorem isFarWord_cycleWord_iff (hsm : s ≤ m) :
    W.IsFarWord (cycleWord s m) ↔
      ∀ r, s ≤ r → r < m → StrandData.IsFar Γ (W.strandSeq r) (W.strandSeq m) := by
  obtain ⟨s, hs⟩ := s
  have hsm' : s ≤ m.val := hsm
  induction hsm' using Nat.decreasingInduction with
  | self => simpa using fun r hr hr' => absurd hr hr'.not_ge
  | of_succ s hsm' ih =>
    refine (isFarWord_cycleWord_val_iff (k := ⟨s, by omega⟩) hsm').trans
      ((and_congr_left' (ih (by omega) hsm')).trans ?_)
    refine ⟨fun ⟨h, h'⟩ r hsr hr => ?_, fun h => ⟨fun r hsr => h r ?_, h _ le_rfl hsm'⟩⟩
    · rcases (Fin.le_def.1 hsr).eq_or_lt with hr' | hr'
      · exact Fin.ext hr' ▸ h'
      · exact h r hr' hr
    · exact (Nat.le_succ s).trans hsr

end Cycle

end KLRWObject

end KLRW
