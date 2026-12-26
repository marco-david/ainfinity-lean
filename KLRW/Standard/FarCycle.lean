/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Heap
public import KLRW.Standard.Spanning

/-! # Cycles in the far class of a standard state

Let `Y` be a state, `W` a state of its far class and `N_Y` the left ideal `KLRW.standardIdeal θ Y`.
A diagram of crossings inside the blocks of `Y`, applied after the far morphism from `Y` to `W`, is
a far morphism if all its crossings are far, and it lies in `N_Y` otherwise. This file proves the
second statement and applies it to the cycles that move one strand to the right.

The word `(cycleWord s m).reverse`, applied from right to left, moves the strand at the position
`s` to the right to the position `m`. It is a far word if and only if this strand is far from all
the strands that it crosses (`KLRW.KLRWObject.isFarWord_reverse_cycleWord_iff` in
`KLRW/Minuscule/FarCycle.lean`). This gives elements of `N_Y`, and it shows that in the far class
of a standard state two strands with the same label are separated by a strand that is not far from
them.

## Main statements

* `KLRW.wordMorph_mul_farMorph_mem_standardIdeal_of_not_isFarWord`: a word of crossings inside the
  blocks that is not far, after a far morphism from `Y`, lies in `N_Y`.
* `KLRW.KLRWObject.exists_isFarReachable_strandSeq_eq`: a strand moves to the right by far crossings
  across strands that are far from it.
* `KLRW.KLRWObject.IsStandard.exists_not_isFar_between`,
  `KLRW.KLRWObject.IsStandard.exists_not_isFar_between_of_adj`: two strands with the same label are
  separated by a strand that is not far from them. If the strand directly to the left of the
  second one has an adjacent label, there is another such strand.
* `KLRW.conormalMorph_cycleWord_mul_farMorph_mem_standardIdeal`: a cycle inside a block that moves a
  strand across a strand that is not far from it lies in `N_Y`.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {W Y : KLRWObject P}

/-! ## Words of crossings after a far morphism -/

/-- **A word of crossings inside the blocks that is not far lies in the ideal.** Let `W` be a state
of the far class of `Y`. A word of crossings inside the blocks of `Y` with a crossing that is not
far, after the far morphism from `Y` to `W`, lies in the left ideal of the standard module of `Y`.
-/
theorem wordMorph_mul_farMorph_mem_standardIdeal_of_not_isFarWord (h : W.IsFarReachable Y)
    {w : List (Fin (P.numStrands - 1))} (hw : IsBlockWord Y.redBlock (w.map .cross))
    (hfar : ¬ W.IsFarWord w) :
    wordMorph θ W (w.map .cross) * farMorph θ W Y ∈ standardIdeal θ Y := by
  induction w with
  | nil => exact absurd trivial hfar
  | cons k w ih =>
    obtain ⟨hk, hw⟩ := (crossingsIn_cons_cross _ _).1 hw
    rw [List.map_cons, wordMorph_cons, mul_assoc]
    by_cases hfw : W.IsFarWord w
    · rw [wordMorph_mul_farMorph θ h hfw]
      exact wordMorph_cross_mul_farMorph_mem_standardIdeal
        (IsFarReachable.trans ⟨w, hfw, rfl⟩ h) hk fun hc => hfar ⟨hfw, hc⟩
    · exact Ideal.mul_mem_left _ _ (ih hw hfw)

namespace KLRWObject

variable {p q : Fin P.numStrands}

/-! ## Two strands with the same label -/

/-- A strand that is far from the strands at the positions `s + 1, …, m` can move to the position
`m` by far crossings. The strands to the right of `m` do not change. -/
lemma exists_isFarReachable_strandSeq_eq {s m : Fin P.numStrands} (hsm : s ≤ m)
    (h : ∀ r, s < r → r ≤ m → StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq r)) :
    ∃ W' : KLRWObject P, W'.IsFarReachable W ∧ W'.strandSeq m = W.strandSeq s ∧
      ∀ r, m < r → W'.strandSeq r = W.strandSeq r :=
  have hw := (isFarWord_reverse_cycleWord_iff hsm).2 h
  ⟨_, ⟨_, hw, rfl⟩, strandSeq_reverse_cycleWord_right hsm hw,
    fun _ hr => strandSeq_reverse_cycleWord_of_gt hr hw⟩

/-- **Two strands with the same label are separated.** In a state of the far class of a standard
state, there is a strand between two black strands with the label `i` that is not far from
them. -/
theorem IsStandard.exists_not_isFar_between (hY : Y.IsStandard) (h : W.IsFarReachable Y) {i : V}
    (hpq : p < q) (hp : W.strandSeq p = .black i) (hq : W.strandSeq q = .black i) :
    ∃ r, p < r ∧ r < q ∧ ¬ StrandData.IsFar Γ (.black i) (W.strandSeq r) := by
  by_contra! hfar
  obtain ⟨k, rfl⟩ : ∃ k : Fin (P.numStrands - 1), q = adjRight k :=
    ⟨⟨q.val - 1, by omega⟩, Fin.ext (by simp only [val_adjRight]; omega)⟩
  have hlt : adjLeft k < adjRight k := Fin.lt_def.2 (by simp)
  have hpk : p ≤ adjLeft k := Fin.le_def.2 (Nat.le_of_lt_succ hpq)
  obtain ⟨W', hW', hm, hgt⟩ := exists_isFarReachable_strandSeq_eq (W := W) hpk fun r hpr hr =>
    hp ▸ hfar r hpr (hr.trans_lt hlt)
  exact hY.not_sameBlack (hW'.trans h) k i ⟨hm.trans hp, (hgt _ hlt).trans hq⟩

/-- **Two strands with the same label are separated twice.** In a state of the far class of a
standard state, let `p < q` be the positions of two black strands with the label `i`, and let the
strand at the position `q' = q - 1`, to the right of `p`, be black with a label adjacent to `i`.
Then there is another strand, between `p` and `q'`, that is not far from the two strands. -/
theorem IsStandard.exists_not_isFar_between_of_adj (hY : Y.IsStandard) (h : W.IsFarReachable Y)
    {i j : V} (hij : Γ.Adj i j) {q' : Fin P.numStrands} (hpq : p < q') (hq' : q'.val + 1 = q.val)
    (hp : W.strandSeq p = .black i) (hj : W.strandSeq q' = .black j)
    (hq : W.strandSeq q = .black i) :
    ∃ r, p < r ∧ r < q' ∧ ¬ StrandData.IsFar Γ (.black i) (W.strandSeq r) := by
  by_contra! hfar
  obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin (P.numStrands - 2), q' = braidMid k ∧ q = braidRight k :=
    ⟨⟨q'.val - 1, by omega⟩, Fin.ext (by simp only [val_braidMid]; omega),
      Fin.ext (by simp only [val_braidRight]; omega)⟩
  have hlt : braidLeft k < braidMid k := Fin.lt_def.2 (by simp)
  have hlt' : braidLeft k < braidRight k := Fin.lt_def.2 (by simp)
  have hpk : p ≤ braidLeft k := Fin.le_def.2 (Nat.le_of_lt_succ hpq)
  obtain ⟨W', hW', hm, hgt⟩ := exists_isFarReachable_strandSeq_eq (W := W) hpk fun r hpr hr =>
    hp ▸ hfar r hpr (hr.trans_lt hlt)
  exact hY.not_braidAdjacent (hW'.trans h) k i j
    ⟨hij, hm.trans hp, (hgt _ hlt).trans hj, (hgt _ hlt').trans hq⟩

end KLRWObject

/-! ## Cycles in the ideal -/

/-- **A cycle that is not far lies in the ideal.** Let `W` be a state of the far class of `Y`, and
let `s ≤ m` be positions in the same block. If the strand of `W` at `s` is not far from the
strand at a position `r` with `s < r ≤ m`, the diagram that moves the strand at `s` to the
right to the position `m`, after the far morphism from `Y` to `W`, lies in the left ideal of the
standard module of `Y`. -/
theorem conormalMorph_cycleWord_mul_farMorph_mem_standardIdeal (h : W.IsFarReachable Y)
    {s m r : Fin P.numStrands} (hblk : Y.redBlock s = Y.redBlock m) (hsr : s < r) (hrm : r ≤ m)
    (hr : ¬ StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq r)) :
    conormalMorph θ W [] (cycleWord s m) * farMorph θ W Y ∈ standardIdeal θ Y := by
  rw [conormalMorph, List.map_nil, List.append_nil, ← List.map_reverse]
  refine wordMorph_mul_farMorph_mem_standardIdeal_of_not_isFarWord h
    ((crossingsIn_map_cross _).2 fun k hk => ?_) fun hw =>
      hr ((isFarWord_reverse_cycleWord_iff (hsr.le.trans hrm)).1 hw r hsr hrm)
  exact blk_adjLeft_eq_of_mem_cycleWord Y.redBlock_monotone rfl rfl hblk (List.mem_reverse.1 hk)

end KLRW
