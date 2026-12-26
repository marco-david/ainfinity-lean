/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip

/-! # Crossings, strands and products of single moves

General facts on the positions and the strands at a crossing, on the state where a word of moves
ends, and on the defining relations of the KLRW algebra. The relations are written for products of
single moves, `wordMorph θ N' [op] * wordMorph θ N [op']`, and not for words of length two.

## Main statements

* `KLRW.KLRWObject.AtCross.afterCross`: the strands after a crossing whose right strand is black.
* `KLRW.KLRWObject.strandSeq_strandGenSeqEnd_of_forall`: a word whose crossings are away from a
  position keeps the strand at this position.
* `KLRW.wordMorph_singleton_mul_singleton`: the product of two moves is a word of length two.
* `KLRW.wordMorph_dot_mul_cross_of_sameBlack`, `KLRW.wordMorph_dot_mul_cross_of_ne`,
  `KLRW.wordMorph_dot_mul_dot_comm`, `KLRW.wordMorph_cross_mul_cross_of_far`: the relations.
-/

@[expose] public section

namespace KLRW

/-! ## Positions and labels -/

/-- The left strand of a crossing is to the left of its right strand. -/
lemma adjLeft_lt_adjRight {n : ℕ} (k : Fin (n - 1)) : adjLeft k < adjRight k :=
  Nat.lt_succ_self k.val

/-- Different crossings have different right strands. -/
lemma adjRight_injective {n : ℕ} : Function.Injective (adjRight : Fin (n - 1) → Fin n) :=
  fun k k' h => Fin.ext (by simpa [Fin.ext_iff] using h)

/-- A black strand has a label. -/
lemma StrandData.exists_eq_black {V : Type*} {n : ℕ} {d : StrandData V n} (h : d.color = .black) :
    ∃ i, d = .black i := by
  cases d with
  | black i => exact ⟨i, rfl⟩
  | red m => cases h

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}

/-! ## States -/

namespace KLRWObject

variable {P : KLRWStructure Γ numRed} {M W : KLRWObject P} {k l : Fin (P.numStrands - 1)}

/-- A crossing whose right strand is black exchanges its two strands. -/
lemma AtCross.afterCross {d : StrandData V numRed} {j : V} (h : M.AtCross k d (.black j)) :
    (M.afterCross k).AtCross k (.black j) d := by
  have hred : ¬ M.BothRed k := by simp [BothRed, h.2]
  simp [AtCross, M.afterCross_strandSeq hred, h.1, h.2]

/-- A crossing at `l` does not change whether the strands at a distant crossing `k` are black with
the label `i`. -/
lemma sameBlack_afterCross_of_far {i : V} (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    (M.afterCross l).SameBlack k i ↔ M.SameBlack k i := by
  simp only [SameBlack, AtCross, afterCross_strandSeq_apply, adjSwap_adjLeft_of_far h,
    adjSwap_adjRight_of_far h, ite_self]

/-- A word none of whose crossings involves the position `q` keeps the strand at `q`. -/
lemma strandSeq_strandGenSeqEnd_of_forall {q : Fin P.numStrands}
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

end KLRWObject

/-! ## Products of single moves -/

section Products

variable {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S]
variable (θ : KLRWParams S Γ) (N : KLRWObject P) {k : Fin (P.numStrands - 1)}

/-- The product of two moves, one after the other, is a word of length two. -/
lemma wordMorph_singleton_mul_singleton (op op' : StrandGenOp P) :
    wordMorph θ (op'.apply N) [op] * wordMorph θ N [op'] = wordMorph θ N [op, op'] :=
  (wordMorph_cons θ N op [op']).symm

variable {N}

/-- For two black strands labeled `i`: `x_L ψ = ψ x_R + r_i` and `x_R ψ = ψ x_L - r_i`, as
products. -/
lemma wordMorph_dot_mul_cross_of_sameBlack {i : V} (h : N.SameBlack k i) :
    wordMorph θ N [.dot (adjLeft k)] * wordMorph θ N [.cross k] =
        wordMorph θ N [.cross k] * wordMorph θ N [.dot (adjRight k)] + θ.r i • idemMorph θ N ∧
      wordMorph θ N [.dot (adjRight k)] * wordMorph θ N [.cross k] =
        wordMorph θ N [.cross k] * wordMorph θ N [.dot (adjLeft k)] - θ.r i • idemMorph θ N := by
  have hd (p : Fin P.numStrands) := wordMorph_singleton_mul_singleton θ N (.dot p) (.cross k)
  have hc (p : Fin P.numStrands) := wordMorph_singleton_mul_singleton θ N (.cross k) (.dot p)
  simp only [StrandGenOp.apply_cross, StrandGenOp.apply_dot, N.afterCross_of_sameBlack h] at hd hc
  rw [hd, hd, hc, hc]
  exact ⟨wordMorph_dot_cross_left θ h, wordMorph_dot_cross_right θ h⟩

/-- Two dots at the same state commute, as a product. -/
lemma wordMorph_dot_mul_dot_comm (p q : Fin P.numStrands) :
    wordMorph θ N [.dot p] * wordMorph θ N [.dot q] =
      wordMorph θ N [.dot q] * wordMorph θ N [.dot p] :=
  (commute_wordMorph_dot θ N p q).eq

/-- A dot commutes with a crossing of two other strands, as a product. -/
lemma wordMorph_dot_mul_cross_of_ne {p : Fin P.numStrands} (hl : p ≠ adjLeft k)
    (hr : p ≠ adjRight k) :
    wordMorph θ (N.afterCross k) [.dot p] * wordMorph θ N [.cross k] =
      wordMorph θ N [.cross k] * wordMorph θ N [.dot p] :=
  (wordMorph_singleton_mul_singleton θ N (.dot p) (.cross k)).trans
    ((wordMorph_cross_dot_far_comm θ hl hr).trans
      (wordMorph_singleton_mul_singleton θ N (.cross k) (.dot p)).symm)

/-- Distant crossings commute, as a product. -/
lemma wordMorph_cross_mul_cross_of_far {l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ (N.afterCross k) [.cross l] * wordMorph θ N [.cross k] =
      wordMorph θ (N.afterCross l) [.cross k] * wordMorph θ N [.cross l] :=
  (wordMorph_singleton_mul_singleton θ N (.cross l) (.cross k)).trans
    ((wordMorph_cross_cross_comm θ h).trans
      (wordMorph_singleton_mul_singleton θ N (.cross k) (.cross l)).symm)

end Products

/-! ## Powers of a dot -/

section DotPower

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- A power of the dot at `p`, with the first dot split off. -/
lemma wordMorph_replicate_dot_succ' (M : KLRWObject P) (p : Fin P.numStrands) (d : ℕ) :
    wordMorph θ M (List.replicate (d + 1) (.dot p)) =
      wordMorph θ M (List.replicate d (.dot p)) * wordMorph θ M [.dot p] := by
  rw [List.replicate_succ', wordMorph_append]
  rfl

end DotPower

end KLRW
