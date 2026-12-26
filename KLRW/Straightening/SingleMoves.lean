/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip

/-! # Products of single moves

The defining relations of the KLRW algebra, written for products of single moves,
`wordMorph θ N' [op] * wordMorph θ N [op']`, and not for words of length two.

## Main statements

* `KLRW.wordMorph_singleton_mul_singleton`: the product of two moves is a word of length two.
* `KLRW.wordMorph_dot_mul_cross_of_sameBlack`, `KLRW.wordMorph_dot_mul_cross_of_ne`,
  `KLRW.wordMorph_dot_mul_dot_comm`, `KLRW.wordMorph_cross_mul_cross_of_far`: the relations.
* `KLRW.wordMorph_replicate_dot_succ'`: a power of a dot, with the first dot split off.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}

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
