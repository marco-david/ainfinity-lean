/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan
public import KLRW.Standard.PullLeft

/-! # Sliding dots and crossings through a strand that moves to the right

Let `W` be a state and `a ≤ q` two positions. This file studies the diagram in which the strand
that ends at the position `q` of `W` starts at the position `a` and moves to the right, across the
strands that end at the positions `a, …, q - 1` of `W`. It proves how a crossing or a dot at the
top of this diagram moves to its bottom. All statements are identities in the KLRW algebra.

## Main definitions

* `KLRW.pushRightMorph θ W a q`: the diagram in which the strand moves right, from `a` to `q`. It
  goes from the state `W.pullLeft a q` (`KLRW.KLRWObject.pullLeft`) to `W`.
* `KLRW.pullLeftMorph θ W a q`: its reflection, the diagram from `W` to `W.pullLeft a q`.

## Main statements

* `KLRW.wordMorph_cross_mul_pushRightMorph_of_eq`,
  `KLRW.wordMorph_cross_mul_pushRightMorph_of_succ_eq`: a crossing of the moving strand, at the end
  of its path, extends the path or gives a double crossing.
* `KLRW.wordMorph_cross_mul_pushRightMorph_of_far`: a crossing away from the path commutes with it.
* `KLRW.wordMorph_cross_mul_pushRightMorph_of_mem`: a crossing of two strands that the moving strand
  has passed moves to the bottom if the braid relation of the three strands has no correction term;
  `KLRW.wordMorph_cross_mul_pushRightMorph_of_isFarCross` is the case of a far crossing.
* `KLRW.wordMorph_dot_mul_pushRightMorph_of_far`: a dot away from the path commutes with it.

The cases with correction terms are in `KLRW/Standard/CycleSlideCorrection.lean`.

## Implementation notes

The state `W.pullLeft a q` is defined for all `a` and `q`, and most identities do not need the
moving strand to be black. This is only needed to describe the strands of `W.pullLeft a q`; see
`KLRW/Standard/PullLeft.lean`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## The strand that moves to the right -/

section PushRight

variable (θ : KLRWParams S Γ) (W : KLRWObject P)

/-- The diagram from `W.pullLeft a q` to `W` in which the strand at the position `a` moves right
to the position `q`, across the strands at the positions `a + 1, …, q`. -/
noncomputable def pushRightMorph (a q : ℕ) : KLRWAlg θ P :=
  conormalMorph θ (W.pullLeft a q) [] (cycleWord a q)

/-- The word of the diagram `KLRW.pushRightMorph`. -/
lemma pushRightMorph_eq_wordMorph (a q : ℕ) :
    pushRightMorph θ W a q =
      wordMorph θ (W.pullLeft a q) ((cycleWord a q).reverse.map .cross) :=
  conormalMorph_nil_eq_wordMorph θ _ _

/-- A strand that moves by no step gives the identity. -/
@[simp] lemma pushRightMorph_self (a : ℕ) : pushRightMorph θ W a a = idemMorph θ W := by
  rw [pushRightMorph_eq_wordMorph, cycleWord_self, KLRWObject.pullLeft_self]
  exact wordMorph_nil θ W

/-- `pushRightMorph θ W a q` is a morphism from `W.pullLeft a q` to `W`. -/
lemma pushRightMorph_mem_klrwHom (a q : ℕ) :
    pushRightMorph θ W a q ∈ klrwHom θ (W.pullLeft a q) W :=
  conormalMorph_mem_klrwHom θ rfl []

/-- A word at `W` after the diagram `KLRW.pushRightMorph`. -/
lemma wordMorph_mul_pushRightMorph (ops : List (StrandGenOp P)) (a q : ℕ) :
    wordMorph θ W ops * pushRightMorph θ W a q =
      wordMorph θ (W.pullLeft a q) (ops ++ (cycleWord a q).reverse.map .cross) := by
  rw [pushRightMorph_eq_wordMorph,
    wordMorph_mul_wordMorph θ _ _ (W.strandGenSeqEnd_pullLeft a q)]

/-- The diagram `KLRW.pushRightMorph` after a word that ends at its source. -/
lemma pushRightMorph_mul_wordMorph {M : KLRWObject P} {ops : List (StrandGenOp P)} {a q : ℕ}
    (h : strandGenSeqEnd M ops = W.pullLeft a q) :
    pushRightMorph θ W a q * wordMorph θ M ops =
      wordMorph θ M ((cycleWord a q).reverse.map .cross ++ ops) := by
  rw [pushRightMorph_eq_wordMorph, wordMorph_mul_wordMorph θ _ _ h]

/-- Moving right from `a` to `b` and then to `q` is moving right from `a` to `q`. -/
lemma pushRightMorph_mul_pushRightMorph {a b q : ℕ} (hab : a ≤ b) (hbq : b ≤ q) :
    pushRightMorph θ W b q * pushRightMorph θ (W.pullLeft b q) a b = pushRightMorph θ W a q := by
  rw [pushRightMorph_eq_wordMorph θ W b q, wordMorph_mul_pushRightMorph,
    W.pullLeft_pullLeft hab hbq, ← List.map_append, ← List.reverse_append,
    cycleWord_append hab hbq, pushRightMorph_eq_wordMorph]

/-- The diagram from `W` to `W.pullLeft a q` in which the strand at the position `q` moves left
to the position `a`, across the strands at the positions `a, …, q - 1`. -/
noncomputable def pullLeftMorph (a q : ℕ) : KLRWAlg θ P :=
  wordMorph θ W ((cycleWord a q).map .cross)

/-- `pullLeftMorph θ W a q` is a morphism from `W` to `W.pullLeft a q`. -/
lemma pullLeftMorph_mem_klrwHom (a q : ℕ) :
    pullLeftMorph θ W a q ∈ klrwHom θ W (W.pullLeft a q) :=
  wordMorph_mem_klrwHom θ W _

/-- A strand that moves left by no step gives the identity. -/
@[simp] lemma pullLeftMorph_self (a : ℕ) : pullLeftMorph θ W a a = idemMorph θ W := by
  rw [pullLeftMorph, cycleWord_self]
  exact wordMorph_nil θ W

variable {θ W} in
/-- **The first step of the strand that moves left** from `k + 1` to `a` is the crossing `k`. -/
lemma pullLeftMorph_succ {a : ℕ} {k : Fin (P.numStrands - 1)} (hak : a ≤ k.val) :
    pullLeftMorph θ W a (k.val + 1) =
      pullLeftMorph θ (W.afterCross k) a k.val * wordMorph θ W [.cross k] := by
  rw [pullLeftMorph, pullLeftMorph, ← cycleWord_append hak (Nat.le_succ _),
    cycleWord_eq_cons (Nat.lt_succ_self _), cycleWord_self, List.map_append, wordMorph_append]
  rfl

/-- The reflection of the strand that moves right from `a` to `q` is the strand that moves left from
`q` to `a`. -/
lemma unop_flip_pushRightMorph (a q : ℕ) :
    (KLRWAlg.flip θ (pushRightMorph θ W a q)).unop = pullLeftMorph θ W a q := by
  rw [pushRightMorph_eq_wordMorph, KLRWAlg.flip_wordMorph, MulOpposite.unop_op,
    W.strandGenSeqEnd_pullLeft, List.map_reverse, List.reverse_reverse, pullLeftMorph]

end PushRight

/-! ## Crossings above the moving strand -/

section Crossings

variable (θ : KLRWParams S Γ) (W : KLRWObject P) {a : ℕ} {k k' : Fin (P.numStrands - 1)}

/-- **One more crossing.** The crossing of the moving strand with the strand to its right extends
its path by one step. The source is `W.pullLeft a k`, by
`KLRW.KLRWObject.pullLeft_afterCross_of_eq`. -/
theorem wordMorph_cross_mul_pushRightMorph_of_eq (hak : a ≤ k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a k.val =
      pushRightMorph θ (W.afterCross k) a (k.val + 1) := by
  have hc : (cycleWord k.val (k.val + 1) : List (Fin (P.numStrands - 1))) = [k] := by
    rw [cycleWord_eq_cons (Nat.lt_succ_self _), cycleWord_self]
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_eq_wordMorph, W.pullLeft_afterCross_of_eq hak,
    ← cycleWord_append hak (Nat.le_succ _), hc, List.reverse_append]
  rfl

/-- **A crossing at the end of the path.** The crossing of the moving strand with the strand that
it has crossed last gives a double crossing, after the path that is one step shorter. -/
theorem wordMorph_cross_mul_pushRightMorph_of_succ_eq (hak : a ≤ k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a (k.val + 1) =
      wordMorph θ (W.afterCross k) [.cross k, .cross k] *
        pushRightMorph θ (W.afterCross k) a k.val := by
  have h := wordMorph_cross_mul_pushRightMorph_of_eq θ (W.afterCross k) hak
  rw [KLRWObject.afterCross_afterCross] at h
  rw [← h, ← mul_assoc, wordMorph_mul_wordMorph θ _ _ (by simp)]
  rfl

/-- **A crossing away from the path** commutes with the diagram of the moving strand. The sources
agree by `KLRW.KLRWObject.pullLeft_afterCross_of_far`. -/
theorem wordMorph_cross_mul_pushRightMorph_of_far {q : ℕ} (h : k.val + 1 < a ∨ q < k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q =
      pushRightMorph θ (W.afterCross k) a q * wordMorph θ (W.pullLeft a q) [.cross k] := by
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_mul_wordMorph θ _
    (M := W.pullLeft a q) (ops := [.cross k]) (W.pullLeft_afterCross_of_far h).symm]
  refine wordMorph_map_cross_append_comm (u := [k]) θ _ fun l hl l' hl' => ?_
  have := mem_cycleWord.mp (List.mem_reverse.mp hl')
  rw [List.mem_singleton.mp hl]
  omega

/-- The word of the path from `a` to `q` contains the crossings `b` and `b + 1`. With the crossing
`b` after the path, or the crossing `b + 1` before it, they are the three crossings of a braid. -/
lemma wordMorph_braid_cross_cycleWord (M : KLRWObject P) {q : ℕ} {b : Fin (P.numStrands - 2)}
    (hab : a ≤ b.val) (hbq : b.val + 1 < q) :
    wordMorph θ M (.cross (braidCrossLeft b) :: (cycleWord a q).reverse.map .cross) =
        wordMorph θ M ((cycleWord (b.val + 2) q).reverse.map .cross ++
          [.cross (braidCrossLeft b), .cross (braidCrossRight b), .cross (braidCrossLeft b)] ++
          (cycleWord a b.val).reverse.map .cross) ∧
      wordMorph θ M ((cycleWord a q).reverse.map .cross ++ [.cross (braidCrossRight b)]) =
        wordMorph θ M ((cycleWord (b.val + 2) q).reverse.map .cross ++
          [.cross (braidCrossRight b), .cross (braidCrossLeft b), .cross (braidCrossRight b)] ++
          (cycleWord a b.val).reverse.map .cross) := by
  rw [cycleWord_eq_append_braidCross b hab hbq]
  constructor
  · simpa using wordMorph_append_map_cross_append_comm (u := [braidCrossLeft b])
      (v := (cycleWord (b.val + 2) q).reverse) θ M [] _ (by
        simp only [List.mem_singleton, List.mem_reverse, mem_cycleWord, val_braidCrossLeft,
          forall_eq]
        omega)
  · refine (congrArg _ (by simp)).trans ((wordMorph_append_map_cross_append_comm
      (u := (cycleWord a b.val).reverse) (v := [braidCrossRight b]) θ M
      ((cycleWord (b.val + 2) q).reverse.map .cross ++
        [.cross (braidCrossRight b), .cross (braidCrossLeft b)]) [] ?_).trans
      (congrArg _ (by simp)))
    simp only [List.mem_singleton, List.mem_reverse, mem_cycleWord, val_braidCrossRight,
      forall_eq]
    omega

/-- **A crossing of two strands that the moving strand has passed**, compared with the crossing at
the bottom: the difference is the difference of the two sides of the braid relation, at the state
in which the moving strand is at the position `b`. -/
lemma wordMorph_cross_mul_pushRightMorph_sub {q : ℕ} {b : Fin (P.numStrands - 2)}
    (hab : a ≤ b.val) (hbq : b.val + 1 < q) :
    wordMorph θ W [.cross (braidCrossLeft b)] * pushRightMorph θ W a q -
        pushRightMorph θ (W.afterCross (braidCrossLeft b)) a q *
          wordMorph θ (W.pullLeft a q) [.cross (braidCrossRight b)] =
      wordMorph θ (strandGenSeqEnd (W.pullLeft b.val q) [.cross (braidCrossLeft b),
          .cross (braidCrossRight b), .cross (braidCrossLeft b)])
          ((cycleWord (b.val + 2) q).reverse.map .cross) *
        (wordMorph θ (W.pullLeft b.val q) [.cross (braidCrossLeft b), .cross (braidCrossRight b),
            .cross (braidCrossLeft b)] -
          wordMorph θ (W.pullLeft b.val q) [.cross (braidCrossRight b), .cross (braidCrossLeft b),
            .cross (braidCrossRight b)]) *
        wordMorph θ (W.pullLeft a q) ((cycleWord a b.val).reverse.map .cross) := by
  obtain ⟨h₁, h₂⟩ := wordMorph_braid_cross_cycleWord θ (W.pullLeft a q) hab hbq
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_mul_wordMorph θ _
    (M := W.pullLeft a q) (ops := [.cross (braidCrossRight b)])
    (W.pullLeft_afterCross_of_mem rfl hab hbq).symm,
    List.singleton_append, h₁, h₂, wordMorph_append_append, wordMorph_append_append,
    W.strandGenSeqEnd_pullLeft_of_le hab (by omega), strandGenSeqEnd_braid, mul_sub, sub_mul]

variable {W}

/-- The crossing of the moving strand with its right neighbour makes the path longer. -/
lemma cross_mul_pushRightMorph_adjLeft (hak : a ≤ k.val) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a (adjLeft k) =
      pushRightMorph θ (W.afterCross k) a (adjRight k) := by
  exact wordMorph_cross_mul_pushRightMorph_of_eq θ W hak

/-- The three strands of the braid at `b`, when the moving strand is at the position `b`. -/
lemma KLRWObject.atBraid_pullLeft {q : Fin P.numStrands} {b : Fin (P.numStrands - 2)}
    (hq : (W.strandSeq q).color = .black) (hbq : b.val + 1 < q.val) :
    (W.pullLeft b.val q.val).AtBraid b (W.strandSeq q) (W.strandSeq (braidLeft b))
      (W.strandSeq (braidMid b)) :=
  ⟨strandSeq_pullLeft_of_eq hq (by omega) rfl,
    strandSeq_pullLeft_of_mem hq le_rfl (by simp only [val_braidLeft]; omega) rfl,
    strandSeq_pullLeft_of_mem hq (Nat.le_succ _) hbq rfl⟩

/-- **A crossing of two strands that the moving strand has passed, without correction.** The
crossing `k` at the top is the crossing `k' = k + 1` at the bottom, if the braid relation of the
moving strand and the strands at `k`, `k + 1` has no correction term: if the strand at `k + 1`
has the same label `i` as the moving strand, then the strand at `k` is black with a label that is
not adjacent to `i`. The sources agree by `KLRW.KLRWObject.pullLeft_afterCross_of_mem`. -/
theorem wordMorph_cross_mul_pushRightMorph_of_mem {q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val)
    (h : ∀ i, W.strandSeq (adjRight k) = .black i → W.strandSeq q = .black i →
      ∃ j, W.strandSeq (adjLeft k) = .black j ∧ ¬ Γ.Adj i j) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q.val =
      pushRightMorph θ (W.afterCross k) a q.val *
        wordMorph θ (W.pullLeft a q.val) [.cross k'] := by
  obtain ⟨b, rfl, rfl⟩ := exists_eq_braidCross hk
  have hno := (KLRWObject.atBraid_pullLeft hq hkq).not_braidHasCorrection h
  rw [← sub_eq_zero, wordMorph_cross_mul_pushRightMorph_sub θ W hak hkq, wordMorph_braid θ hno,
    sub_self, mul_zero, zero_mul]

/-- **A far crossing of two strands that the moving strand has passed**: the braid relation has no
correction term. -/
theorem wordMorph_cross_mul_pushRightMorph_of_isFarCross {q : Fin P.numStrands}
    (hq : (W.strandSeq q).color = .black) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val) (h : W.IsFarCross k) :
    wordMorph θ W [.cross k] * pushRightMorph θ W a q.val =
      pushRightMorph θ (W.afterCross k) a q.val *
        wordMorph θ (W.pullLeft a q.val) [.cross k'] := by
  obtain ⟨j, i, ⟨hj, hi⟩, -, hadj⟩ := h
  refine wordMorph_cross_mul_pushRightMorph_of_mem θ hq hk hak hkq fun i' hi' _ => ⟨j, hj, ?_⟩
  rw [← StrandData.black.inj (hi.symm.trans hi')]
  exact fun h => hadj h.symm

end Crossings

/-! ## Dots above the moving strand -/

section Dots

variable (θ : KLRWParams S Γ) (W : KLRWObject P)

/-- **A dot away from the path** commutes with the diagram of the moving strand. -/
theorem wordMorph_dot_mul_pushRightMorph_of_far {a q : ℕ} {p : Fin P.numStrands}
    (h : p.val < a ∨ q < p.val) :
    wordMorph θ W [.dot p] * pushRightMorph θ W a q =
      pushRightMorph θ W a q * wordMorph θ (W.pullLeft a q) [.dot p] := by
  rw [wordMorph_mul_pushRightMorph, pushRightMorph_mul_wordMorph θ _
    (M := W.pullLeft a q) (ops := [.dot p]) rfl]
  refine wordMorph_dot_map_cross_comm θ _ fun l hl => ?_
  have := mem_cycleWord.mp (List.mem_reverse.mp hl)
  simp only [ne_eq, Fin.ext_iff, val_adjLeft, val_adjRight]
  omega

end Dots

end KLRW
