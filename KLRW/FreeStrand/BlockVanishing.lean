/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Vanishing
public import KLRW.Standard.BlockMinuscule

/-! # Idempotents and dots that vanish inside one block, for a family of left ideals

`KLRW.Minuscule.Vanishing` shows that dots on a minuscule state lie in every two-sided ideal of the
KLRW algebra `A` that contains the idempotents of the left violated states. This file proves the
same inside one block of a state, and for left ideals.

Let `blk` assign a block to every position, and let `J N` be a left ideal of `A` for every state
`N`. The statement "a morphism `x` from `N` lies in the ideal" becomes `x ∈ J N`. We ask two
things of the family `J` (`KLRW.IsBlockIdealFamily`): right multiplication by a crossing from `N` to
`N'` inside a block of `blk` maps `J N'` to `J N`, and `J N` contains the idempotent `e_N` if `N`
has a red strand that is not the first strand of its block of `blk`.

Let `M` be a state with a red strand at the position `a`, followed by black strands up to the
position `p`, all in one block of `blk`. The pairing of a black strand is now the pairing
`KLRW.KLRWObject.blockPairingBefore` of its simple coroot with the weight of the strands between `a`
and this strand, with `a` included.

## Main definitions

* `KLRW.IsBlockIdealFamily blk J`: the two conditions above on the family `J`.
* `KLRW.KLRWObject.IsMinusculeBetween M a p`: the strand at `a` is red, and the strands strictly
  between `a` and `p` are black with pairing `1`.

## Main statements

* `KLRW.idemMorph_mem_and_dot_mem_of_blockPairingBefore`: let the strands strictly between `a` and
  `p` have pairing `1`. If the strand at `p` has pairing at most `0`, then `e_M ∈ J M`; if it has
  pairing `1`, then the dot on this strand lies in `J M`.

## Proof sketch

The proof is the induction on `p` of `KLRW.Minuscule.Vanishing`; the red strand at `a` takes the
place of the first strand. Every relation that is used there expresses `e_M`, or a dot on `M`, by
products `x * y` or `x * y * c`, where `y` is in the ideal by induction and `c` is the word of one
crossing from `M`. So it is enough that `J` consists of left ideals and is preserved by these
crossings. They are at positions between `a` and `p`, so they are inside a block of `blk`. If the
left neighbour of the strand is the red strand at `a`, then their crossing leads to a state in which
the red strand is not the first strand of its block, so its idempotent lies in the ideal.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Families of left ideals -/

/-- Let `J N` be a left ideal of the KLRW algebra for every state `N`, seen as a condition on the
morphisms from `N`. The family is a *block ideal family* for the block function `blk` if right
multiplication by the crossings inside the blocks of `blk` preserves it, and if `J N` contains the
idempotent of every state `N` in which a red strand is not the first strand of its block. -/
structure IsBlockIdealFamily {α : Type*} (blk : Fin P.numStrands → α)
    (J : KLRWObject P → Ideal (KLRWAlg θ P)) : Prop where
  /-- Right multiplication by a crossing inside a block preserves the family. -/
  mul_cross_mem : ∀ (N : KLRWObject P) (k : Fin (P.numStrands - 1)),
    blk (adjLeft k) = blk (adjRight k) →
    ∀ x ∈ J (N.afterCross k), x * wordMorph θ N [.cross k] ∈ J N
  /-- The family contains the idempotent of a state with a red strand inside a block. -/
  idemMorph_mem : ∀ (N : KLRWObject P) (k : Fin (P.numStrands - 1)),
    blk (adjLeft k) = blk (adjRight k) → (N.strandSeq (adjRight k)).color = .red →
    idemMorph θ N ∈ J N

section LeftIdeal

variable {I : Ideal (KLRWAlg θ P)} {M : KLRWObject P}

/-- A unit scalar does not affect membership in a left ideal. -/
lemma mem_ideal_of_isUnit_smul_mem {c : S} (hc : IsUnit c) {x : KLRWAlg θ P} (h : c • x ∈ I) :
    x ∈ I :=
  ((I.restrictScalars S).smul_mem_iff_of_isUnit hc).1 h

/-- A word lies in a left ideal if its part next to the source does. -/
lemma wordMorph_append_mem_ideal (pre mid : List (StrandGenOp P)) (h : wordMorph θ M mid ∈ I) :
    wordMorph θ M (pre ++ mid) ∈ I := by
  rw [wordMorph_append]
  exact I.mul_mem_left _ h

end LeftIdeal

/-! ## Transfer along one relation

Let `J` be a block ideal family. Each lemma uses one relation at a crossing or a braid of `M` to
show that `e_M`, or a dot on `M`, lies in `J M`. -/

namespace IsBlockIdealFamily

section Transfer

variable {α : Type*} {blk : Fin P.numStrands → α} {J : KLRWObject P → Ideal (KLRWAlg θ P)}
variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- A word that starts with a crossing inside a block lies in the family if a word in the middle,
directly after this crossing, does. -/
lemma wordMorph_append_append_cross_mem (hJ : IsBlockIdealFamily blk J)
    (hk : blk (adjLeft k) = blk (adjRight k)) (pre mid : List (StrandGenOp P))
    (h : wordMorph θ (M.afterCross k) mid ∈ J (M.afterCross k)) :
    wordMorph θ M (pre ++ mid ++ [.cross k]) ∈ J M := by
  rw [wordMorph_append]
  exact hJ.mul_cross_mem M k hk _ (wordMorph_append_mem_ideal pre mid h)

/-- A far crossing inside a block is invertible, so `e_M` lies in the family if the idempotent of
the crossed object does. -/
lemma idemMorph_mem_of_isFarCross (hJ : IsBlockIdealFamily blk J)
    (hb : blk (adjLeft k) = blk (adjRight k)) (hk : M.IsFarCross k)
    (h : idemMorph θ (M.afterCross k) ∈ J (M.afterCross k)) : idemMorph θ M ∈ J M := by
  obtain ⟨i, j, hij, hne, hadj⟩ := hk
  rw [← wordMorph_nil, ← wordMorph_bigon_far θ hij hne hadj]
  exact hJ.wordMorph_append_append_cross_mem hb [.cross k] [] h

/-- Dots slide through a far crossing inside a block. -/
lemma wordMorph_dot_mem_of_isFarCross (hJ : IsBlockIdealFamily blk J)
    (hb : blk (adjLeft k) = blk (adjRight k)) (hk : M.IsFarCross k)
    (h : wordMorph θ (M.afterCross k) [.dot (adjLeft k)] ∈ J (M.afterCross k)) :
    wordMorph θ M [.dot (adjRight k)] ∈ J M := by
  rw [wordMorph_dot_adjRight_eq_of_isFarCross hk]
  exact hJ.wordMorph_append_append_cross_mem hb [.cross k] [.dot (adjLeft k)] h

/-- At a crossing of black strands with adjacent labels, the bigon relation expresses the dot on
the right strand by the dot on the left strand and a word through the crossed object. -/
lemma wordMorph_dot_mem_of_adj (hJ : IsBlockIdealFamily blk J) (ht : ∀ d, IsUnit (θ.t d))
    (hb : blk (adjLeft k) = blk (adjRight k)) {i j : V} (hij : Γ.Adj i j)
    (hk : M.AtCross k (.black i) (.black j))
    (h : idemMorph θ (M.afterCross k) ∈ J (M.afterCross k))
    (hdot : wordMorph θ M [.dot (adjLeft k)] ∈ J M) :
    wordMorph θ M [.dot (adjRight k)] ∈ J M := by
  refine mem_ideal_of_isUnit_smul_mem (ht ⟨(j, i), hij.symm⟩) ?_
  rw [eq_sub_of_add_eq' (wordMorph_bigon_adjacent θ hij hk).symm]
  exact sub_mem (hJ.wordMorph_append_append_cross_mem hb [.cross k] [] h)
    (Submodule.smul_of_tower_mem _ _ hdot)

/-- At a crossing of a red strand and a black strand inside a block, the power of the dot in the
bigon relation lies in the family, because the crossed object has a red strand inside a block. -/
lemma wordMorph_replicate_dot_mem_of_red (hJ : IsBlockIdealFamily blk J)
    (hu : ∀ i, IsUnit (θ.u i)) (hb : blk (adjLeft k) = blk (adjRight k)) {m : Fin numRed} {j : V}
    (hk : M.AtCross k (.red m) (.black j)) :
    wordMorph θ M (List.replicate (P.redStrands m j) (.dot (adjRight k))) ∈ J M := by
  refine mem_ideal_of_isUnit_smul_mem ((hu j).pow (P.redStrands m j)) ?_
  rw [← wordMorph_bigon_red_left θ hk]
  refine hJ.wordMorph_append_append_cross_mem hb [.cross k] [] (hJ.idemMorph_mem _ k hb ?_)
  rw [M.afterCross_strandSeq (by simp [KLRWObject.BothRed, hk.2]), Function.comp_apply,
    adjSwap_adjRight, hk.1]
  rfl

/-- If the dot on the left one of two black strands with the same label lies in the family, then
so does their crossing. -/
lemma wordMorph_cross_mem_of_sameBlack (hJ : IsBlockIdealFamily blk J)
    (hr : ∀ i, IsUnit (θ.r i)) (hb : blk (adjLeft k) = blk (adjRight k)) {j : V}
    (hk : M.SameBlack k j) (h : wordMorph θ M [.dot (adjLeft k)] ∈ J M) :
    wordMorph θ M [.cross k] ∈ J M := by
  have hend : strandGenSeqEnd M [.cross k] = M := M.afterCross_of_sameBlack hk
  have hrel := congrArg (· * wordMorph θ M [.cross k]) (wordMorph_dot_cross_right θ hk)
  simp only [sub_mul, smul_mul_assoc, wordMorph_mul_wordMorph θ M M hend, List.cons_append,
    List.nil_append] at hrel
  rw [wordMorph_cons, wordMorph_bigon_same θ hk, mul_zero] at hrel
  refine mem_ideal_of_isUnit_smul_mem (hr j) ?_
  rw [← sub_eq_zero.1 hrel.symm]
  exact hJ.wordMorph_append_append_cross_mem hb [.cross k] [.dot (adjLeft k)]
    ((M.afterCross_of_sameBlack hk).symm ▸ h)

/-- The nilHecke relations: if the dot on the left one of two black strands with the same label
lies in the family, then so does `e_M`. -/
lemma idemMorph_mem_of_sameBlack (hJ : IsBlockIdealFamily blk J) (hr : ∀ i, IsUnit (θ.r i))
    (hb : blk (adjLeft k) = blk (adjRight k)) {j : V} (hk : M.SameBlack k j)
    (h : wordMorph θ M [.dot (adjLeft k)] ∈ J M) : idemMorph θ M ∈ J M := by
  have hcross := hJ.wordMorph_cross_mem_of_sameBlack hr hb hk h
  refine mem_ideal_of_isUnit_smul_mem (hr j) ?_
  rw [← wordMorph_nil, ← sub_eq_of_eq_add' (sub_eq_iff_eq_add.1
    (wordMorph_dot_cross_right θ hk).symm)]
  exact sub_mem (wordMorph_append_mem_ideal [.cross k] [.dot (adjLeft k)] h)
    (wordMorph_append_mem_ideal [.dot (adjRight k)] [.cross k] hcross)

/-- The braid relation of black strands `j`, `i`, `j` with adjacent labels expresses `e_M` by two
words, through the two objects reached by one crossing of the braid. -/
lemma idemMorph_mem_of_braidAdjacent (hJ : IsBlockIdealFamily blk J) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) {b : Fin (P.numStrands - 2)} {i j : V} (hb : M.BraidAdjacent b j i)
    (hbL : blk (braidLeft b) = blk (braidMid b)) (hbR : blk (braidMid b) = blk (braidRight b))
    (hleft : idemMorph θ (M.afterCross (braidCrossLeft b)) ∈ J (M.afterCross (braidCrossLeft b)))
    (hright : idemMorph θ (M.afterCross (braidCrossRight b)) ∈
      J (M.afterCross (braidCrossRight b))) : idemMorph θ M ∈ J M := by
  refine mem_ideal_of_isUnit_smul_mem ((hr j).mul (ht ⟨(j, i), hb.1⟩)) ?_
  rw [← wordMorph_nil, ← sub_eq_of_eq_add' (wordMorph_braid_adjacent' θ hb)]
  exact sub_mem
    (hJ.wordMorph_append_append_cross_mem (k := braidCrossLeft b) hbL [.cross _, .cross _] []
      hleft)
    (hJ.wordMorph_append_append_cross_mem (k := braidCrossRight b) hbR [.cross _, .cross _] []
      hright)

end Transfer

end IsBlockIdealFamily

/-! ## The pairing inside a block and crossings -/

namespace KLRWObject

variable [DecidableRel Γ.Adj] {M : KLRWObject P} {k : Fin (P.numStrands - 1)}
variable {a p : Fin P.numStrands}

/-- A far crossing does not change the pairing of the strands with the weight of their block: the
pairing of the strand at `q` after the crossing is its pairing before the crossing, at its previous
position. -/
lemma IsFarCross.blockPairingBefore_afterCross (hk : M.IsFarCross k) {q : Fin P.numStrands} {i : V}
    (hq : M.strandSeq (adjSwap k q) = .black i) :
    (M.afterCross k).blockPairingBefore q i = M.blockPairingBefore (adjSwap k q) i := by
  obtain ⟨b, c, ⟨hL, hR⟩, hne, hadj⟩ := hk
  have hl : (M.strandSeq (adjLeft k)).color = .black := by rw [hL]; rfl
  have hr : (M.strandSeq (adjRight k)).color = .black := by rw [hR]; rfl
  rcases eq_or_ne q (adjRight k) with rfl | hqR
  · rw [adjSwap_adjRight, hL] at hq
    rw [blockPairingBefore_afterCross_adjRight hl hr, adjSwap_adjRight, hR,
      ← StrandData.black.inj hq, StrandData.pairing_black_of_far hne.symm (fun h => hadj h.symm),
      add_zero]
  rw [blockPairingBefore_afterCross_of_ne hl hr hqR]
  rcases eq_or_ne q (adjLeft k) with rfl | hqL
  · rw [adjSwap_adjLeft, hR] at hq
    rw [adjSwap_adjLeft, KLRWObject.blockPairingBefore_adjRight hr, hL, ← StrandData.black.inj hq,
      StrandData.pairing_black_of_far hne hadj, add_zero]
  · rw [adjSwap_apply_of_ne k hqL hqR]

/-- The strand of `M` at the position `a` is red, and the strands strictly between the positions `a`
and `p` are black, and each of them subtracts a simple root that has pairing `1` with the weight of
the strands from `a` on to its left. So the labels of the strands between `a` and `p` form a
minuscule word for the label of the red strand. -/
structure IsMinusculeBetween (M : KLRWObject P) (a p : Fin P.numStrands) : Prop where
  /-- The strand at `a` is red. -/
  color_eq_red : (M.strandSeq a).color = .red
  /-- The strands between `a` and `p` are black and have pairing `1`. -/
  exists_black : ∀ q, a < q → q < p → ∃ i, M.strandSeq q = .black i ∧ M.blockPairingBefore q i = 1

namespace IsMinusculeBetween

/-- If the strands between `a` and `p` are minuscule, so are those between `a` and a position to
the left of `p`. -/
lemma of_le {q : Fin P.numStrands} (hM : M.IsMinusculeBetween a p) (hqp : q ≤ p) :
    M.IsMinusculeBetween a q :=
  ⟨hM.1, fun s hs hsq => hM.2 s hs (hsq.trans_le hqp)⟩

/-- A crossing of two black strands to the right of the strands between `a` and `p` does not change
that these are minuscule. -/
lemma afterCross_of_le {i j : V} (hM : M.IsMinusculeBetween a p)
    (hk : M.AtCross k (.black i) (.black j)) (hak : a < adjLeft k) (hp : p ≤ adjLeft k) :
    (M.afterCross k).IsMinusculeBetween a p := by
  have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
  refine ⟨?_, fun q haq hq => ?_⟩
  · rw [afterCross_strandSeq_of_ne hak.ne (hak.trans hlt).ne, hM.1]
  have hqL := hq.trans_le hp
  rw [afterCross_strandSeq_of_ne hqL.ne (hqL.trans hlt).ne]
  simpa only [blockPairingBefore_afterCross_of_ne (by rw [hk.1]; rfl) (by rw [hk.2]; rfl)
    (hqL.trans hlt).ne] using hM.2 q haq hq

/-- A far crossing of two strands between `a` and `p` preserves that the strands between `a` and `p`
are minuscule. -/
lemma afterCross_of_isFarCross (hM : M.IsMinusculeBetween a p) (hk : M.IsFarCross k)
    (hak : a < adjLeft k) (hp : adjRight k < p) : (M.afterCross k).IsMinusculeBetween a p := by
  refine ⟨(hk.color_afterCross a).trans hM.1, fun q haq hq => ?_⟩
  have hval := adjSwap_val k q
  simp only [Fin.lt_def, val_adjLeft, val_adjRight] at hak hp haq hq
  obtain ⟨i, hi, hi1⟩ := hM.2 (adjSwap k q) (by rw [Fin.lt_def]; split_ifs at hval <;> omega)
    (by rw [Fin.lt_def]; split_ifs at hval <;> omega)
  refine ⟨i, ?_, (hk.blockPairingBefore_afterCross hi).trans hi1⟩
  rw [M.afterCross_strandSeq hk.not_bothRed, Function.comp_apply, hi]

/-- One step of `neg_one_le_blockPairingBefore`, past a black strand. -/
lemma neg_one_le_blockPairingBefore_adjRight {i j : V} (hi : M.strandSeq (adjLeft k) = .black i)
    (hi1 : M.blockPairingBefore (adjLeft k) i = 1) (hak : a < adjLeft k)
    (hr : (M.strandSeq (adjRight k)).color = .black)
    (h : -1 ≤ M.blockPairingBefore (adjLeft k) j ∧ (M.blockPairingBefore (adjLeft k) j = -1 →
      ∃ q < adjLeft k, a < q ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < adjLeft k →
        ∃ c, M.strandSeq s = .black c ∧ c ≠ j ∧ ¬ Γ.Adj c j)) :
    -1 ≤ M.blockPairingBefore (adjRight k) j ∧ (M.blockPairingBefore (adjRight k) j = -1 →
      ∃ q < adjRight k, a < q ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < adjRight k →
        ∃ c, M.strandSeq s = .black c ∧ c ≠ j ∧ ¬ Γ.Adj c j) := by
  have hlt (s : Fin P.numStrands) : s < adjRight k ↔ s < adjLeft k ∨ s = adjLeft k := by
    simp only [Fin.lt_def, Fin.ext_iff, val_adjLeft, val_adjRight]; omega
  rw [KLRWObject.blockPairingBefore_adjRight hr, hi]
  rcases eq_or_ne i j with rfl | hij
  · rw [hi1, StrandData.pairing_black_self]
    exact ⟨by decide, fun _ => ⟨adjLeft k, (hlt _).2 (.inr rfl), hak, hi, fun s h₁ h₂ =>
      (((hlt s).1 h₂).elim h₁.not_gt h₁.ne').elim⟩⟩
  by_cases hadj : Γ.Adj i j
  · rw [StrandData.pairing_black_of_adj hadj]
    exact ⟨by omega, fun h' => by omega⟩
  rw [StrandData.pairing_black_of_far hij hadj, add_zero]
  refine ⟨h.1, fun h' => ?_⟩
  obtain ⟨q, hq, hq0, hqj, hfar⟩ := h.2 h'
  exact ⟨q, (hlt q).2 (.inl hq), hq0, hqj, fun s h₁ h₂ => ((hlt s).1 h₂).elim (hfar s h₁)
    fun e => ⟨i, e ▸ hi, hij, hadj⟩⟩

/-- Let the strand at `a` be red, let the strands strictly between `a` and `p` be minuscule, and let
the strand at `p` be black. Then every simple coroot has pairing at least `-1` with the weight of
the strands from `a` on to the left of `p`. If the pairing for `j` is `-1`, then some strand between
`a` and `p` is black with label `j`, and all the strands between it and `p` are black with labels
far from `j`. -/
lemma neg_one_le_blockPairingBefore (hM : M.IsMinusculeBetween a p) (hap : a < p)
    (hp : (M.strandSeq p).color = .black) (j : V) :
    -1 ≤ M.blockPairingBefore p j ∧ (M.blockPairingBefore p j = -1 →
      ∃ q < p, a < q ∧ M.strandSeq q = .black j ∧ ∀ s, q < s → s < p →
        ∃ c, M.strandSeq s = .black c ∧ c ≠ j ∧ ¬ Γ.Adj c j) := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    obtain ⟨k, rfl⟩ := exists_adjRight_eq (Nat.zero_lt_of_lt hap)
    have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
    rcases (Fin.le_def.2 (Nat.le_of_lt_succ hap) : a ≤ adjLeft k).eq_or_lt with rfl | hak
    · have := StrandData.pairing_nonneg_of_color_eq_red (P := P) hM.1 j
      rw [KLRWObject.blockPairingBefore_adjRight hp, blockPairingBefore_of_color_eq_red hM.1]
      exact ⟨by omega, fun h => by omega⟩
    obtain ⟨i, hi, hi1⟩ := hM.2 (adjLeft k) hak hlt
    exact neg_one_le_blockPairingBefore_adjRight hi hi1 hak hp
      (ih _ hlt (hM.of_le hlt.le) hak (by rw [hi]; rfl))

end IsMinusculeBetween

end KLRWObject

/-! ## The induction -/

section Induction

variable [DecidableRel Γ.Adj] {α : Type*} {blk : Fin P.numStrands → α}
variable {J : KLRWObject P → Ideal (KLRWAlg θ P)} {M : KLRWObject P}
variable {k : Fin (P.numStrands - 1)} {a : Fin P.numStrands}

namespace IsBlockIdealFamily

/-- The braid step of the induction: the strands `j`, `i`, `j` with adjacent labels are
neighbours, and the pairing of `j` before the middle strand is at most `0`. -/
lemma idemMorph_mem_of_braidAdjacent_of_blockPairingBefore_nonpos (hJ : IsBlockIdealFamily blk J)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) {b : Fin (P.numStrands - 2)} {i j : V}
    (ih : ∀ q < braidRight b, a < q → ∀ (N : KLRWObject P) (c : V), N.IsMinusculeBetween a q →
      N.strandSeq q = .black c → N.blockPairingBefore q c ≤ 0 → idemMorph θ N ∈ J N)
    (hblk : ∀ q, a ≤ q → q ≤ braidRight b → blk q = blk a)
    (hM : M.IsMinusculeBetween a (braidRight b)) (hab : a < braidLeft b)
    (hb : M.BraidAdjacent b j i) (hj : M.blockPairingBefore (braidMid b) j ≤ 0) :
    idemMorph θ M ∈ J M := by
  have hLM : braidLeft b < braidMid b := Nat.lt_succ_self b.val
  have hMR : braidMid b < braidRight b := Nat.lt_succ_self (b.val + 1)
  obtain ⟨hadj, hL, hmid, hR⟩ := hb
  have hcl : (M.strandSeq (braidLeft b)).color = .black := by rw [hL]; rfl
  have hcm : (M.strandSeq (braidMid b)).color = .black := by rw [hmid]; rfl
  have hcr : (M.strandSeq (braidRight b)).color = .black := by rw [hR]; rfl
  obtain ⟨c, hc, hc1⟩ := hM.2 _ (hab.trans hLM) hMR
  obtain rfl := StrandData.black.inj (hmid.symm.trans hc)
  have hi := M.blockPairingBefore_adjRight (k := braidCrossLeft b) hcm i
  rw [adjRight_braidCrossLeft, adjLeft_braidCrossLeft, hc1, hL,
    StrandData.pairing_black_of_adj hadj] at hi
  have hbl := hblk _ hab.le (hLM.trans hMR).le
  have hbm := hblk _ (hab.trans hLM).le hMR.le
  refine hJ.idemMorph_mem_of_braidAdjacent hr ht ⟨hadj, hL, hmid, hR⟩ (hbl.trans hbm.symm)
    (hbm.trans (hblk _ (hab.trans (hLM.trans hMR)).le le_rfl).symm)
    (ih _ (hLM.trans hMR) hab _ i
      ((hM.of_le (hLM.trans hMR).le).afterCross_of_le ⟨hL, hmid⟩ hab le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hmid) ?_)
    (ih _ hMR (hab.trans hLM) _ j
      ((hM.of_le hMR.le).afterCross_of_le ⟨hmid, hR⟩ (hab.trans hLM) le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hR) ?_)
  · rw [M.blockPairingBefore_afterCross_of_ne (k := braidCrossLeft b) hcl hcm hLM.ne]
    omega
  · rwa [M.blockPairingBefore_afterCross_of_ne (k := braidCrossRight b) hcm hcr hMR.ne]

/-- The case of the induction in which the strand `j` at the right of the crossing `k` has an
adjacent label `i` on its left and pairing at most `0`: an earlier strand `j`, at the position
`q`, is moved to the right by `d` far crossings, until the braid relation applies. -/
lemma idemMorph_mem_of_adj_of_far_between (hJ : IsBlockIdealFamily blk J)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) {i j : V} (hij : Γ.Adj i j)
    (ih : ∀ q < adjRight k, a < q → ∀ (N : KLRWObject P) (c : V), N.IsMinusculeBetween a q →
      N.strandSeq q = .black c → N.blockPairingBefore q c ≤ 0 → idemMorph θ N ∈ J N)
    (hblk : ∀ q, a ≤ q → q ≤ adjRight k → blk q = blk a)
    (d : ℕ) {q : Fin P.numStrands} (hd : q.val + d + 1 = k.val) (haq : a < q)
    (hM : M.IsMinusculeBetween a (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hq : M.strandSeq q = .black j) (hj : M.blockPairingBefore (adjLeft k) j ≤ 0)
    (hfar : ∀ s, q < s → s < adjLeft k →
      ∃ c, M.strandSeq s = .black c ∧ c ≠ j ∧ ¬ Γ.Adj c j) : idemMorph θ M ∈ J M := by
  induction d generalizing M q with
  | zero =>
    obtain ⟨b, rfl⟩ : ∃ b : Fin (P.numStrands - 2), braidCrossRight b = k :=
      ⟨⟨q.val, by omega⟩, Fin.ext hd⟩
    obtain rfl : q = braidLeft b := Fin.ext (Nat.succ.inj hd)
    exact hJ.idemMorph_mem_of_braidAdjacent_of_blockPairingBefore_nonpos hr ht ih hblk hM haq
      ⟨hij.symm, hq, hk.1, hk.2⟩ hj
  | succ d ihd =>
    obtain ⟨l, rfl⟩ : ∃ l : Fin (P.numStrands - 1), adjLeft l = q := ⟨⟨q.val, by omega⟩, rfl⟩
    rw [val_adjLeft] at hd
    have hl0 : adjLeft l < adjRight l := Nat.lt_succ_self l.val
    have hlL : adjRight l < adjLeft k := by rw [Fin.lt_def, val_adjRight, val_adjLeft]; omega
    have hlR : adjRight l < adjRight k := hlL.trans (Nat.lt_succ_self k.val)
    obtain ⟨c, hc, hcj, hadj⟩ := hfar (adjRight l) hl0 hlL
    have hl : M.IsFarCross l := ⟨j, c, ⟨hq, hc⟩, hcj.symm, fun h => hadj h.symm⟩
    refine hJ.idemMorph_mem_of_isFarCross ((hblk _ haq.le (hl0.trans hlR).le).trans
      (hblk _ (haq.trans hl0).le hlR.le).symm) hl
      (ihd (q := adjRight l) (by rw [val_adjRight]; omega) (haq.trans hl0)
        (hM.afterCross_of_isFarCross hl haq hlR) ⟨?_, ?_⟩ ?_ ?_ fun s h₁ h₂ => ?_)
    · rw [KLRWObject.afterCross_strandSeq_of_lt hlL, hk.1]
    · rw [KLRWObject.afterCross_strandSeq_of_lt hlR, hk.2]
    · rw [M.afterCross_strandSeq hl.not_bothRed, Function.comp_apply, adjSwap_adjRight, hq]
    · rwa [M.blockPairingBefore_afterCross_of_ne (by rw [hq]; rfl) (by rw [hc]; rfl) hlL.ne']
    · rw [KLRWObject.afterCross_strandSeq_of_lt h₁]
      exact hfar s (hl0.trans h₁) h₂

/-- The case of the induction in which the left neighbour of the strand is the red strand of the
block. -/
lemma mem_of_color_eq_red (hJ : IsBlockIdealFamily blk J) (hu : ∀ i, IsUnit (θ.u i)) {j : V}
    (hb : blk (adjLeft k) = blk (adjRight k)) (hL : (M.strandSeq (adjLeft k)).color = .red)
    (hR : M.strandSeq (adjRight k) = .black j) :
    (M.blockPairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ J M) ∧
      (M.blockPairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ J M) := by
  have hk : M.AtCross k (.red _) (.black j) := ⟨StrandData.eq_red_redIndex _ hL, hR⟩
  have h := hJ.wordMorph_replicate_dot_mem_of_red hu hb hk
  rw [hk.blockPairingBefore_adjRight]
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rwa [show P.redStrands _ j = 0 by omega] at h
  · rwa [show P.redStrands _ j = 1 by omega] at h

/-- The case of the induction in which the left neighbour of the strand is black with an adjacent
label. -/
lemma mem_of_adj (hJ : IsBlockIdealFamily blk J) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) {i j : V} (hij : Γ.Adj i j)
    (ih : ∀ q < adjRight k, a < q → ∀ (N : KLRWObject P) (c : V), N.IsMinusculeBetween a q →
      N.strandSeq q = .black c → (N.blockPairingBefore q c ≤ 0 → idemMorph θ N ∈ J N) ∧
        (N.blockPairingBefore q c = 1 → wordMorph θ N [.dot q] ∈ J N))
    (hblk : ∀ q, a ≤ q → q ≤ adjRight k → blk q = blk a) (hak : a < adjLeft k)
    (hM : M.IsMinusculeBetween a (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hi1 : M.blockPairingBefore (adjLeft k) i = 1) :
    (M.blockPairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ J M) ∧
      (M.blockPairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ J M) := by
  have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
  have hcl : (M.strandSeq (adjLeft k)).color = .black := by rw [hk.1]; rfl
  have hcr : (M.strandSeq (adjRight k)).color = .black := by rw [hk.2]; rfl
  have hML := hM.of_le hlt.le
  rw [M.blockPairingBefore_adjRight hcr, hk.1, StrandData.pairing_black_of_adj hij]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hge, hrun⟩ := hML.neg_one_le_blockPairingBefore hak hcl j
    obtain ⟨q, hq, haq, hqj, hfar⟩ := hrun (by omega)
    rw [Fin.lt_def, val_adjLeft] at hq
    exact hJ.idemMorph_mem_of_adj_of_far_between hr ht hij
      (fun q hq haq N c h₁ h₂ => (ih q hq haq N c h₁ h₂).1) hblk (k.val - q.val - 1) (by omega)
      haq hM hk hqj (by omega) hfar
  · refine hJ.wordMorph_dot_mem_of_adj ht ((hblk _ hak.le hlt.le).trans
      (hblk _ (hak.trans hlt).le le_rfl).symm) hij hk ?_ ((ih _ hlt hak M i hML hk.1).2 hi1)
    refine (ih _ hlt hak _ j (hML.afterCross_of_le hk hak le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hk.2)).1 ?_
    rw [M.blockPairingBefore_afterCross_of_ne hcl hcr hlt.ne]
    omega

/-- The case of the induction in which the left neighbour of the strand is black. -/
lemma mem_of_black (hJ : IsBlockIdealFamily blk J) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) {i j : V}
    (ih : ∀ q < adjRight k, a < q → ∀ (N : KLRWObject P) (c : V), N.IsMinusculeBetween a q →
      N.strandSeq q = .black c → (N.blockPairingBefore q c ≤ 0 → idemMorph θ N ∈ J N) ∧
        (N.blockPairingBefore q c = 1 → wordMorph θ N [.dot q] ∈ J N))
    (hblk : ∀ q, a ≤ q → q ≤ adjRight k → blk q = blk a) (hak : a < adjLeft k)
    (hM : M.IsMinusculeBetween a (adjRight k)) (hk : M.AtCross k (.black i) (.black j))
    (hi1 : M.blockPairingBefore (adjLeft k) i = 1) :
    (M.blockPairingBefore (adjRight k) j ≤ 0 → idemMorph θ M ∈ J M) ∧
      (M.blockPairingBefore (adjRight k) j = 1 → wordMorph θ M [.dot (adjRight k)] ∈ J M) := by
  have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
  have hcl : (M.strandSeq (adjLeft k)).color = .black := by rw [hk.1]; rfl
  have hcr : (M.strandSeq (adjRight k)).color = .black := by rw [hk.2]; rfl
  have hML := hM.of_le hlt.le
  have hb := (hblk _ hak.le hlt.le).trans (hblk _ (hak.trans hlt).le le_rfl).symm
  by_cases hadj : Γ.Adj i j
  · exact hJ.mem_of_adj hr ht hadj ih hblk hak hM hk hi1
  rcases eq_or_ne i j with rfl | hij
  · refine ⟨fun _ => hJ.idemMorph_mem_of_sameBlack hr hb hk
      ((ih _ hlt hak M i hML hk.1).2 hi1), ?_⟩
    rw [M.blockPairingBefore_adjRight hcr, hk.1, hi1, StrandData.pairing_black_self]
    exact fun h => absurd h (by decide)
  · have hfar : M.IsFarCross k := ⟨i, j, hk, hij, hadj⟩
    have h := ih _ hlt hak _ j (hML.afterCross_of_le hk hak le_rfl)
      (KLRWObject.afterCross_strandSeq_adjLeft hk.2)
    rw [M.blockPairingBefore_afterCross_of_ne hcl hcr hlt.ne] at h
    rw [M.blockPairingBefore_adjRight hcr, hk.1, StrandData.pairing_black_of_far hij hadj, add_zero]
    exact ⟨fun h' => hJ.idemMorph_mem_of_isFarCross hb hfar (h.1 h'),
      fun h' => hJ.wordMorph_dot_mem_of_isFarCross hb hfar (h.2 h')⟩

/-- **The main induction.** Let `J` be a block ideal family for `blk`. Let the strand of `M` at `a`
be red, let the strands strictly between `a` and `p` be minuscule, let the strand at `p` be black
with label `j`, and let `blk` be constant on the positions from `a` to `p`. If the pairing of the
strand at `p` is at most `0`, then `e_M ∈ J M`; if it is `1`, then the dot on this strand lies in
`J M`. -/
theorem idemMorph_mem_and_dot_mem_of_isMinusculeBetween (hJ : IsBlockIdealFamily blk J)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    {p : Fin P.numStrands} {j : V} (hap : a < p) (hblk : ∀ q, a ≤ q → q ≤ p → blk q = blk a)
    (hM : M.IsMinusculeBetween a p) (hp : M.strandSeq p = .black j) :
    (M.blockPairingBefore p j ≤ 0 → idemMorph θ M ∈ J M) ∧
      (M.blockPairingBefore p j = 1 → wordMorph θ M [.dot p] ∈ J M) := by
  induction p using WellFoundedLT.induction generalizing M j with
  | ind p ih =>
    obtain ⟨k, rfl⟩ := exists_adjRight_eq (Nat.zero_lt_of_lt hap)
    have hlt : adjLeft k < adjRight k := Nat.lt_succ_self k.val
    rcases (Fin.le_def.2 (Nat.le_of_lt_succ hap) : a ≤ adjLeft k).eq_or_lt with rfl | hak
    · exact hJ.mem_of_color_eq_red hu (hblk _ hlt.le le_rfl).symm hM.1 hp
    · obtain ⟨i, hi, hi1⟩ := hM.2 _ hak hlt
      exact hJ.mem_of_black hr ht (fun q hq haq N c => ih q hq haq
        fun s h₁ h₂ => hblk s h₁ (h₂.trans hq.le)) hblk hak hM ⟨hi, hp⟩ hi1

end IsBlockIdealFamily

/-- **Vanishing inside one block, for a family of left ideals.** For every state `N` let `J N` be a
left ideal of the KLRW algebra. Assume that right multiplication by the crossings inside the blocks
of `blk` preserves the family, and that `e_N ∈ J N` if a red strand of `N` is not the first strand
of its block of `blk`. Let the strand of `M` at `a` be red, followed by black strands up to the
position `p`, all in one block of `blk`, and let the strands strictly between `a` and `p` have
pairing `1` with the weight of the strands of their block to their left. If the strand at `p` has
pairing at most `0`, then `e_M ∈ J M`; if it has pairing `1`, then the dot on it lies in `J M`. -/
theorem idemMorph_mem_and_dot_mem_of_blockPairingBefore
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hcross : ∀ (N : KLRWObject P) (k : Fin (P.numStrands - 1)),
      blk (adjLeft k) = blk (adjRight k) →
      ∀ x ∈ J (N.afterCross k), x * wordMorph θ N [.cross k] ∈ J N)
    (hviol : ∀ (N : KLRWObject P) (k : Fin (P.numStrands - 1)),
      blk (adjLeft k) = blk (adjRight k) → (N.strandSeq (adjRight k)).color = .red →
      idemMorph θ N ∈ J N)
    {p : Fin P.numStrands} {j : V} (ha : (M.strandSeq a).color = .red) (hap : a < p)
    (hblack : ∀ q, a < q → q < p → (M.strandSeq q).color = .black)
    (hblk : ∀ q, a ≤ q → q ≤ p → blk q = blk a)
    (hmin : ∀ q i, a < q → q < p → M.strandSeq q = .black i → M.blockPairingBefore q i = 1)
    (hp : M.strandSeq p = .black j) :
    (M.blockPairingBefore p j ≤ 0 → idemMorph θ M ∈ J M) ∧
      (M.blockPairingBefore p j = 1 → wordMorph θ M [.dot p] ∈ J M) := by
  refine IsBlockIdealFamily.idemMorph_mem_and_dot_mem_of_isMinusculeBetween ⟨hcross, hviol⟩
    hr ht hu hap hblk ⟨ha, fun q haq hq => ?_⟩ hp
  rcases hs : M.strandSeq q with i | m
  · exact ⟨i, rfl, hmin q i haq hq hs⟩
  · simpa [hs] using hblack q haq hq

end Induction

end KLRW
