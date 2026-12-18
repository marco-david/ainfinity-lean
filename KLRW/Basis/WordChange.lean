/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.ReducedWord
public import KLRW.Basis.Spanning

/-! # Changing reduced words modulo fewer crossings

The basis theorem uses one reduced word for each permutation, the normal word. This file shows
that every reduced word `w` is congruent to the normal word with the same permutation, modulo
words with fewer crossings: the change from normal words to other reduced words is unitriangular
for the filtration by the number of crossings.

## Main results

* `KLRW.exists_isNormalWord_cross_sub_mem_lowerSpan`: a crossing `ψ_k` on top of a normal word
  `v` with `c` crossings that crosses two strands that have not crossed yet is, up to words with at
  most `c` crossings, the normal word of the permutation `s_k ∘ wordPerm v`, with coefficient `1`.
* `KLRW.wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent`: if the two strands have already
  crossed, then `ψ_k ψ_v e_X` is a combination of words with at most `c` crossings.
* `KLRW.exists_isNormalWord_sub_mem_lowerSpan`: a reduced word `w` is, up to words with fewer
  crossings, the normal word with the same permutation.

## Proof

A normal word on the first `m + 1` strands is `cycleWord j m ++ w` with `w` normal on the first
`m` strands. A crossing `ψ_k` on top of it commutes with the cycle word (`k + 1 < j`), extends it
(`k + 1 = j`), forms a bigon with its first crossing (`k = j`), or passes it with one braid
relation and becomes `ψ_{k-1}` (`j < k`), as in the spanning proof (`Spanning.lean`). The
commutations are exact, and the braid relation and the bigon only add words with fewer crossings;
so the coefficient of the resulting normal word is `1`. The bigon case is the one where the two
strands have crossed already (`not_isLeftAscent_cyclePerm_mul_self`).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X : KLRWObject P}

/-! ## A crossing on top of a normal word -/

/-- A crossing to the left of a cycle word commutes with it. -/
lemma wordMorph_cross_cycleWord_append_eq {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k : Fin (P.numStrands - 1)} (hkj : k.val + 1 < j) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) =
      wordMorph θ X ((cycleWord j m).map .cross ++ (k :: w).map .cross) := by
  simpa using wordMorph_cross_cycleWord_comm (θ := θ) X [] (w.map .cross) k j m (.inl hkj)

/-- A crossing inside a cycle word passes it with one braid relation, becoming the crossing one
position to the left, up to words with fewer crossings: a congruence for the word with the
crossing passed gives one for the word with the crossing on top. -/
lemma wordMorph_cross_cycleWord_append_sub_mem_of_gt {m j : ℕ}
    {v : List (Fin (P.numStrands - 1))} {k' k : Fin (P.numStrands - 1)} (hk : k'.val + 1 = k.val)
    (hjk : j ≤ k'.val) (hkm : k.val < m) {y : KLRWAlg θ P}
    (h : wordMorph θ X ((cycleWord j m ++ k' :: v).map .cross) - y ∈
      lowerSpan θ X .univ ((cycleWord j m ++ v).length + 1)) :
    wordMorph θ X ((k :: (cycleWord j m ++ v)).map .cross) - y ∈
      lowerSpan θ X .univ ((cycleWord j m ++ v).length + 1) := by
  simpa using add_mem (wordMorph_cross_cycleWord_sub_mem_lowerSpan (θ := θ) (X := X) hk hjk hkm
    fun l _ => Set.mem_univ l) h

/-- **A crossing on top of a normal word, when the two strands have not crossed yet.** If `w` is
a normal word on the first `m` strands, `k + 1 < m`, and the strands at the positions `k` and
`k + 1` on top of `w` have not crossed in `w`, then `ψ_k ψ_w e_X` is the normal word `w'` of the
permutation `s_k ∘ wordPerm w`, with coefficient `1`, up to words with at most as many crossings
as `w`. -/
theorem exists_isNormalWord_cross_sub_mem_lowerSpan {m : ℕ} {w : List (Fin (P.numStrands - 1))}
    (hw : IsNormalWord m w) (k : Fin (P.numStrands - 1)) (hk : k.val + 1 < m)
    (hasc : IsLeftAscent (wordPerm w) k) :
    ∃ w', IsNormalWord m w' ∧ w'.length = w.length + 1 ∧ wordPerm w' = adjSwap k * wordPerm w ∧
      wordMorph θ X ((k :: w).map .cross) - wordMorph θ X (w'.map .cross) ∈
        lowerSpan θ X .univ (w.length + 1) := by
  induction hw generalizing k with
  | zero => omega
  | @succ m v j hj hm hv ih =>
    rw [wordPerm_append, wordPerm_cycleWord] at hasc ⊢
    rcases lt_or_ge (k.val + 1) j with hkj | hkj
    · obtain ⟨w', hw', hlen, hperm, hsub⟩ :=
        ih k (by omega) ((isLeftAscent_cyclePerm_mul_iff_of_lt hkj).mp hasc)
      refine ⟨_, .succ j hj hm hw', by simp [hlen, Nat.add_assoc], ?_, ?_⟩
      · rw [wordPerm_append, wordPerm_cycleWord, hperm, ← mul_assoc, ← mul_assoc,
          adjSwap_mul_cyclePerm_of_lt hkj]
      · rw [wordMorph_cross_cycleWord_append_eq hkj, List.map_append]
        simpa [Nat.add_assoc] using wordMorph_append_sub_mem_lowerSpan
          ((cycleWord j m).map .cross) (crossingsIn_univ _) hsub
    rcases hkj.eq_or_lt with hkj | hkj
    · have hcyc : k :: cycleWord j m = cycleWord k.val m := by
        rw [cycleWord_eq_cons (by omega : k.val < m), hkj]
      refine ⟨_, .succ k.val (by omega) hm hv, ?_, ?_, ?_⟩
      · simp [← hcyc]
      · rw [wordPerm_append, ← hcyc, wordPerm_cons, wordPerm_cycleWord, mul_assoc]
      · rw [← List.cons_append, hcyc, sub_self]
        exact zero_mem _
    rcases (Nat.lt_succ_iff.mp hkj).eq_or_lt with hkj | hkj
    · subst hkj
      exact absurd hasc (not_isLeftAscent_cyclePerm_mul_self
        (fun _ hp => hv.wordPerm_apply_of_le hp) hm (by omega))
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (P.numStrands - 1), k'.val + 1 = k.val :=
      ⟨⟨k.val - 1, by omega⟩, by dsimp only; omega⟩
    obtain ⟨w', hw', hlen, hperm, hsub⟩ := ih k' (by omega)
      ((isLeftAscent_cyclePerm_mul_iff_of_gt hm hk' (by omega) (by omega)).mp hasc)
    refine ⟨_, .succ j hj hm hw', by simp [hlen, Nat.add_assoc], ?_, ?_⟩
    · rw [wordPerm_append, wordPerm_cycleWord, hperm, ← mul_assoc, ← mul_assoc,
        adjSwap_mul_cyclePerm_of_gt hk' (by omega) (by omega)]
    · refine wordMorph_cross_cycleWord_append_sub_mem_of_gt hk' (by omega) (by omega) ?_
      simpa [Nat.add_assoc] using wordMorph_append_sub_mem_lowerSpan
        ((cycleWord j m).map .cross) (crossingsIn_univ _) hsub

/-- **A crossing on top of a normal word, when the two strands have crossed already.** If `w` is
a normal word on the first `m` strands, `k + 1 < m`, and the strands at the positions `k` and
`k + 1` on top of `w` have crossed in `w`, then `ψ_k ψ_w e_X` is a combination of words with at
most as many crossings as `w`. -/
theorem wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent {m : ℕ}
    {w : List (Fin (P.numStrands - 1))} (hw : IsNormalWord m w) (k : Fin (P.numStrands - 1))
    (hk : k.val + 1 < m) (hasc : ¬ IsLeftAscent (wordPerm w) k) :
    wordMorph θ X ((k :: w).map .cross) ∈ lowerSpan θ X .univ (w.length + 1) := by
  induction hw generalizing k with
  | zero => omega
  | @succ m v j hj hm hv ih =>
    rw [wordPerm_append, wordPerm_cycleWord] at hasc
    rcases lt_or_ge (k.val + 1) j with hkj | hkj
    · rw [wordMorph_cross_cycleWord_append_eq hkj]
      simpa [Nat.add_assoc] using wordMorph_append_mem_lowerSpan ((cycleWord j m).map .cross)
        (crossingsIn_univ _)
        (ih k (by omega) (mt (isLeftAscent_cyclePerm_mul_iff_of_lt hkj).mpr hasc))
    rcases hkj.eq_or_lt with hkj | hkj
    · exact absurd (isLeftAscent_cyclePerm_mul_of_succ_eq (fun _ hp => hv.wordPerm_apply_of_le hp)
        hj hm hkj.symm) hasc
    rcases (Nat.lt_succ_iff.mp hkj).eq_or_lt with hkj | hkj
    · subst hkj
      exact wordMorph_cross_cycleWord_mem_lowerSpan (by omega) fun l _ => Set.mem_univ l
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (P.numStrands - 1), k'.val + 1 = k.val :=
      ⟨⟨k.val - 1, by omega⟩, by dsimp only; omega⟩
    rw [← sub_zero (wordMorph θ X _)]
    refine wordMorph_cross_cycleWord_append_sub_mem_of_gt hk' (by omega) (by omega) ?_
    simpa [Nat.add_assoc] using wordMorph_append_mem_lowerSpan ((cycleWord j m).map .cross)
      (crossingsIn_univ _) (ih k' (by omega)
        (mt (isLeftAscent_cyclePerm_mul_iff_of_gt hm hk' (by omega) (by omega)).mpr hasc))

/-! ## Reduced words -/

/-- **A reduced word is its normal word, up to words with fewer crossings.** For a reduced word
`w`, there is a normal word `v` with the same permutation and the same number of crossings such
that `ψ_w e_X - ψ_v e_X` is a combination of words with fewer crossings. -/
theorem exists_isNormalWord_sub_mem_lowerSpan {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) :
    ∃ v, IsNormalWord P.numStrands v ∧ v.length = w.length ∧ wordPerm v = wordPerm w ∧
      wordMorph θ X (w.map .cross) - wordMorph θ X (v.map .cross) ∈
        lowerSpan θ X .univ w.length := by
  induction w with
  | nil => exact ⟨[], .nil le_rfl, rfl, rfl, by simp⟩
  | cons k w ih =>
    obtain ⟨v, hv, hlen, hperm, hsub⟩ := ih hw.1
    obtain ⟨v', hv', hlen', hperm', hsub'⟩ := exists_isNormalWord_cross_sub_mem_lowerSpan
      (θ := θ) (X := X) hv k (by omega) (hperm ▸ hw.2)
    refine ⟨v', hv', by simp [hlen', hlen], by rw [hperm', hperm, wordPerm_cons], ?_⟩
    have h := wordMorph_append_sub_mem_lowerSpan [.cross k] (crossingsIn_univ _) hsub
    rw [hlen] at hsub'
    simp only [crossCount_cons_cross, crossCount_nil, zero_add, Nat.add_comm 1] at h
    simpa using add_mem h hsub'

end KLRW
