/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.LocalReduction
public import KLRW.Basis.NormalWordCross

/-! # A crossing on top of a normal word, modulo fewer crossings

A normal word on the first `m + 1` strands is `cycleWord j m ++ w` with `w` normal on the first
`m` strands. A crossing `ψ_k` on top of it commutes with the cycle word (`k + 1 < j`), extends it
(`k + 1 = j`), forms a bigon with its first crossing (`k = j`), or passes it with one braid
relation and becomes `ψ_{k-1}` (`j < k`). By induction, `ψ_k` on top of a normal word is a normal
word with coefficient `1` if the two strands have not crossed yet, and zero otherwise, modulo words
with fewer crossings.

## Main results

* `KLRW.wordMorph_cross_cycleWord_comm`, `KLRW.wordMorph_cross_cycleWord_mem_lowerSpan`,
  `KLRW.wordMorph_cross_cycleWord_sub_mem_lowerSpan`: a crossing on top of a cycle word.
* `KLRW.exists_isNormalWord_cross_sub_mem_lowerSpan`: a crossing `ψ_k` on top of a normal word
  `v` with `c` crossings that crosses two strands that have not crossed yet is, up to words with at
  most `c` crossings, the normal word of the permutation `s_k ∘ wordPerm v`, with coefficient `1`.
* `KLRW.wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent`: if the two strands have already
  crossed, then `ψ_k ψ_v e_X` is a combination of words with at most `c` crossings.
* `KLRW.exists_isNormalWord_cross_sub_mem_lowerSpan_of_mem`,
  `KLRW.wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent_of_mem`: the same statements relative to
  a set `K` of crossings that contains `k` and the letters of `v`; then all the words that occur
  only cross at positions in `K`.

## Proof

The commutations are exact, and the braid relation and the bigon only add words with fewer
crossings. If the two strands have not crossed yet, the induction over the normal word is
`IsNormalWord.exists_rel_cross` (`NormalWordCross.lean`), applied to the congruence `CrossCongr` of
words modulo fewer crossings. If they have crossed already, the induction is done directly in
`wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent_of_mem` and ends in the bigon case
(`not_isLeftAscent_cyclePerm_mul_self`).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-! ## A crossing on top of a cycle word -/

section CycleWord

variable {θ : KLRWParams S Γ} {X : KLRWObject P} {K : Set (Fin (P.numStrands - 1))}

variable (X) in
/-- A crossing `ψ_k` far from the crossings of a cycle word `cycleWord a b` commutes with it. -/
lemma wordMorph_cross_cycleWord_comm (pre post : List (StrandGenOp P))
    (k : Fin (P.numStrands - 1)) (a b : ℕ) (hk : k.val + 1 < a ∨ b < k.val) :
    wordMorph θ X (pre ++ .cross k :: ((cycleWord a b).map .cross ++ post)) =
      wordMorph θ X (pre ++ ((cycleWord a b).map .cross ++ .cross k :: post)) :=
  wordMorph_cross_map_cross_comm X pre post k _ fun l hl => by
    have := mem_cycleWord.mp hl
    omega

/-- A crossing at the first position of a cycle word forms a bigon with it, which has fewer
crossings. -/
lemma wordMorph_cross_cycleWord_mem_lowerSpan {m : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k : Fin (P.numStrands - 1)} (hkm : k.val < m) (hK : ∀ l ∈ cycleWord k.val m ++ w, l ∈ K) :
    wordMorph θ X ((k :: (cycleWord k.val m ++ w)).map .cross) ∈
      lowerSpan θ X K ((cycleWord k.val m ++ w).length + 1) := by
  rw [cycleWord_eq_cons hkm]
  obtain ⟨rhs, hrule, hrhs⟩ :=
    exists_wordRule_bigon θ (strandGenSeqEnd X ((cycleWord (k.val + 1) m ++ w).map .cross)) k
  have h := wordMorph_mem_lowerSpan_of_wordRule X (pre := []) crossingsIn_nil
    ((crossingsIn_map_cross _).2 (forall_mem_cycleWord_append_of_le hK (Nat.le_succ _) le_rfl))
    hrule hrhs
  simp only [List.map_cons, List.map_append, List.nil_append, List.cons_append,
    crossCount_append, crossCount_map_cross, crossCount_nil] at h ⊢
  exact lowerSpan_mono (by simp) h

/-- **A crossing inside a cycle word** passes it with one braid relation, becoming the crossing
one position to the left, up to words with fewer crossings. -/
lemma wordMorph_cross_cycleWord_sub_mem_lowerSpan {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k' k : Fin (P.numStrands - 1)} (hk : k'.val + 1 = k.val) (hjk : j ≤ k'.val)
    (hkm : k.val < m) (hK : ∀ l ∈ cycleWord j m ++ w, l ∈ K) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) -
        wordMorph θ X ((cycleWord j m ++ k' :: w).map .cross) ∈
      lowerSpan θ X K ((cycleWord j m ++ w).length + 1) := by
  obtain ⟨rest, hrule, hrest⟩ := exists_wordRule_braid_of_succ_eq θ
    (strandGenSeqEnd X ((cycleWord (k.val + 1) m ++ w).map .cross)) hk
  have h1 := wordMorph_cross_cycleWord_comm (θ := θ) X []
    ((k' :: k :: (cycleWord (k.val + 1) m ++ w)).map .cross) k j k'.val (.inr (by omega))
  have h3 := wordMorph_cross_cycleWord_comm (θ := θ) X
    ((cycleWord j k'.val).map .cross ++ [.cross k', .cross k]) (w.map .cross) k' (k.val + 1) m
    (.inl (by omega))
  have hpre : ∀ l ∈ (cycleWord j k'.val : List (Fin (P.numStrands - 1))), l ∈ K := fun l hl =>
    hK l (List.mem_append_left _ (mem_cycleWord_of_le hl le_rfl (by omega)))
  have hpost := forall_mem_cycleWord_append_of_le (a := k.val + 1) hK (by omega) le_rfl
  have h2 := wordMorph_sub_mem_lowerSpan_of_wordRule X (pre := (cycleWord j k'.val).map .cross)
    ((crossingsIn_map_cross _).2 hpre) ((crossingsIn_map_cross _).2 hpost) hrule hrest
  rw [cycleWord_eq_append_cons_cons hk hjk hkm]
  simp only [List.map_cons, List.map_append, List.nil_append, List.cons_append,
    List.append_assoc, List.length_append, List.length_cons, crossCount_append,
    crossCount_map_cross] at h1 h2 h3 ⊢
  rw [h1, ← h3]
  exact lowerSpan_mono (by omega) h2

end CycleWord

/-! ## A crossing on top of a normal word -/

variable {θ : KLRWParams S Γ} {X : KLRWObject P}

/-- A crossing to the left of a cycle word commutes with it. -/
lemma wordMorph_cross_cycleWord_append_eq {m j : ℕ} {w : List (Fin (P.numStrands - 1))}
    {k : Fin (P.numStrands - 1)} (hkj : k.val + 1 < j) :
    wordMorph θ X ((k :: (cycleWord j m ++ w)).map .cross) =
      wordMorph θ X ((cycleWord j m).map .cross ++ (k :: w).map .cross) := by
  simpa using wordMorph_cross_cycleWord_comm (θ := θ) X [] (w.map .cross) k j m (.inl hkj)

/-- A crossing inside a cycle word passes it with one braid relation, becoming the crossing one
position to the left. If the word after the passage is congruent to `y` modulo words with fewer
crossings, then so is the word before it. -/
lemma wordMorph_cross_cycleWord_append_sub_mem_of_gt {m j : ℕ}
    {v : List (Fin (P.numStrands - 1))} {k' k : Fin (P.numStrands - 1)} (hk : k'.val + 1 = k.val)
    (hjk : j ≤ k'.val) (hkm : k.val < m) {y : KLRWAlg θ P}
    (h : wordMorph θ X ((cycleWord j m ++ k' :: v).map .cross) - y ∈
      lowerSpan θ X .univ ((cycleWord j m ++ v).length + 1)) :
    wordMorph θ X ((k :: (cycleWord j m ++ v)).map .cross) - y ∈
      lowerSpan θ X .univ ((cycleWord j m ++ v).length + 1) := by
  simpa using add_mem (wordMorph_cross_cycleWord_sub_mem_lowerSpan (θ := θ) (X := X) hk hjk hkm
    fun l _ => Set.mem_univ l) h

/-- **A cycle word on top of a congruence.** Let `ψ_k` pass the cycle word `cycleWord j m`,
becoming `ψ_l`, both for permutations and, up to words with fewer crossings, for diagrams. If
`ψ_l` on top of the normal word `v` on the first `m` strands is congruent to a normal word, then
so is `ψ_k` on top of the normal word `cycleWord j m ++ v` on the first `m + 1` strands. -/
lemma exists_isNormalWord_cross_cycleWord_append_sub_mem {K : Set (Fin (P.numStrands - 1))}
    {m j : ℕ} (hj : j ≤ m) (hm : m < P.numStrands) {v : List (Fin (P.numStrands - 1))}
    (hK : ∀ i ∈ (cycleWord j m : List (Fin (P.numStrands - 1))), i ∈ K)
    {k l : Fin (P.numStrands - 1)}
    (hkl : adjSwap k * wordPerm (cycleWord j m) = wordPerm (cycleWord j m) * adjSwap l)
    (hpass : wordMorph θ X ((k :: (cycleWord j m ++ v)).map .cross) -
      wordMorph θ X ((cycleWord j m ++ l :: v).map .cross) ∈
        lowerSpan θ X K ((cycleWord j m ++ v).length + 1))
    (h : ∃ w, IsNormalWord m w ∧ w.length = v.length + 1 ∧ wordPerm w = adjSwap l * wordPerm v ∧
      (∀ i ∈ w, i ∈ K) ∧ wordMorph θ X ((l :: v).map .cross) - wordMorph θ X (w.map .cross) ∈
        lowerSpan θ X K (v.length + 1)) :
    ∃ w, IsNormalWord (m + 1) w ∧ w.length = (cycleWord j m ++ v).length + 1 ∧
      wordPerm w = adjSwap k * wordPerm (cycleWord j m ++ v) ∧ (∀ i ∈ w, i ∈ K) ∧
      wordMorph θ X ((k :: (cycleWord j m ++ v)).map .cross) - wordMorph θ X (w.map .cross) ∈
        lowerSpan θ X K ((cycleWord j m ++ v).length + 1) := by
  obtain ⟨w, hw, hlen, hperm, hwK, hsub⟩ := h
  refine ⟨_, .succ j hj hm hw, by simp [hlen, Nat.add_assoc], ?_, fun i hi =>
    (List.mem_append.mp hi).elim (hK i) (hwK i), ?_⟩
  · rw [wordPerm_append, wordPerm_append, hperm, ← mul_assoc, ← mul_assoc, hkl]
  · have h := wordMorph_append_sub_mem_lowerSpan ((cycleWord j m).map .cross)
      ((crossingsIn_map_cross _).2 hK) hsub
    rw [← List.map_append, ← List.map_append, crossCount_map_cross, ← Nat.add_assoc,
      ← List.length_append] at h
    simpa using add_mem hpass h

variable (θ X) in
/-- Two words of crossings are congruent relative to a set `K` of crossings: if the letters of `u`
are in `K`, then so are those of `v`, the words have the same length, and their diagrams differ by
words in `K` with fewer crossings. -/
def CrossCongr (K : Set (Fin (P.numStrands - 1))) (u v : List (Fin (P.numStrands - 1))) : Prop :=
  (∀ l ∈ u, l ∈ K) → (∀ l ∈ v, l ∈ K) ∧ v.length = u.length ∧
    wordMorph θ X (u.map .cross) - wordMorph θ X (v.map .cross) ∈ lowerSpan θ X K u.length

namespace CrossCongr

variable {K : Set (Fin (P.numStrands - 1))} {u v w : List (Fin (P.numStrands - 1))}

lemma refl (u : List (Fin (P.numStrands - 1))) : CrossCongr θ X K u u :=
  fun h => ⟨h, rfl, by rw [sub_self]; exact zero_mem _⟩

lemma trans (huv : CrossCongr θ X K u v) (hvw : CrossCongr θ X K v w) :
    CrossCongr θ X K u w := by
  intro hu
  obtain ⟨hv, hlen, h⟩ := huv hu
  obtain ⟨hw, hlen', h'⟩ := hvw hv
  rw [hlen] at h'
  exact ⟨hw, hlen'.trans hlen, by simpa using add_mem h h'⟩

/-- A cycle word on top keeps a congruence. -/
lemma cycleWord_append (j m : ℕ) (h : CrossCongr θ X K u v) :
    CrossCongr θ X K (cycleWord j m ++ u) (cycleWord j m ++ v) := by
  intro hK
  obtain ⟨hcK, huK⟩ := List.forall_mem_append.mp hK
  obtain ⟨hv, hlen, hsub⟩ := h huK
  refine ⟨List.forall_mem_append.mpr ⟨hcK, hv⟩, by simp [hlen], ?_⟩
  have h := wordMorph_append_sub_mem_lowerSpan ((cycleWord j m).map .cross)
    ((crossingsIn_map_cross _).2 hcK) hsub
  rwa [← List.map_append, ← List.map_append, crossCount_map_cross, ← List.length_append] at h

/-- A crossing to the left of a cycle word passes it unchanged. -/
lemma cross_cycleWord_of_lt {j m : ℕ} {k : Fin (P.numStrands - 1)}
    (v : List (Fin (P.numStrands - 1))) (hkj : k.val + 1 < j) :
    CrossCongr θ X K (k :: (cycleWord j m ++ v)) (cycleWord j m ++ k :: v) := by
  intro hK
  obtain ⟨hkK, hcK, hvK⟩ := List.forall_mem_cons.mp hK |>.imp_right List.forall_mem_append.mp
  refine ⟨List.forall_mem_append.mpr ⟨hcK, List.forall_mem_cons.mpr ⟨hkK, hvK⟩⟩,
    by simp +arith, ?_⟩
  rw [wordMorph_cross_cycleWord_append_eq hkj, List.map_append, sub_self]
  exact zero_mem _

/-- A crossing inside a cycle word passes it and becomes the crossing one position to the left. -/
lemma cross_cycleWord_of_gt {j m : ℕ} {k' k : Fin (P.numStrands - 1)}
    (v : List (Fin (P.numStrands - 1))) (hk : k'.val + 1 = k.val) (hjk : j ≤ k'.val)
    (hkm : k.val < m) :
    CrossCongr θ X K (k :: (cycleWord j m ++ v)) (cycleWord j m ++ k' :: v) := by
  intro hK
  obtain ⟨hcK, hvK⟩ := List.forall_mem_append.mp (List.forall_mem_cons.mp hK).2
  exact ⟨List.forall_mem_append.mpr ⟨hcK, List.forall_mem_cons.mpr
    ⟨hcK k' (mem_cycleWord.mpr (by omega)), hvK⟩⟩, by simp +arith,
    wordMorph_cross_cycleWord_sub_mem_lowerSpan hk hjk hkm (List.forall_mem_cons.mp hK).2⟩

end CrossCongr

/-- **A crossing on top of a normal word, when the two strands have not crossed yet, relative to
a set of crossings.** If `w` is a normal word on the first `m` strands, `k + 1 < m`, and the
strands at the positions `k` and `k + 1` on top of `w` have not crossed in `w`, then
`ψ_k ψ_w e_X` is the normal word `w'` of the permutation `s_k ∘ wordPerm w`, with coefficient `1`,
up to words with at most as many crossings as `w`. If `k` and the letters of `w` are in `K`, then
so are the letters of `w'` and of the words with fewer crossings. -/
theorem exists_isNormalWord_cross_sub_mem_lowerSpan_of_mem {K : Set (Fin (P.numStrands - 1))}
    {m : ℕ} {w : List (Fin (P.numStrands - 1))} (hw : IsNormalWord m w) (hwK : ∀ l ∈ w, l ∈ K)
    (k : Fin (P.numStrands - 1)) (hkK : k ∈ K) (hk : k.val + 1 < m)
    (hasc : IsLeftAscent (wordPerm w) k) :
    ∃ w', IsNormalWord m w' ∧ w'.length = w.length + 1 ∧ wordPerm w' = adjSwap k * wordPerm w ∧
      (∀ l ∈ w', l ∈ K) ∧ wordMorph θ X ((k :: w).map .cross) - wordMorph θ X (w'.map .cross) ∈
        lowerSpan θ X K (w.length + 1) := by
  obtain ⟨w', hw', hperm, hR⟩ := hw.exists_rel_cross (R := CrossCongr θ X K) CrossCongr.refl
    CrossCongr.trans (fun j m {_ _} h => h.cycleWord_append j m) CrossCongr.cross_cycleWord_of_lt
    CrossCongr.cross_cycleWord_of_gt k hk hasc
  obtain ⟨hK', hlen, h⟩ := hR (List.forall_mem_cons.mpr ⟨hkK, hwK⟩)
  exact ⟨w', hw', hlen, hperm, hK', h⟩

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
  obtain ⟨w', hw', hlen, hperm, -, hsub⟩ := exists_isNormalWord_cross_sub_mem_lowerSpan_of_mem
    (θ := θ) (X := X) hw (fun l _ => Set.mem_univ l) k (Set.mem_univ k) hk hasc
  exact ⟨w', hw', hlen, hperm, hsub⟩

/-- **A crossing on top of a normal word, when the two strands have crossed already, relative to a
set of crossings.** If `w` is a normal word on the first `m` strands, `k + 1 < m`, and the strands
at the positions `k` and `k + 1` on top of `w` have crossed in `w`, then `ψ_k ψ_w e_X` is a
combination of words with at most as many crossings as `w`. If `k` and the letters of `w` are in
`K`, then these words only cross at positions in `K`. -/
theorem wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent_of_mem {K : Set (Fin (P.numStrands - 1))}
    {m : ℕ} {w : List (Fin (P.numStrands - 1))} (hw : IsNormalWord m w) (hwK : ∀ l ∈ w, l ∈ K)
    (k : Fin (P.numStrands - 1)) (hkK : k ∈ K) (hk : k.val + 1 < m)
    (hasc : ¬ IsLeftAscent (wordPerm w) k) :
    wordMorph θ X ((k :: w).map .cross) ∈ lowerSpan θ X K (w.length + 1) := by
  induction hw generalizing k with
  | zero => omega
  | @succ m v j hj hm hv ih =>
    obtain ⟨hcK, hvK⟩ := List.forall_mem_append.mp hwK
    rw [wordPerm_append, wordPerm_cycleWord] at hasc
    rcases lt_or_ge (k.val + 1) j with hkj | hkj
    · rw [wordMorph_cross_cycleWord_append_eq hkj]
      simpa [Nat.add_assoc] using wordMorph_append_mem_lowerSpan ((cycleWord j m).map .cross)
        ((crossingsIn_map_cross _).2 hcK)
        (ih hvK k hkK (by omega) (mt (isLeftAscent_cyclePerm_mul_iff_of_lt hkj).mpr hasc))
    rcases hkj.eq_or_lt with hkj | hkj
    · exact absurd (isLeftAscent_cyclePerm_mul_of_succ_eq (fun _ hp => hv.wordPerm_apply_of_le hp)
        hj hm hkj.symm) hasc
    rcases (Nat.lt_succ_iff.mp hkj).eq_or_lt with hkj | hkj
    · subst hkj
      exact wordMorph_cross_cycleWord_mem_lowerSpan (by omega) hwK
    obtain ⟨k', hk'⟩ : ∃ k' : Fin (P.numStrands - 1), k'.val + 1 = k.val :=
      ⟨⟨k.val - 1, by omega⟩, by dsimp only; omega⟩
    refine (Submodule.sub_mem_iff_left _ ?_).mp
      (wordMorph_cross_cycleWord_sub_mem_lowerSpan hk' (by omega) (by omega) hwK)
    simpa [Nat.add_assoc] using wordMorph_append_mem_lowerSpan ((cycleWord j m).map .cross)
      ((crossingsIn_map_cross _).2 hcK)
      (ih hvK k' (hcK k' (mem_cycleWord.mpr (by omega))) (by omega)
        (mt (isLeftAscent_cyclePerm_mul_iff_of_gt hm hk' (by omega) (by omega)).mpr hasc))

/-- **A crossing on top of a normal word, when the two strands have crossed already.** If `w` is
a normal word on the first `m` strands, `k + 1 < m`, and the strands at the positions `k` and
`k + 1` on top of `w` have crossed in `w`, then `ψ_k ψ_w e_X` is a combination of words with at
most as many crossings as `w`. -/
theorem wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent {m : ℕ}
    {w : List (Fin (P.numStrands - 1))} (hw : IsNormalWord m w) (k : Fin (P.numStrands - 1))
    (hk : k.val + 1 < m) (hasc : ¬ IsLeftAscent (wordPerm w) k) :
    wordMorph θ X ((k :: w).map .cross) ∈ lowerSpan θ X .univ (w.length + 1) :=
  wordMorph_cross_mem_lowerSpan_of_not_isLeftAscent_of_mem hw (fun l _ => Set.mem_univ l) k
    (Set.mem_univ k) hk hasc

end KLRW
