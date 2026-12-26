/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.CrossNormalWord
public import KLRW.Basis.ReducedWord
public import KLRW.Basis.Spanning

/-! # Changing reduced words modulo fewer crossings

The basis theorem uses one reduced word for each permutation, the normal word. This file shows
that every reduced word `w` is congruent to the normal word with the same permutation, modulo
words with fewer crossings: the change from normal words to other reduced words is unitriangular
for the filtration by the number of crossings.

## Main results

* `KLRW.exists_isNormalWord_sub_mem_lowerSpan`: a reduced word `w` is, up to words with fewer
  crossings, the normal word with the same permutation.
* `KLRW.exists_isNormalWord_sub_mem_lowerSpan_of_mem`: the same statement relative to a set `K` of
  crossings that contains the letters of the word; then all the words that occur only cross at
  positions in `K`.

## Proof

By induction on the word: a crossing on top of a normal word that crosses two strands that have not
crossed yet is again a normal word, modulo words with fewer crossings
(`KLRW.exists_isNormalWord_cross_sub_mem_lowerSpan_of_mem`, in `CrossNormalWord.lean`).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X : KLRWObject P}

/-- **A reduced word is its normal word, up to words with fewer crossings, relative to a set of
crossings.** For a reduced word `w` with letters in `K`, there is a normal word `v` with letters
in `K`, with the same permutation and the same number of crossings, such that `ψ_w e_X - ψ_v e_X`
is a combination of words with fewer crossings that only cross at positions in `K`. -/
theorem exists_isNormalWord_sub_mem_lowerSpan_of_mem {K : Set (Fin (P.numStrands - 1))}
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w) (hwK : ∀ l ∈ w, l ∈ K) :
    ∃ v, IsNormalWord P.numStrands v ∧ v.length = w.length ∧ wordPerm v = wordPerm w ∧
      (∀ l ∈ v, l ∈ K) ∧ wordMorph θ X (w.map .cross) - wordMorph θ X (v.map .cross) ∈
        lowerSpan θ X K w.length := by
  induction w with
  | nil => exact ⟨[], .nil le_rfl, rfl, rfl, hwK, by simp⟩
  | cons k w ih =>
    obtain ⟨hkK, hwK⟩ := List.forall_mem_cons.mp hwK
    obtain ⟨v, hv, hlen, hperm, hvK, hsub⟩ := ih hw.1 hwK
    obtain ⟨v', hv', hlen', hperm', hvK', hsub'⟩ :=
      exists_isNormalWord_cross_sub_mem_lowerSpan_of_mem (θ := θ) (X := X) hv hvK k hkK
        (by omega) (hperm ▸ hw.2)
    refine ⟨v', hv', by simp [hlen', hlen], by rw [hperm', hperm, wordPerm_cons], hvK', ?_⟩
    have h := wordMorph_append_sub_mem_lowerSpan [.cross k] (by simpa using hkK) hsub
    rw [hlen] at hsub'
    simp only [crossCount_cons_cross, crossCount_nil, zero_add, Nat.add_comm 1] at h
    simpa using add_mem h hsub'

/-- **A reduced word is its normal word, up to words with fewer crossings.** For a reduced word
`w`, there is a normal word `v` with the same permutation and the same number of crossings such
that `ψ_w e_X - ψ_v e_X` is a combination of words with fewer crossings. -/
theorem exists_isNormalWord_sub_mem_lowerSpan {w : List (Fin (P.numStrands - 1))}
    (hw : IsReducedWord w) :
    ∃ v, IsNormalWord P.numStrands v ∧ v.length = w.length ∧ wordPerm v = wordPerm w ∧
      wordMorph θ X (w.map .cross) - wordMorph θ X (v.map .cross) ∈
        lowerSpan θ X .univ w.length := by
  obtain ⟨v, hv, hlen, hperm, -, hsub⟩ := exists_isNormalWord_sub_mem_lowerSpan_of_mem
    (θ := θ) (X := X) hw fun l _ => Set.mem_univ l
  exact ⟨v, hv, hlen, hperm, hsub⟩

end KLRW
