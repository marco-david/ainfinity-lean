/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.NormalWord

/-! # Commuting words

Equalities of words of crossings and dots in the KLRW algebra that hold without correction terms:
crossings that are two or more apart commute, a dot commutes with the crossings of other strands,
and dots commute with each other.

## Main results

* `KLRW.wordMorph_map_cross_append_comm`: two words of crossings that are pairwise two or more
  apart commute.
* `KLRW.wordMorph_dot_map_cross_comm`: a dot commutes with a word of crossings of other strands.
* `KLRW.exists_count_eq`: every function on the positions counts the occurrences in some list.
* `KLRW.wordMorph_map_dot_append_eq_normalMorph`: dots commute, so a word of dots followed by a
  word of crossings is a `normalMorph`.
-/

@[expose] public section

namespace KLRW

/-! ## Lists of positions with given multiplicities -/

/-- The list that repeats each position `p` exactly `a p` times contains `q` exactly `a q`
times. -/
lemma count_flatMap_finRange_replicate {n : ℕ} (a : Fin n → ℕ) (q : Fin n) :
    ((List.finRange n).flatMap fun p => List.replicate (a p) p).count q = a q := by
  rw [List.count_flatMap, ← Fin.sum_univ_def]
  simp [List.count_replicate]

/-- Every function `a` on the positions counts the occurrences in some list. -/
lemma exists_count_eq {n : ℕ} (a : Fin n → ℕ) :
    ∃ ds : List (Fin n), (fun p => ds.count p) = a :=
  ⟨_, funext (count_flatMap_finRange_replicate a)⟩

/-- A list is a permutation of the list that repeats each position as often as it occurs. -/
lemma perm_flatMap_finRange_replicate_count {n : ℕ} (ds : List (Fin n)) :
    ds.Perm ((List.finRange n).flatMap fun p => List.replicate (ds.count p) p) :=
  List.perm_iff_count.mpr fun q => (count_flatMap_finRange_replicate (ds.count ·) q).symm

/-- A weakly decreasing list of positions is recovered from its counts: it is the reverse of the
list that repeats each position as often as it occurs. -/
lemma reverse_flatMap_finRange_replicate_count {n : ℕ} {l : List (Fin n)}
    (hl : l.Pairwise (· ≥ ·)) :
    ((List.finRange n).flatMap fun p => List.replicate (l.count p) p).reverse = l := by
  refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) ?_ hl
    ((List.reverse_perm _).trans (perm_flatMap_finRange_replicate_count l).symm)
  refine List.pairwise_reverse.2 (List.pairwise_flatMap.2 ⟨fun p _ => ?_, ?_⟩)
  · exact List.pairwise_replicate.2 (.inr le_rfl)
  · refine (List.pairwise_lt_finRange n).imp fun hpq x hx y hy => ?_
    rw [(List.eq_of_mem_replicate hx), (List.eq_of_mem_replicate hy)]
    exact hpq.le

/-! ## Crossings that are far apart -/

section FarCrossing

variable {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable [DecidableEq V] {S : Type*} [CommRing S] {θ : KLRWParams S Γ} (X : KLRWObject P)

/-- A crossing commutes with a word of crossings at distant positions. -/
lemma wordMorph_cross_map_cross_comm (pre post : List (StrandGenOp P))
    (k : Fin (P.numStrands - 1)) (u : List (Fin (P.numStrands - 1)))
    (hu : ∀ l ∈ u, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ X (pre ++ .cross k :: (u.map .cross ++ post)) =
      wordMorph θ X (pre ++ (u.map .cross ++ .cross k :: post)) := by
  induction u generalizing pre with
  | nil => simp
  | cons l u ih =>
    have h := (wordRule_cross_cross_comm θ (N := strandGenSeqEnd X (u.map .cross ++ post))
      (hu l List.mem_cons_self).symm).context pre
    have h' := ih (pre ++ [.cross l]) fun l' hl' => hu l' (List.mem_cons_of_mem _ hl')
    simp only [List.map_cons, List.map_nil, wordSum_singleton, one_smul, List.append_assoc,
      List.cons_append, List.nil_append] at h h' ⊢
    rw [h, h']

end FarCrossing

section FarWords

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {u v : List (Fin (P.numStrands - 1))}

/-- **Words of crossings that are pairwise two or more apart commute**, inside a longer word. -/
lemma wordMorph_append_map_cross_append_comm (θ : KLRWParams S Γ) (M : KLRWObject P)
    (pre post : List (StrandGenOp P))
    (h : ∀ k ∈ u, ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ M (pre ++ (u.map .cross ++ (v.map .cross ++ post))) =
      wordMorph θ M (pre ++ (v.map .cross ++ (u.map .cross ++ post))) := by
  induction u generalizing pre with
  | nil => rfl
  | cons k u ih =>
    have h' := ih (pre ++ [.cross k]) fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    rw [List.append_assoc, List.append_assoc] at h'
    exact h'.trans (wordMorph_cross_map_cross_comm M pre _ k v (h k List.mem_cons_self))

/-- **Words of crossings that are pairwise two or more apart commute.** -/
theorem wordMorph_map_cross_append_comm (θ : KLRWParams S Γ) (M : KLRWObject P)
    (h : ∀ k ∈ u, ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ M (u.map .cross ++ v.map .cross) =
      wordMorph θ M (v.map .cross ++ u.map .cross) := by
  simpa using wordMorph_append_map_cross_append_comm θ M [] [] h

/-- A crossing and a word of crossings that are two or more apart from it lead to the same state
in both orders. -/
lemma strandGenSeqEnd_map_cross_afterCross (M : KLRWObject P) {k : Fin (P.numStrands - 1)}
    (h : ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    strandGenSeqEnd (M.afterCross k) (v.map .cross) =
      (strandGenSeqEnd M (v.map .cross)).afterCross k := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    rw [List.map_cons, strandGenSeqEnd_cons, ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]
    exact KLRWObject.afterCross_comm _ (h l List.mem_cons_self)

/-- Two words of crossings that are pairwise two or more apart lead to the same state in both
orders. -/
lemma strandGenSeqEnd_map_cross_append_comm (M : KLRWObject P)
    (h : ∀ k ∈ u, ∀ l ∈ v, k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    strandGenSeqEnd M (u.map .cross ++ v.map .cross) =
      strandGenSeqEnd M (v.map .cross ++ u.map .cross) := by
  induction u with
  | nil => simp
  | cons k u ih =>
    rw [List.map_cons, List.cons_append, strandGenSeqEnd_cons,
      ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk'), strandGenSeqEnd_append,
      strandGenSeqEnd_append, strandGenSeqEnd_cons]
    exact (strandGenSeqEnd_map_cross_afterCross _ (h k List.mem_cons_self)).symm

/-- A dot commutes with a word of crossings of other strands. -/
lemma wordMorph_dot_map_cross_comm (θ : KLRWParams S Γ) (M : KLRWObject P) {p : Fin P.numStrands}
    (h : ∀ l ∈ v, p ≠ adjLeft l ∧ p ≠ adjRight l) :
    wordMorph θ M (.dot p :: v.map .cross) = wordMorph θ M (v.map .cross ++ [.dot p]) := by
  induction v with
  | nil => rfl
  | cons l v ih =>
    have hl := h l List.mem_cons_self
    have hc := (wordRule_cross_dot_far_comm θ (N := strandGenSeqEnd M (v.map .cross))
      hl.1 hl.2).context []
    have h' := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp only [List.map_cons, List.map_nil, wordSum_singleton, one_smul, List.nil_append,
      List.cons_append] at hc ⊢
    rw [hc, wordMorph_cons, h', wordMorph_cons θ M _ (_ ++ _), strandGenSeqEnd_cons,
      strandGenSeqEnd_append_singleton]
    rfl

end FarWords

/-! ## Dots -/

section Dots

variable {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable [DecidableEq V] {S : Type*} [CommRing S] {θ : KLRWParams S Γ} (X : KLRWObject P)

/-- The word with one idempotent generator is the idempotent. -/
lemma wordMorph_idem : wordMorph θ X [.idem] = idemMorph θ X := by
  rw [wordMorph, strandGenSeq, strandGenSeq, map_mul]
  exact (isIdempotentElem_idemMorph X).eq

/-- The idempotent generator in a word can be left out. -/
@[simp] lemma wordMorph_cons_idem (ops : List (StrandGenOp P)) :
    wordMorph θ X (.idem :: ops) = wordMorph θ X ops := by
  rw [wordMorph_cons, wordMorph_idem, idemMorph_mul_wordMorph]

/-- Dots commute: permuting the dots on top of a word does not change it. -/
lemma wordMorph_map_dot_append_of_perm {ds ds' : List (Fin P.numStrands)} (h : ds.Perm ds')
    (w : List (StrandGenOp P)) :
    wordMorph θ X (ds.map .dot ++ w) = wordMorph θ X (ds'.map .dot ++ w) := by
  induction h with
  | nil => rfl
  | cons p _ ih =>
    simp only [List.map_cons, List.cons_append, wordMorph_cons θ X (.dot p), ih,
      strandGenSeqEnd_map_dot_append]
  | swap p q l =>
    simpa using (wordRule_dot_dot_comm θ (strandGenSeqEnd X (l.map .dot ++ w)) p q).context []
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A word of dots on top of a word of crossings is a `normalMorph`: the dots commute, so only
their number on each strand matters. -/
lemma wordMorph_map_dot_append_eq_normalMorph (ds : List (Fin P.numStrands))
    (v : List (Fin (P.numStrands - 1))) :
    wordMorph θ X (ds.map .dot ++ v.map .cross) = normalMorph θ X (fun p => ds.count p) v := by
  rw [normalMorph, dotsWord_eq_map]
  exact wordMorph_map_dot_append_of_perm X (perm_flatMap_finRange_replicate_count ds) _

end Dots

end KLRW
