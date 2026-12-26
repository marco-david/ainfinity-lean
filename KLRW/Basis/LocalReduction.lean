/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.NormalWord

/-! # Local reductions of words modulo words with fewer crossings

The spanning half of the basis theorem is proved by induction on the number of crossings of a
word. This file sets up the bookkeeping and proves the local steps.

## Main definitions

* `KLRW.crossCount ops`: the number of crossings of the word `ops`.
* `KLRW.wordSpan θ X A`: the span of the words of a set `A`, started at the object `X`.
* `KLRW.CrossingsIn K ops`: every crossing of the word `ops` is at a position in the set `K`.
* `KLRW.lowerSpan θ X K c`: the span of the words started at `X` with fewer than `c` crossings,
  all at positions in `K`.

## Main results

* `KLRW.wordMorph_mul_mem_of_forall`: left multiplication by a word maps a word started at `X`
  to `0` or to the concatenation, so it can be checked on the words of a span.
* `KLRW.exists_wordRule_bigon`, `KLRW.exists_wordRule_braid`, `KLRW.exists_wordRule_cross_dot`:
  at every object, a bigon is a combination of words without crossings, the two sides of a braid
  differ by such a combination, and a dot applied before a crossing can be applied after it, up
  to such a combination. These hold uniformly in the object, so they apply inside any word.
  Their correction terms have no crossings, so they keep the crossings inside any set `K`.
* `KLRW.wordMorph_mem_of_wordRule`, `KLRW.wordMorph_mem_lowerSpan_of_wordRule`: applying such a
  rule inside a word, the correction terms have fewer crossings.
* `KLRW.wordMorph_map_cross_dots_mem`: dots applied before a word of crossings can be moved
  after it, up to words with fewer crossings.
* `KLRW.wordMorph_map_cross_append_comm`: two words of crossings that are pairwise two or more
  apart commute.
* `KLRW.wordMorph_map_dot_append_eq_normalMorph`: dots commute, so a word of dots followed by a
  word of crossings is a `normalMorph`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## Counting crossings -/

/-- The number of crossings of a word. -/
def crossCount : List (StrandGenOp P) → ℕ
  | [] => 0
  | .dot _ :: ops => crossCount ops
  | .cross _ :: ops => crossCount ops + 1
  | .idem :: ops => crossCount ops

@[simp] lemma crossCount_nil : crossCount ([] : List (StrandGenOp P)) = 0 := rfl

@[simp] lemma crossCount_cons_dot (p : Fin P.numStrands) (ops : List (StrandGenOp P)) :
    crossCount (.dot p :: ops) = crossCount ops := rfl

@[simp] lemma crossCount_cons_cross (k : Fin (P.numStrands - 1)) (ops : List (StrandGenOp P)) :
    crossCount (.cross k :: ops) = crossCount ops + 1 := rfl

@[simp] lemma crossCount_cons_idem (ops : List (StrandGenOp P)) :
    crossCount (.idem :: ops) = crossCount ops := rfl

@[simp] lemma crossCount_append (ops₁ ops₂ : List (StrandGenOp P)) :
    crossCount (ops₁ ++ ops₂) = crossCount ops₁ + crossCount ops₂ := by
  induction ops₁ with
  | nil => simp
  | cons op ops ih => cases op <;> simp [ih, Nat.add_right_comm]

@[simp] lemma crossCount_map_dot (ds : List (Fin P.numStrands)) :
    crossCount (ds.map .dot : List (StrandGenOp P)) = 0 := by
  induction ds <;> simp_all

@[simp] lemma crossCount_map_cross (v : List (Fin (P.numStrands - 1))) :
    crossCount (v.map .cross : List (StrandGenOp P)) = v.length := by
  induction v <;> simp_all

@[simp] lemma crossCount_replicate_dot (p : Fin P.numStrands) (n : ℕ) :
    crossCount (List.replicate n (.dot p) : List (StrandGenOp P)) = 0 := by
  induction n <;> simp_all [List.replicate_succ]

/-! ## Words with crossings in a set -/

/-- The word `ops` only crosses at positions in `K`: `k ∈ K` for every crossing `ψ_k` of `ops`.
The spanning argument works relative to such a set of allowed crossings; for `K = Set.univ` it
is the spanning half of the basis theorem. -/
def CrossingsIn (K : Set (Fin (P.numStrands - 1))) (ops : List (StrandGenOp P)) : Prop :=
  ∀ k, StrandGenOp.cross k ∈ ops → k ∈ K

section CrossingsIn

variable {K : Set (Fin (P.numStrands - 1))}

@[simp] lemma crossingsIn_nil : CrossingsIn K ([] : List (StrandGenOp P)) := by
  simp [CrossingsIn]

@[simp] lemma crossingsIn_cons_dot (p : Fin P.numStrands) (ops : List (StrandGenOp P)) :
    CrossingsIn K (.dot p :: ops) ↔ CrossingsIn K ops := by
  simp [CrossingsIn]

@[simp] lemma crossingsIn_cons_cross (k : Fin (P.numStrands - 1)) (ops : List (StrandGenOp P)) :
    CrossingsIn K (.cross k :: ops) ↔ k ∈ K ∧ CrossingsIn K ops := by
  simp [CrossingsIn, or_imp, forall_and]

@[simp] lemma crossingsIn_cons_idem (ops : List (StrandGenOp P)) :
    CrossingsIn K (.idem :: ops) ↔ CrossingsIn K ops := by
  simp [CrossingsIn]

@[simp] lemma crossingsIn_append (ops₁ ops₂ : List (StrandGenOp P)) :
    CrossingsIn K (ops₁ ++ ops₂) ↔ CrossingsIn K ops₁ ∧ CrossingsIn K ops₂ := by
  simp [CrossingsIn, or_imp, forall_and]

@[simp] lemma crossingsIn_reverse (ops : List (StrandGenOp P)) :
    CrossingsIn K ops.reverse ↔ CrossingsIn K ops := by
  simp [CrossingsIn]

@[simp] lemma crossingsIn_map_dot (ds : List (Fin P.numStrands)) :
    CrossingsIn K (ds.map .dot : List (StrandGenOp P)) := by
  simp [CrossingsIn]

@[simp] lemma crossingsIn_map_cross (v : List (Fin (P.numStrands - 1))) :
    CrossingsIn K (v.map .cross : List (StrandGenOp P)) ↔ ∀ k ∈ v, k ∈ K := by
  simp [CrossingsIn]

lemma crossingsIn_univ (ops : List (StrandGenOp P)) : CrossingsIn Set.univ ops :=
  fun _ _ => Set.mem_univ _

end CrossingsIn

variable [DecidableEq V] {S : Type*} [CommRing S]

/-! ## Spans of words -/

section Spans

variable (θ : KLRWParams S Γ) (X : KLRWObject P)

/-- The span of the words of the set `A`, started at the object `X`. -/
def wordSpan (A : Set (List (StrandGenOp P))) : Submodule S (KLRWAlg θ P) :=
  Submodule.span S (wordMorph θ X '' A)

/-- The span of the words started at `X` with fewer than `c` crossings, all at positions in
`K`. These are the terms that the induction on the number of crossings treats as known. -/
def lowerSpan (K : Set (Fin (P.numStrands - 1))) (c : ℕ) : Submodule S (KLRWAlg θ P) :=
  wordSpan θ X {ops | crossCount ops < c ∧ CrossingsIn K ops}

variable {θ X} {K : Set (Fin (P.numStrands - 1))}

lemma wordMorph_mem_wordSpan {A : Set (List (StrandGenOp P))} {ops : List (StrandGenOp P)}
    (h : ops ∈ A) : wordMorph θ X ops ∈ wordSpan θ X A :=
  Submodule.subset_span ⟨ops, h, rfl⟩

lemma wordSpan_mono {A B : Set (List (StrandGenOp P))} (h : A ⊆ B) :
    wordSpan θ X A ≤ wordSpan θ X B :=
  Submodule.span_mono (Set.image_mono h)

lemma wordSpan_le_iff {A : Set (List (StrandGenOp P))} {T : Submodule S (KLRWAlg θ P)} :
    wordSpan θ X A ≤ T ↔ ∀ ops ∈ A, wordMorph θ X ops ∈ T := by
  rw [wordSpan, Submodule.span_le, Set.image_subset_iff]
  rfl

lemma wordMorph_mem_lowerSpan {ops : List (StrandGenOp P)} {c : ℕ} (h : crossCount ops < c)
    (hK : CrossingsIn K ops) : wordMorph θ X ops ∈ lowerSpan θ X K c :=
  wordMorph_mem_wordSpan ⟨h, hK⟩

lemma lowerSpan_mono {c d : ℕ} (h : c ≤ d) : lowerSpan θ X K c ≤ lowerSpan θ X K d :=
  wordSpan_mono fun _ hops => ⟨lt_of_lt_of_le hops.1 h, hops.2⟩

/-- **Left multiplication by a word on a span of words.** The product of a word `pre` with a
word started at `X` is `0` or the concatenation; so to bound `pre * x` for `x` in the span of the
words of `A`, it suffices to bound the concatenations. -/
lemma wordMorph_mul_mem_of_forall {N : KLRWObject P} {pre : List (StrandGenOp P)}
    {A : Set (List (StrandGenOp P))} {T : Submodule S (KLRWAlg θ P)}
    (h : ∀ ops ∈ A, wordMorph θ X (pre ++ ops) ∈ T) {x : KLRWAlg θ P}
    (hx : x ∈ wordSpan θ X A) : wordMorph θ N pre * x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ops, hops, rfl⟩ := hy
    by_cases hN : strandGenSeqEnd X ops = N
    · rw [wordMorph_mul_wordMorph θ X N hN]
      exact h ops hops
    · rw [wordMorph_mul_wordMorph_of_ne θ X N hN]
      exact zero_mem T
  | zero => simp
  | add y z _ _ hy hz => simpa [mul_add] using add_mem hy hz
  | smul c y _ hy => simpa [mul_smul_comm] using Submodule.smul_mem T c hy

/-- Putting a word on top of words with fewer than `c` crossings adds its crossings. -/
lemma wordMorph_mul_mem_lowerSpan {N : KLRWObject P} {pre : List (StrandGenOp P)} {c : ℕ}
    (hpre : CrossingsIn K pre) {x : KLRWAlg θ P} (hx : x ∈ lowerSpan θ X K c) :
    wordMorph θ N pre * x ∈ lowerSpan θ X K (crossCount pre + c) :=
  wordMorph_mul_mem_of_forall (fun _ hops => wordMorph_mem_lowerSpan (by simpa using hops.1)
    ((crossingsIn_append _ _).2 ⟨hpre, hops.2⟩)) hx

/-- A word put on top of every object: the sum of the words `pre` started at all objects, times
a word started at `X`, is the concatenation. -/
lemma sum_wordMorph_mul_wordMorph (pre ops : List (StrandGenOp P)) :
    (∑ N, wordMorph θ N pre) * wordMorph θ X ops = wordMorph θ X (pre ++ ops) := by
  rw [Finset.sum_mul, Finset.sum_eq_single (strandGenSeqEnd X ops)
    (fun N _ hN => wordMorph_mul_wordMorph_of_ne θ X N (Ne.symm hN))
    (fun h => absurd (Finset.mem_univ _) h), wordMorph_mul_wordMorph θ X _ rfl]

/-- **Congruences modulo fewer crossings are preserved by a word on top.** If two words started
at `X` differ by words with fewer than `c` crossings, then so do the words with `pre` on top, with
fewer than `crossCount pre + c` crossings. -/
lemma wordMorph_append_sub_mem_lowerSpan (pre : List (StrandGenOp P)) (hpre : CrossingsIn K pre)
    {ops ops' : List (StrandGenOp P)} {c : ℕ}
    (h : wordMorph θ X ops - wordMorph θ X ops' ∈ lowerSpan θ X K c) :
    wordMorph θ X (pre ++ ops) - wordMorph θ X (pre ++ ops') ∈
      lowerSpan θ X K (crossCount pre + c) := by
  rw [← sum_wordMorph_mul_wordMorph, ← sum_wordMorph_mul_wordMorph, ← mul_sub, Finset.sum_mul]
  exact Submodule.sum_mem _ fun N _ => wordMorph_mul_mem_lowerSpan hpre h

/-- A word with `pre` on top of a word with fewer than `c` crossings has fewer than
`crossCount pre + c` crossings, modulo the relations. -/
lemma wordMorph_append_mem_lowerSpan (pre : List (StrandGenOp P)) (hpre : CrossingsIn K pre)
    {ops : List (StrandGenOp P)} {c : ℕ} (h : wordMorph θ X ops ∈ lowerSpan θ X K c) :
    wordMorph θ X (pre ++ ops) ∈ lowerSpan θ X K (crossCount pre + c) := by
  rw [wordMorph_append]
  exact wordMorph_mul_mem_lowerSpan hpre h

end Spans

/-! ## Applying a rule modulo words with fewer crossings -/

section Rules

variable {θ : KLRWParams S Γ} (X : KLRWObject P) {K : Set (Fin (P.numStrands - 1))}

omit [DecidableEq V] in
/-- A word without crossings in a context only crosses where the context does. -/
lemma crossingsIn_append_append {pre post : List (StrandGenOp P)} (hpre : CrossingsIn K pre)
    (hpost : CrossingsIn K post) {ops : List (StrandGenOp P)} (h : crossCount ops = 0) :
    CrossingsIn K (pre ++ ops ++ post) := by
  refine (crossingsIn_append _ _).2 ⟨(crossingsIn_append _ _).2 ⟨hpre, fun k hk => ?_⟩, hpost⟩
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hk
  simp at h

/-- Putting the words of a combination without crossings in a context gives words with at most
as many crossings as the context. -/
lemma wordSum_mem_lowerSpan {pre post : List (StrandGenOp P)} (hpre : CrossingsIn K pre)
    (hpost : CrossingsIn K post)
    {rhs : List (S × List (StrandGenOp P))} (h : ∀ t ∈ rhs, crossCount t.2 = 0) :
    wordSum θ X (rhs.map fun t => (t.1, pre ++ t.2 ++ post)) ∈
      lowerSpan θ X K (crossCount pre + crossCount post + 1) := by
  induction rhs with
  | nil => exact zero_mem _
  | cons t rhs ih =>
    rw [List.map_cons, wordSum_cons]
    refine add_mem (Submodule.smul_mem _ _ (wordMorph_mem_lowerSpan ?_
      (crossingsIn_append_append hpre hpost (h t List.mem_cons_self))))
      (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp [h t List.mem_cons_self]

/-- A rule all of whose terms have no crossings, applied inside a word, gives words with at most
as many crossings as the context. -/
lemma wordMorph_mem_lowerSpan_of_wordRule {pre lhs post : List (StrandGenOp P)}
    (hpre : CrossingsIn K pre) (hpost : CrossingsIn K post)
    {rhs : List (S × List (StrandGenOp P))} (h : WordRule θ (strandGenSeqEnd X post) lhs rhs)
    (hrhs : ∀ t ∈ rhs, crossCount t.2 = 0) :
    wordMorph θ X (pre ++ lhs ++ post) ∈
      lowerSpan θ X K (crossCount pre + crossCount post + 1) := by
  rw [h.context pre]
  exact wordSum_mem_lowerSpan X hpre hpost hrhs

/-- **A rule modulo lower terms.** A rule `lhs = lhs' + (terms without crossings)`, applied
inside a word, changes it by words with at most as many crossings as the context. -/
lemma wordMorph_sub_mem_lowerSpan_of_wordRule {pre lhs lhs' post : List (StrandGenOp P)}
    (hpre : CrossingsIn K pre) (hpost : CrossingsIn K post)
    {rest : List (S × List (StrandGenOp P))}
    (h : WordRule θ (strandGenSeqEnd X post) lhs ((1, lhs') :: rest))
    (hrest : ∀ t ∈ rest, crossCount t.2 = 0) :
    wordMorph θ X (pre ++ lhs ++ post) - wordMorph θ X (pre ++ lhs' ++ post) ∈
      lowerSpan θ X K (crossCount pre + crossCount post + 1) := by
  rw [h.context pre, List.map_cons, wordSum_cons, one_smul, add_sub_cancel_left]
  exact wordSum_mem_lowerSpan X hpre hpost hrest

/-- **Rewriting modulo lower terms.** Let `lhs = lhs' + (terms without crossings)` be a rule,
applied inside a word. If `T` contains the rewritten word and all words with at most as many
crossings as the context, at positions in `K`, then `T` contains the original word. -/
lemma wordMorph_mem_of_wordRule {pre lhs lhs' post : List (StrandGenOp P)}
    (hpre : CrossingsIn K pre) (hpost : CrossingsIn K post)
    {rest : List (S × List (StrandGenOp P))} {T : Submodule S (KLRWAlg θ P)}
    (h : WordRule θ (strandGenSeqEnd X post) lhs ((1, lhs') :: rest))
    (hrest : ∀ t ∈ rest, crossCount t.2 = 0)
    (hlow : lowerSpan θ X K (crossCount pre + crossCount post + 1) ≤ T)
    (hmain : wordMorph θ X (pre ++ lhs' ++ post) ∈ T) :
    wordMorph θ X (pre ++ lhs ++ post) ∈ T :=
  (Submodule.sub_mem_iff_left T hmain).mp
    (hlow (wordMorph_sub_mem_lowerSpan_of_wordRule X hpre hpost h hrest))

end Rules

/-! ## Local rules, uniformly in the object -/

section LocalRules

variable (θ : KLRWParams S Γ) (N : KLRWObject P)

/-- **Bigon.** At every object, two crossings at the same position are a combination of words
without crossings. -/
lemma exists_wordRule_bigon (k : Fin (P.numStrands - 1)) :
    ∃ rhs : List (S × List (StrandGenOp P)), WordRule θ N [.cross k, .cross k] rhs ∧
      ∀ t ∈ rhs, crossCount t.2 = 0 := by
  rcases hl : N.strandSeq (adjLeft k) with i | m <;>
    rcases hr : N.strandSeq (adjRight k) with j | m'
  · by_cases hij : i = j
    · subst hij
      exact ⟨[], wordRule_bigon_same θ (i := i) ⟨hl, hr⟩, by simp⟩
    by_cases hadj : Γ.Adj i j
    · exact ⟨_, wordRule_bigon_adjacent θ hadj ⟨hl, hr⟩, by simp⟩
    · exact ⟨_, wordRule_bigon_far θ ⟨hl, hr⟩ hij hadj, by simp⟩
  · exact ⟨_, wordRule_bigon_red_right θ ⟨hl, hr⟩, by simp⟩
  · exact ⟨_, wordRule_bigon_red_left θ ⟨hl, hr⟩, by simp⟩
  · have h : N.BothRed k := ⟨by simp [hl], by simp [hr]⟩
    refine ⟨[], .of_eq_zero ?_, by simp⟩
    rw [wordMorph_cons, wordMorph_cross_two_red θ h, mul_zero]

/-- **Braid.** At every object, the two sides of a braid differ by a combination of words
without crossings. -/
lemma exists_wordRule_braid (b : Fin (P.numStrands - 2)) :
    ∃ rest : List (S × List (StrandGenOp P)),
      WordRule θ N [.cross (braidCrossRight b), .cross (braidCrossLeft b),
          .cross (braidCrossRight b)]
        ((1, [.cross (braidCrossLeft b), .cross (braidCrossRight b), .cross (braidCrossLeft b)]) ::
          rest) ∧
      ∀ t ∈ rest, crossCount t.2 = 0 := by
  by_cases h : N.BraidHasCorrection b
  · rcases h with ⟨i, j, h⟩ | ⟨m, i, h⟩
    · exact ⟨_, wordRule_braid_adjacent θ h, by simp⟩
    · exact ⟨_, wordRule_braid_red θ h, by simp⟩
  · exact ⟨[], wordRule_braid θ h, by simp⟩

/-- **Braid**, for the crossings at two adjacent positions `k'` and `k = k' + 1`. -/
lemma exists_wordRule_braid_of_succ_eq {k' k : Fin (P.numStrands - 1)}
    (hk : k'.val + 1 = k.val) :
    ∃ rest : List (S × List (StrandGenOp P)),
      WordRule θ N [.cross k, .cross k', .cross k] ((1, [.cross k', .cross k, .cross k']) :: rest) ∧
      ∀ t ∈ rest, crossCount t.2 = 0 := by
  have := k.isLt
  have hL : braidCrossLeft (⟨k'.val, by omega⟩ : Fin (P.numStrands - 2)) = k' := Fin.ext rfl
  have hR : braidCrossRight (⟨k'.val, by omega⟩ : Fin (P.numStrands - 2)) = k :=
    Fin.ext (by simp [hk])
  simpa only [hL, hR] using exists_wordRule_braid θ N ⟨k'.val, by omega⟩

/-- A dot on the left strand of a crossing, applied before it, is applied on the right strand
after it, up to a multiple of the idempotent. -/
lemma exists_wordRule_cross_dot_left (k : Fin (P.numStrands - 1)) :
    ∃ rest : List (S × List (StrandGenOp P)),
      WordRule θ N [.cross k, .dot (adjLeft k)] ((1, [.dot (adjRight k), .cross k]) :: rest) ∧
      ∀ t ∈ rest, crossCount t.2 = 0 := by
  by_cases h : ∃ i, N.SameBlack k i
  · obtain ⟨i, h⟩ := h
    refine ⟨[(θ.r i, [])], ⟨?_, ?_⟩, by simp⟩
    · simp [wordMorph_dot_cross_right θ h]
    · simp [N.afterCross_of_sameBlack h]
  · exact ⟨[], .single (wordMorph_dot_slide_right θ (not_exists.mp h)).symm rfl, by simp⟩

/-- A dot on the right strand of a crossing, applied before it, is applied on the left strand
after it, up to a multiple of the idempotent. -/
lemma exists_wordRule_cross_dot_right (k : Fin (P.numStrands - 1)) :
    ∃ rest : List (S × List (StrandGenOp P)),
      WordRule θ N [.cross k, .dot (adjRight k)] ((1, [.dot (adjLeft k), .cross k]) :: rest) ∧
      ∀ t ∈ rest, crossCount t.2 = 0 := by
  by_cases h : ∃ i, N.SameBlack k i
  · obtain ⟨i, h⟩ := h
    refine ⟨[(-θ.r i, [])], ⟨?_, ?_⟩, by simp⟩
    · simp [wordMorph_dot_cross_left θ h]
    · simp [N.afterCross_of_sameBlack h]
  · exact ⟨[], .single (wordMorph_dot_slide_left θ (not_exists.mp h)).symm rfl, by simp⟩

/-- **A dot through a crossing.** At every object, a dot applied before a crossing is applied
after it, on the same strand (now at the position `adjSwap k p`), up to a multiple of the
idempotent. -/
lemma exists_wordRule_cross_dot (k : Fin (P.numStrands - 1)) (p : Fin P.numStrands) :
    ∃ rest : List (S × List (StrandGenOp P)),
      WordRule θ N [.cross k, .dot p] ((1, [.dot (adjSwap k p), .cross k]) :: rest) ∧
      ∀ t ∈ rest, crossCount t.2 = 0 := by
  by_cases hl : p = adjLeft k
  · subst hl
    simpa using exists_wordRule_cross_dot_left θ N k
  by_cases hr : p = adjRight k
  · subst hr
    simpa using exists_wordRule_cross_dot_right θ N k
  rw [adjSwap_apply_of_ne k hl hr]
  exact ⟨[], .single (wordMorph_cross_dot_far_comm θ hl hr).symm rfl, by simp⟩

end LocalRules

/-! ## Moving crossings and dots -/

section Moves

variable {θ : KLRWParams S Γ} (X : KLRWObject P) {K : Set (Fin (P.numStrands - 1))}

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

/-- **Dots below a crossing move above it**, up to words with fewer crossings. -/
lemma wordMorph_cross_dots_mem {T : Submodule S (KLRWAlg θ P)} (k : Fin (P.numStrands - 1))
    (w : List (StrandGenOp P)) (ds : List (Fin P.numStrands)) (pre : List (StrandGenOp P))
    (hpre : CrossingsIn K pre) (hw : CrossingsIn K w)
    (hT : ∀ ds' : List (Fin P.numStrands),
      wordMorph θ X (pre ++ (ds'.map .dot ++ .cross k :: w)) ∈ T)
    (hlow : lowerSpan θ X K (crossCount pre + crossCount w + 1) ≤ T) :
    wordMorph θ X (pre ++ .cross k :: (ds.map .dot ++ w)) ∈ T := by
  induction ds generalizing pre with
  | nil => simpa using hT []
  | cons d ds ih =>
    obtain ⟨rest, hrule, hrest⟩ :=
      exists_wordRule_cross_dot θ (strandGenSeqEnd X (ds.map .dot ++ w)) k d
    have hmain := ih (pre ++ [.dot (adjSwap k d)]) (by simpa using hpre)
      (fun ds' => by simpa using hT (_ :: ds')) (by simpa using hlow)
    have := wordMorph_mem_of_wordRule X (pre := pre) hpre (by simpa using hw) hrule hrest
      (by simpa using hlow) (by simpa using hmain)
    simpa using this

/-- **Dots below a word of crossings move above it**, up to words with fewer crossings. -/
lemma wordMorph_map_cross_dots_mem {T : Submodule S (KLRWAlg θ P)}
    (v : List (Fin (P.numStrands - 1))) (ds : List (Fin P.numStrands))
    (w pre : List (StrandGenOp P)) (hv : ∀ k ∈ v, k ∈ K) (hpre : CrossingsIn K pre)
    (hw : CrossingsIn K w)
    (hT : ∀ ds' : List (Fin P.numStrands),
      wordMorph θ X (pre ++ (ds'.map .dot ++ (v.map .cross ++ w))) ∈ T)
    (hlow : lowerSpan θ X K (crossCount pre + v.length + crossCount w) ≤ T) :
    wordMorph θ X (pre ++ (v.map .cross ++ (ds.map .dot ++ w))) ∈ T := by
  induction v generalizing pre with
  | nil => simpa using hT ds
  | cons k v ih =>
    have hkv := List.forall_mem_cons.mp hv
    have h := ih (pre ++ [.cross k]) hkv.2 (by simpa using ⟨hpre, hkv.1⟩) (fun ds' => ?_)
      ((lowerSpan_mono (by
        simp only [crossCount_append, crossCount_cons_cross, crossCount_nil, List.length_cons]
        omega)).trans hlow)
    · simpa using h
    have := wordMorph_cross_dots_mem X k (v.map .cross ++ w) ds' pre hpre
      (by simpa using ⟨hkv.2, hw⟩) (fun ds'' => by simpa using hT ds'') ((lowerSpan_mono (by
        simp only [crossCount_append, crossCount_map_cross, List.length_cons]
        omega)).trans hlow)
    simpa using this

end Moves

/-! ## Words of crossings that are far apart -/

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

variable {θ : KLRWParams S Γ} (X : KLRWObject P)

/-- The idempotent generator in a word can be left out. -/
@[simp] lemma wordMorph_cons_idem (ops : List (StrandGenOp P)) :
    wordMorph θ X (.idem :: ops) = wordMorph θ X ops := by
  rw [wordMorph_cons]
  have h : wordMorph θ (strandGenSeqEnd X ops) [.idem] = idemMorph θ (strandGenSeqEnd X ops) := by
    rw [wordMorph, strandGenSeq, strandGenSeq, map_mul]
    exact (isIdempotentElem_idemMorph _).eq
  rw [h, idemMorph_mul_wordMorph]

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
