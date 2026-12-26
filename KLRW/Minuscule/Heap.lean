/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Exit

/-! # The heap of a state and its covering pairs

Two strands of a state are *far* if they are black with distinct labels that are not adjacent. A
far crossing exchanges two far strands that are neighbours, so the words of far crossings never
change the order of two strands that are not far. The *heap* of a state `X` is the partial order
on its positions that these pairs generate: `p` is below `q` if there is a chain of positions
from `p` to `q`, increasing from left to right, in which consecutive strands are not far. (The
states of the far class of `X` correspond to the linear extensions of the heap; this is not
proved and not used here.)

A *covering pair* is a pair of positions `p < q` whose strands are not far and not both red, with
no position between them in the heap. This file proves that the covering pairs are exactly the
pairs of the exits of the far class (`KLRW/Minuscule/Exit.lean`).

## Main definitions

* `KLRW.StrandData.IsFar Γ s t`: the strands `s` and `t` are black with distinct labels that are
  not adjacent.
* `KLRW.KLRWObject.HeapRel X p q`: `p` is to the left of `q` and the two strands are not far.
* `KLRW.KLRWObject.HeapLT X`: the order of the heap, the transitive closure of `HeapRel`.
* `KLRW.KLRWObject.IsCoveringPair X p q`: `(p, q)` is a covering pair of the heap, not of two
  red strands.

## Main statements

* `KLRW.KLRWObject.Exit.mem_range_pair_iff`: a pair of positions of `X` is the pair of an exit
  if and only if it is a covering pair.
* `KLRW.KLRWObject.IsFarWord.isCoveringPair_iff`: a word of far crossings maps covering pairs to
  covering pairs.
* `KLRW.KLRWObject.IsCoveringPair.exists_isFarWord`: a word of far crossings moves the two
  strands of a covering pair to neighbouring positions.
* `KLRW.KLRWObject.isFarWord_reverse_cycleWord_iff`: the cycle that moves a strand to the right is
  a far word if and only if the strand is far from the strands that it crosses.

## Proof

A word of far crossings only reverses the order of far strands, so its permutation is an
isomorphism of heaps and preserves covering pairs. Two neighbours that are not far and not both
red are a covering pair, because no position is between them. So the pair of an exit is a
covering pair.

Conversely, let `(p, q)` be a covering pair with `p + 1 < q`. If all positions between `p` and
`q` are above `p` in the heap, then the strand at `q - 1` is not below `q`, so it is far from the
strand at `q`, and the two cross. Otherwise let `r` be the first position between `p` and `q`
that is not above `p`. Its strand is far from all strands at `p, …, r - 1`, and it moves to the
left of `p`. In both cases the distance of the pair drops by one, and induction gives a state in
which the two strands are neighbours.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

omit [DecidableEq V] [Fintype V] in
/-- Two strands are *far* if they are black with distinct labels that are not adjacent. Two such
strands that are neighbours cross by a far crossing. -/
def StrandData.IsFar (Γ : SimpleGraph V) (s t : StrandData V numRed) : Prop :=
  ∃ i j, (s = .black i ∧ t = .black j) ∧ i ≠ j ∧ ¬ Γ.Adj i j

omit [DecidableEq V] [Fintype V] in
/-- Being far is a symmetric relation. -/
lemma StrandData.IsFar.symm {s t : StrandData V numRed} (h : StrandData.IsFar Γ s t) :
    StrandData.IsFar Γ t s := by
  obtain ⟨i, j, ⟨hs, ht⟩, hne, hadj⟩ := h
  exact ⟨j, i, ⟨ht, hs⟩, hne.symm, fun h => hadj h.symm⟩

variable [DecidableRel Γ.Adj] in
omit [DecidableEq V] [Fintype V] in
/-- A strand that is far from a black strand with label `i` has pairing `0` with the simple coroot
of `i`. -/
lemma StrandData.IsFar.pairing_eq_zero [DecidableEq V] {i : V}
    {d : StrandData V numRed} (h : StrandData.IsFar Γ (.black i) d) : d.pairing P i = 0 := by
  obtain ⟨i', j, ⟨hi, rfl⟩, hne, hadj⟩ := h
  obtain rfl := StrandData.black.inj hi
  exact StrandData.pairing_black_of_far hne.symm fun h => hadj h.symm

namespace KLRWObject

variable (X : KLRWObject P)

/-- The relation that generates the heap of `X`: the position `p` is to the left of `q`, and the
strands at `p` and `q` are not far. The words of far crossings keep the order of such a pair. -/
def HeapRel (p q : Fin P.numStrands) : Prop :=
  p < q ∧ ¬ StrandData.IsFar Γ (X.strandSeq p) (X.strandSeq q)

/-- The order of the heap of `X`: the transitive closure of `HeapRel`. -/
def HeapLT : Fin P.numStrands → Fin P.numStrands → Prop :=
  Relation.TransGen X.HeapRel

/-- A covering pair of the heap of `X`: positions `p < q` whose strands are not far and not both
red, with no position between them in the order of the heap. -/
def IsCoveringPair (p q : Fin P.numStrands) : Prop :=
  X.HeapRel p q ∧ ¬ ((X.strandSeq p).color = .red ∧ (X.strandSeq q).color = .red) ∧
    ∀ r, X.HeapLT p r → ¬ X.HeapLT r q

variable {X} {p q r : Fin P.numStrands} {k : Fin (P.numStrands - 1)}
  {w : List (Fin (P.numStrands - 1))}

/-- The order of the heap is contained in the order of the positions. -/
lemma HeapLT.lt (h : X.HeapLT p q) : p < q := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact ih.trans h.1

/-! ## Words of far crossings preserve the heap -/

/-- A word of far crossings moves the strand at `p` to the position `wordPerm w p`. -/
lemma IsFarWord.strandSeq_wordPerm (hw : X.IsFarWord w) (p : Fin P.numStrands) :
    (strandGenSeqEnd X (w.map .cross)).strandSeq (wordPerm w p) = X.strandSeq p := by
  simp [strandSeq_strandGenSeqEnd_map_cross hw.isCrossable]

/-- A word of far crossings keeps the order of two strands that are not far. -/
lemma IsFarWord.wordPerm_lt_wordPerm_iff (hw : X.IsFarWord w)
    (h : ¬ StrandData.IsFar Γ (X.strandSeq p) (X.strandSeq q)) :
    wordPerm w p < wordPerm w q ↔ p < q := by
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · refine iff_of_true (lt_of_not_ge fun hle => h ?_) hpq
    exact hw.exists_black_of_wordPerm_lt hpq (hle.lt_of_ne ((wordPerm w).injective.ne hpq.ne'))
  · simp
  · refine iff_of_false (fun hlt => h (StrandData.IsFar.symm ?_)) hpq.asymm
    exact hw.exists_black_of_wordPerm_lt hpq hlt

/-- A word of far crossings preserves the relation that generates the heap. -/
lemma IsFarWord.heapRel_iff (hw : X.IsFarWord w) :
    (strandGenSeqEnd X (w.map .cross)).HeapRel (wordPerm w p) (wordPerm w q) ↔
      X.HeapRel p q := by
  rw [HeapRel, HeapRel, hw.strandSeq_wordPerm, hw.strandSeq_wordPerm]
  exact and_congr_left hw.wordPerm_lt_wordPerm_iff

/-- A word of far crossings preserves the order of the heap. -/
lemma IsFarWord.heapLT_iff (hw : X.IsFarWord w) :
    (strandGenSeqEnd X (w.map .cross)).HeapLT (wordPerm w p) (wordPerm w q) ↔
      X.HeapLT p q := by
  refine ⟨fun h => ?_, Relation.TransGen.lift (wordPerm w) (fun _ _ => hw.heapRel_iff.2) p q⟩
  have := Relation.TransGen.lift (p := X.HeapRel) (wordPerm w).symm
    (fun a b hab => hw.heapRel_iff.1 (by simpa using hab)) _ _ h
  simpa [Function.onFun, HeapLT] using this

/-- A word of far crossings preserves the covering pairs of the heap. -/
theorem IsFarWord.isCoveringPair_iff (hw : X.IsFarWord w) :
    (strandGenSeqEnd X (w.map .cross)).IsCoveringPair (wordPerm w p) (wordPerm w q) ↔
      X.IsCoveringPair p q := by
  rw [IsCoveringPair, IsCoveringPair, (wordPerm w).surjective.forall]
  simp only [hw.heapRel_iff, hw.heapLT_iff, hw.strandSeq_wordPerm]

/-! ## Covering pairs of neighbours -/

/-- The strands at `k` and `k + 1` are a covering pair if and only if the crossing `k` is not far
and does not cross two red strands. -/
lemma isCoveringPair_adjLeft_adjRight_iff :
    X.IsCoveringPair (adjLeft k) (adjRight k) ↔ ¬ X.IsFarCross k ∧ ¬ X.BothRed k := by
  refine ⟨fun h => ⟨h.1.2, h.2.1⟩, fun h => ⟨⟨Fin.lt_def.2 (by simp), h.1⟩, h.2, ?_⟩⟩
  intro r hl hr
  have hl := Fin.lt_def.1 hl.lt
  have hr := Fin.lt_def.1 hr.lt
  simp only [val_adjLeft, val_adjRight] at hl hr
  omega

/-! ## Moving the strands of a covering pair together -/

/-- If the strand at `r` is far from all strands at the positions `p, …, r - 1`, then a word of
far crossings moves it to the left of the strand at `p`. The strand at `p` moves one position to
the right, and the strands to the right of `r` do not move. -/
lemma exists_isFarWord_wordPerm_eq_add_one (hpr : p < r)
    (h : ∀ s, p ≤ s → s < r → StrandData.IsFar Γ (X.strandSeq s) (X.strandSeq r)) :
    ∃ u, X.IsFarWord u ∧ (wordPerm u p).val = p.val + 1 ∧ ∀ t, r < t → wordPerm u t = t := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 hpr)
  induction n generalizing X r with
  | zero =>
    obtain ⟨l, rfl, rfl⟩ : ∃ l, p = adjLeft l ∧ r = adjRight l :=
      ⟨⟨p, by omega⟩, rfl, Fin.ext hn⟩
    refine ⟨[l], ⟨trivial, h _ le_rfl hpr⟩, by simp, fun t ht => ?_⟩
    simpa using adjSwap_apply_of_ne l (hpr.trans ht).ne' ht.ne'
  | succ n ih =>
    obtain ⟨l, hl, rfl⟩ : ∃ l : Fin (P.numStrands - 1), l.val = p.val + n + 1 ∧ r = adjRight l :=
      ⟨⟨p.val + n + 1, by omega⟩, rfl, Fin.ext hn⟩
    have hlt : adjLeft l < adjRight l := Fin.lt_def.2 (by simp)
    have hpl : p < adjLeft l := Fin.lt_def.2 (by rw [val_adjLeft]; omega)
    have hfar : X.IsFarCross l := h _ hpl.le hlt
    obtain ⟨u, hu, hp, ht⟩ := ih (X := X.afterCross l) hpl (fun s hps hs => by
      rw [hfar.strandSeq_afterCross, hfar.strandSeq_afterCross, adjSwap_adjLeft,
        adjSwap_apply_of_ne l hs.ne (hs.trans hlt).ne]
      exact h s hps (hs.trans hlt)) hl
    refine ⟨u ++ [l], (isFarWord_append _ _ _).2 ⟨⟨trivial, hfar⟩, hu⟩, ?_, fun t hrt => ?_⟩
    · simpa [adjSwap_apply_of_ne l hpl.ne hpr.ne] using hp
    · simpa [adjSwap_apply_of_ne l (hlt.trans hrt).ne' hrt.ne'] using ht t (hlt.trans hrt)

/-- If some position between `p` and `q` is not above `p` in the heap, then a word of far
crossings moves the strand at `p` one position to the right and does not move the strand at
`q`. -/
lemma exists_isFarWord_of_not_heapLT (hpr : p < r) (hrq : r < q) (h : ¬ X.HeapLT p r) :
    ∃ u, X.IsFarWord u ∧ (wordPerm u p).val = p.val + 1 ∧ wordPerm u q = q := by
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    by_cases hs : ∃ s, p < s ∧ s < r ∧ ¬ X.HeapLT p s
    · obtain ⟨s, hps, hsr, hs⟩ := hs
      exact ih s hsr hps (hsr.trans hrq) hs
    · push Not at hs
      have hfar (s) (hps : p ≤ s) (hsr : s < r) :
          StrandData.IsFar Γ (X.strandSeq s) (X.strandSeq r) := by
        by_contra hfar
        rcases hps.eq_or_lt with rfl | hps
        · exact h (.single ⟨hsr, hfar⟩)
        · exact h ((hs s hps hsr).tail ⟨hsr, hfar⟩)
      obtain ⟨u, hu, hp, ht⟩ := exists_isFarWord_wordPerm_eq_add_one hpr hfar
      exact ⟨u, hu, hp, ht q hrq⟩

/-- A word of far crossings moves the strands of a covering pair that are not neighbours closer
to each other, by one position. -/
lemma IsCoveringPair.exists_isFarWord_closer (h : X.IsCoveringPair p q)
    (hpq : p.val + 1 < q.val) :
    ∃ u, X.IsFarWord u ∧ (wordPerm u q).val + p.val + 1 = q.val + (wordPerm u p).val := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin (P.numStrands - 1), q = adjRight l :=
    ⟨⟨q.val - 1, by omega⟩, Fin.ext (by simp only [val_adjRight]; omega)⟩
  have hlt : adjLeft l < adjRight l := Fin.lt_def.2 (by simp)
  have hpl : p < adjLeft l := Fin.lt_def.2 (by simpa using hpq)
  by_cases hl : X.HeapLT p (adjLeft l)
  · have hfar : X.IsFarCross l := by
      by_contra hfar
      exact h.2.2 _ hl (.single ⟨hlt, hfar⟩)
    refine ⟨[l], ⟨trivial, hfar⟩, ?_⟩
    simp [adjSwap_apply_of_ne l hpl.ne (hpl.trans hlt).ne, add_right_comm]
  · obtain ⟨u, hu, hp, hq⟩ := exists_isFarWord_of_not_heapLT hpl hlt hl
    exact ⟨u, hu, by rw [hp, hq, add_assoc]⟩

/-- **The strands of a covering pair become neighbours.** For every covering pair `(p, q)` there
is a word of far crossings that moves its two strands to the positions `k` and `k + 1`. -/
theorem IsCoveringPair.exists_isFarWord (h : X.IsCoveringPair p q) :
    ∃ w k, X.IsFarWord w ∧ wordPerm w p = adjLeft k ∧ wordPerm w q = adjRight k := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.1 h.1.1)
  induction n generalizing X p q with
  | zero => exact ⟨[], ⟨p, by omega⟩, trivial, rfl, Fin.ext hn⟩
  | succ n ih =>
    obtain ⟨u, hu, hd⟩ := h.exists_isFarWord_closer (by omega)
    obtain ⟨w, k, hw, hp, hq⟩ := ih (hu.isCoveringPair_iff.2 h) (by omega)
    exact ⟨w ++ u, k, (isFarWord_append _ _ _).2 ⟨hu, hw⟩, by simpa using hp, by simpa using hq⟩

/-! ## The pairs of the exits -/

/-- The pair of an exit is a covering pair. -/
lemma Exit.isCoveringPair_pair (e : X.Exit) : X.IsCoveringPair e.pair.1 e.pair.2 := by
  obtain ⟨Y, k, ⟨w, hw, rfl⟩, hfar, hred⟩ := e
  simp only [pair, farPerm_eq_wordPerm hw rfl]
  exact hw.isCoveringPair_iff.2 (isCoveringPair_adjLeft_adjRight_iff.2 ⟨hfar, hred⟩)

/-- Every covering pair is the pair of an exit. -/
lemma IsCoveringPair.exists_pair_eq (h : X.IsCoveringPair p q) :
    ∃ e : X.Exit, e.pair = (p, q) := by
  obtain ⟨w, k, hw, hp, hq⟩ := h.exists_isFarWord
  have hk := hw.isCoveringPair_iff.2 h
  rw [hp, hq, isCoveringPair_adjLeft_adjRight_iff] at hk
  refine ⟨⟨_, k, ⟨_, hw.reverse, hw.strandGenSeqEnd_reverse⟩, hk.1, hk.2⟩, ?_⟩
  simp [Exit.pair, farPerm_eq_wordPerm hw.reverse hw.strandGenSeqEnd_reverse, ← hp, ← hq]

/-- **The pairs of the exits are the covering pairs.** A pair of positions of `X` is the pair of
an exit of the far class of `X`, that is, its two strands are neighbours at a crossing that is
not far and not of two red strands in some state of the class, if and only if it is a covering
pair of the heap of `X`. -/
theorem Exit.mem_range_pair_iff {x : Fin P.numStrands × Fin P.numStrands} :
    x ∈ Set.range (Exit.pair (X := X)) ↔ X.IsCoveringPair x.1 x.2 := by
  refine ⟨?_, fun h => h.exists_pair_eq⟩
  rintro ⟨e, rfl⟩
  exact e.isCoveringPair_pair

/-! ## The cycle that moves a strand to the right -/

section ReverseCycle

variable {W : KLRWObject P} {s m : Fin P.numStrands}

/-- After the far cycle, the strand from the position `s` is at the position `m`. -/
lemma strandSeq_reverse_cycleWord_right (hsm : s ≤ m)
    (hw : W.IsFarWord (cycleWord s m).reverse) :
    (strandGenSeqEnd W ((cycleWord s m).reverse.map .cross)).strandSeq m = W.strandSeq s := by
  simpa only [wordPerm_reverse_cycleWord_left hsm] using hw.strandSeq_wordPerm s

/-- After the far cycle, a position `p` with `s ≤ p < m` holds the strand from the position
`q = p + 1`. -/
lemma strandSeq_reverse_cycleWord_of_lt (hsp : s ≤ p) (hq : p.val + 1 = q.val) (hqm : q ≤ m)
    (hw : W.IsFarWord (cycleWord s m).reverse) :
    (strandGenSeqEnd W ((cycleWord s m).reverse.map .cross)).strandSeq p = W.strandSeq q := by
  have hsq : s < q := Fin.lt_def.2 (by omega)
  have hp : wordPerm (cycleWord s m).reverse q = p :=
    Fin.ext (by have := val_wordPerm_reverse_cycleWord hsq hqm; omega)
  simpa only [hp] using hw.strandSeq_wordPerm q

/-- The far cycle does not change the strands to the right of the position `m`. -/
lemma strandSeq_reverse_cycleWord_of_gt (hmp : m < p)
    (hw : W.IsFarWord (cycleWord s m).reverse) :
    (strandGenSeqEnd W ((cycleWord s m).reverse.map .cross)).strandSeq p = W.strandSeq p := by
  simpa only [wordPerm_reverse_cycleWord_of_lt hmp] using hw.strandSeq_wordPerm p

/-- The word that moves the strand at `s` one position further, to the right of the crossing `k`,
is far if and only if the word up to the left strand of `k` is far and the strand at `s` is far
from the right strand of `k`. -/
lemma isFarWord_reverse_cycleWord_succ_iff {k : Fin (P.numStrands - 1)} (hsk : s ≤ adjLeft k) :
    W.IsFarWord (cycleWord s (k.val + 1)).reverse ↔ W.IsFarWord (cycleWord s k.val).reverse ∧
      StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq (adjRight k)) := by
  rw [reverse_cycleWord_succ hsk, isFarWord_cons]
  refine and_congr_right fun hw => ?_
  rw [← strandSeq_reverse_cycleWord_right hsk hw,
    ← strandSeq_reverse_cycleWord_of_gt (Fin.lt_def.2 (by simp) : adjLeft k < adjRight k) hw]
  rfl

/-- **When the cycle to the right is a far word.** The word that moves the strand at the position
`s` to the right to the position `m` is a word of far crossings if and only if this strand is far
from the strands at the positions `s + 1, …, m`. -/
theorem isFarWord_reverse_cycleWord_iff (hsm : s ≤ m) :
    W.IsFarWord (cycleWord s m).reverse ↔
      ∀ r, s < r → r ≤ m → StrandData.IsFar Γ (W.strandSeq s) (W.strandSeq r) := by
  obtain ⟨m, hm⟩ := m
  have hsm' : s.val ≤ m := hsm
  induction m, hsm' using Nat.le_induction with
  | base => simpa using fun r hr hr' => absurd hr hr'.not_gt
  | succ m hsm' ih =>
    refine (isFarWord_reverse_cycleWord_succ_iff (k := ⟨m, by omega⟩) hsm').trans
      ((and_congr_left' (ih (Nat.lt_of_succ_lt hm) hsm')).trans ?_)
    refine ⟨fun ⟨h, h'⟩ r hsr hr => ?_, fun h => ⟨fun r hsr hr => h r hsr ?_, h _ ?_ le_rfl⟩⟩
    · rcases (Fin.le_def.1 hr).eq_or_lt with hr | hr
      · exact Fin.ext hr ▸ h'
      · exact h r hsr (Nat.le_of_lt_succ hr)
    · exact hr.trans (Nat.le_succ m)
    · exact Nat.lt_succ_of_le hsm'

end ReverseCycle

end KLRWObject

end KLRW
