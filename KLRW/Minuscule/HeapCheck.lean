/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Heap
public import KLRW.Straightening.Interpretation

/-! # Computing the covering pairs of the heap of a state

The covering pairs of the heap of a state (`KLRW/Minuscule/Heap.lean`) are computed from its list
of strands. The computation is small enough for the kernel, so the number of covering pairs of a
concrete state, which is the number of pairs of exits of its far class, is proved by
`decide +kernel`, with no compiled evaluation.

The order of the heap is a transitive closure, but it needs no search. The positions above `p` in
the heap are found in one pass from left to right: a position is above `p` if its strand is not
far from the strand at `p`, or at a position already found. And a pair `p < q` of strands that are
not far is a covering pair if the strand at `q` is far from every strand between them that is
above `p`.

## Main definitions

* `KLRW.Straightening.RawState.isFar Γ s t`: the test that two strands are far.
* `KLRW.Straightening.RawState.isLinked Γ st p q`: the test that the strands of the list `st` at
  the positions `p` and `q` are not far.
* `KLRW.Straightening.RawState.above Γ st p q`: the positions to the left of `q` that are above
  `p` in the heap of the list `st`.
* `KLRW.Straightening.RawState.isCoveringPair Γ st p q`: the test that `(p, q)` is a covering pair.
* `KLRW.Straightening.RawState.coveringPairs Γ st`: the list of the covering pairs.

## Main statements

* `KLRW.KLRWObject.mem_above_toList_iff`: the list `above Γ X.toList p q` consists of the
  positions to the left of `q` that are above `p` in the heap.
* `KLRW.KLRWObject.isCoveringPair_iff_rawState`: a pair of positions of an object is a covering
  pair if and only if it passes the test on the list of strands.
* `KLRW.KLRWObject.Exit.card_range_pair`: the number of pairs of exits of the far class of an
  object is the number of covering pairs of its list of strands.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {numRed : ℕ}

namespace Straightening.RawState

/-- Boolean test that two strands are far: black, with distinct labels that are not adjacent. -/
def isFar (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (s t : StrandData V numRed) : Bool :=
  match s, t with
  | .black i, .black j => decide (i ≠ j ∧ ¬ Γ.Adj i j)
  | _, _ => false

/-- The test `isFar` decides `StrandData.IsFar`. -/
lemma isFar_iff {s t : StrandData V numRed} : isFar Γ s t = true ↔ StrandData.IsFar Γ s t := by
  cases s <;> cases t <;> simp [isFar, StrandData.IsFar]

/-- Boolean test that the list has strands at the positions `p` and `q`, and that these strands
are not far. For `p < q` this is the relation that generates the heap of the list. -/
def isLinked (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (st : List (StrandData V numRed))
    (p q : ℕ) : Bool :=
  match st[p]?, st[q]? with
  | some s, some t => !isFar Γ s t
  | _, _ => false

/-- The positions to the left of `q` that are above `p` in the heap of the list `st`, from right
to left. They are found from left to right: a position is above `p` if its strand is not far from
the strand at `p` or at a position already found. -/
def above (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (st : List (StrandData V numRed)) (p : ℕ) :
    ℕ → List ℕ
  | 0 => []
  | q + 1 =>
    if p < q ∧ (p :: above Γ st p q).any (isLinked Γ st · q) then q :: above Γ st p q
    else above Γ st p q

/-- Boolean test that the strands of the list at the positions `p` and `q` are both red. -/
def isRedPair (st : List (StrandData V numRed)) (p q : ℕ) : Bool :=
  match st[p]?, st[q]? with
  | some (.red _), some (.red _) => true
  | _, _ => false

/-- Boolean test that the positions `p < q` of the list are a covering pair of its heap: their
strands are not far and not both red, and the strand at `q` is far from the strands at the
positions between them that are above `p`. -/
def isCoveringPair (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (st : List (StrandData V numRed))
    (p q : ℕ) : Bool :=
  decide (p < q) && isLinked Γ st p q && !isRedPair st p q &&
    (above Γ st p q).all fun r => !isLinked Γ st r q

/-- The covering pairs of the heap of a list of strands. -/
def coveringPairs (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (st : List (StrandData V numRed)) :
    List (ℕ × ℕ) :=
  (List.range st.length ×ˢ List.range st.length).filter fun x => isCoveringPair Γ st x.1 x.2

/-- The list of the covering pairs has no duplicates. -/
lemma nodup_coveringPairs (st : List (StrandData V numRed)) : (coveringPairs Γ st).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

/-- The positions in `above Γ st p q`: those between `p` and `q` whose strand is not far from the
strand at `p` or at a position in `above` further to the left. -/
lemma mem_above_iff {st : List (StrandData V numRed)} {p q r : ℕ} :
    r ∈ above Γ st p q ↔ r < q ∧ p < r ∧
      ∃ a, (a = p ∨ a ∈ above Γ st p r) ∧ isLinked Γ st a r = true := by
  induction q with
  | zero => simp [above]
  | succ q ih =>
    simp only [above, List.any_eq_true, List.mem_cons]
    rcases eq_or_ne r q with rfl | hr
    · split_ifs with h <;> simp_all
    · have hlt : r < q + 1 ↔ r < q := by omega
      split_ifs <;> simp [ih, hr, hlt]

end Straightening.RawState

open Straightening

namespace KLRWObject

variable [Fintype V] {P : KLRWStructure Γ numRed} (X : KLRWObject P)

omit [DecidableRel Γ.Adj] in
/-- The last step of a chain in the heap. -/
lemma heapLT_iff_exists_heapRel {p q : Fin P.numStrands} :
    X.HeapLT p q ↔ ∃ a, (a = p ∨ X.HeapLT p a) ∧ X.HeapRel a q := by
  rw [HeapLT, Relation.TransGen.tail'_iff]
  simp only [Relation.reflTransGen_iff_eq_or_transGen]

omit [DecidableRel Γ.Adj] in
/-- A position between `p` and `q` in the heap can be chosen such that its strand and the strand
at `q` are not far. -/
lemma exists_heapLT_heapLT_iff {p q : Fin P.numStrands} :
    (∃ r, X.HeapLT p r ∧ X.HeapLT r q) ↔ ∃ r, X.HeapLT p r ∧ X.HeapRel r q := by
  refine ⟨fun ⟨r, hpr, hrq⟩ => ?_, fun ⟨r, hpr, hrq⟩ => ⟨r, hpr, .single hrq⟩⟩
  obtain ⟨a, rfl | hra, haq⟩ := X.heapLT_iff_exists_heapRel.1 hrq
  · exact ⟨a, hpr, haq⟩
  · exact ⟨a, hpr.trans hra, haq⟩

/-- The test `isLinked` on the list of strands of an object. -/
lemma isLinked_toList_iff (p q : Fin P.numStrands) :
    RawState.isLinked Γ X.toList p.val q.val = true ↔
      ¬ StrandData.IsFar Γ (X.strandSeq p) (X.strandSeq q) := by
  simp [RawState.isLinked, ← RawState.isFar_iff]

omit [DecidableRel Γ.Adj] in
/-- The test `isRedPair` on the list of strands of an object. -/
lemma isRedPair_toList_iff (p q : Fin P.numStrands) :
    RawState.isRedPair X.toList p.val q.val = true ↔
      (X.strandSeq p).color = .red ∧ (X.strandSeq q).color = .red := by
  rw [RawState.isRedPair, X.getElem?_toList_fin, X.getElem?_toList_fin]
  cases X.strandSeq p <;> cases X.strandSeq q <;> simp

/-- The list `above Γ X.toList p q` consists of the positions to the left of `q` that are above
`p` in the heap. -/
theorem mem_above_toList_iff {p r : Fin P.numStrands} {q : ℕ} :
    r.val ∈ RawState.above Γ X.toList p.val q ↔ r.val < q ∧ X.HeapLT p r := by
  induction r using WellFoundedLT.induction generalizing q with
  | ind r ih =>
    rw [RawState.mem_above_iff, X.heapLT_iff_exists_heapRel]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨hpr, a, rfl | ha, har⟩
      · exact ⟨p, .inl rfl, hpr, (X.isLinked_toList_iff p r).1 har⟩
      · have hlt := (RawState.mem_above_iff.1 ha).1
        lift a to Fin P.numStrands using hlt.trans r.2
        exact ⟨a, .inr ((ih a hlt).1 ha).2, hlt, (X.isLinked_toList_iff a r).1 har⟩
    · rintro ⟨a, rfl | ha, har⟩
      · exact ⟨har.1, a, .inl rfl, (X.isLinked_toList_iff a r).2 har.2⟩
      · exact ⟨ha.lt.trans har.1, a, .inr ((ih a har.1).2 ⟨har.1, ha⟩),
          (X.isLinked_toList_iff a r).2 har.2⟩

/-- The last condition of `isCoveringPair` on the list of strands of an object: there is no
position between `p` and `q` in the heap. -/
lemma all_above_toList_iff (p q : Fin P.numStrands) :
    ((RawState.above Γ X.toList p q).all fun r => !RawState.isLinked Γ X.toList r q) = true ↔
      ∀ r, X.HeapLT p r → ¬ X.HeapLT r q := by
  have h := not_congr (X.exists_heapLT_heapLT_iff (p := p) (q := q))
  simp only [not_exists, not_and] at h
  simp only [h, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true]
  refine ⟨fun H r hr hrq => H r (X.mem_above_toList_iff.2 ⟨hrq.1, hr⟩)
    ((X.isLinked_toList_iff r q).2 hrq.2), fun H r hr hrq => ?_⟩
  have hlt := (RawState.mem_above_iff.1 hr).1
  lift r to Fin P.numStrands using hlt.trans q.2
  exact H r (X.mem_above_toList_iff.1 hr).2 ⟨hlt, (X.isLinked_toList_iff r q).1 hrq⟩

/-- A pair of positions of an object is a covering pair of its heap if and only if it passes the
test on the list of strands. -/
theorem isCoveringPair_iff_rawState (p q : Fin P.numStrands) :
    X.IsCoveringPair p q ↔ RawState.isCoveringPair Γ X.toList p.val q.val = true := by
  rw [RawState.isCoveringPair, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    X.all_above_toList_iff, X.isLinked_toList_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    X.isRedPair_toList_iff, decide_eq_true_iff, IsCoveringPair, HeapRel, ← and_assoc,
    Fin.lt_def]

/-- The list of the covering pairs of the list of strands of an object consists of the covering
pairs of the object. -/
lemma coe_toFinset_coveringPairs :
    ((RawState.coveringPairs Γ X.toList).toFinset : Set (ℕ × ℕ)) =
      Prod.map Fin.val Fin.val '' {x | X.IsCoveringPair x.1 x.2} := by
  ext ⟨p, q⟩
  simp only [RawState.coveringPairs, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter,
    List.mem_product, List.mem_range, length_toList, Set.mem_image, Prod.exists,
    isCoveringPair_iff_rawState, Prod.map_apply, Prod.mk.injEq]
  exact ⟨fun ⟨⟨hp, hq⟩, h⟩ => ⟨⟨p, hp⟩, ⟨q, hq⟩, h, rfl, rfl⟩,
    fun ⟨p, q, h, hp, hq⟩ => hp ▸ hq ▸ ⟨⟨p.2, q.2⟩, h⟩⟩

/-- The number of pairs of exits of the far class of `X` is the number of covering pairs of its
list of strands. -/
theorem Exit.card_range_pair :
    Nat.card (Set.range (Exit.pair (X := X))) = (RawState.coveringPairs Γ X.toList).length := by
  have h : Set.range (Exit.pair (X := X)) = {x | X.IsCoveringPair x.1 x.2} :=
    Set.ext fun _ => Exit.mem_range_pair_iff
  rw [h, Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _
    (Fin.val_injective.prodMap Fin.val_injective), ← X.coe_toFinset_coveringPairs,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup (RawState.nodup_coveringPairs _)]

end KLRWObject

end KLRW
