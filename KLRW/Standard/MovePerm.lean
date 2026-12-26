/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.Tuple
public import KLRW.Standard.Basic

/-! # Moving black strands to the left end of their blocks

A block of a state `Y` (`KLRW.KLRWObject.redBlock`) is a red strand with the black strands to its
right, up to the next red strand. The black strands before the first red strand form a block without
a red strand. For a set `T` of strands of `Y`, the permutation `KLRW.KLRWObject.movePerm Y T` moves
the strands of `T` to the left end of their blocks, in reversed order. For `p < q`, it exchanges the
order of the strands `p` and `q` if and only if they are in the same block and `q ∈ T`
(`KLRW.KLRWObject.movePerm_lt_movePerm_iff`).

If `b ∉ T`, the strands exchanged when `b` returns from its position for `T ∪ {b}` to its position
for `T` are `b` and the strands of its block to its left in `Y`
(`KLRW.KLRWObject.movePerm_insert_lt_iff`, `KLRW.KLRWObject.inversions_movePerm_mul_inv`).
-/

@[expose] public section

namespace KLRW.KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The key by which `KLRW.KLRWObject.movePerm` sorts the strands of `Y`: first by the block, then
the strands of `T` in reversed order, then the other strands. -/
def moveKey (Y : KLRWObject P) (T : Finset (Fin P.numStrands)) (p : Fin P.numStrands) : ℕ ×ₗ ℤ :=
  toLex (Y.redBlock p, if p ∈ T then -(p.val : ℤ) - 1 else p.val)

variable (Y : KLRWObject P) (T : Finset (Fin P.numStrands)) {p q : Fin P.numStrands}

lemma moveKey_lt_of_redBlock_lt (h : Y.redBlock p < Y.redBlock q) :
    Y.moveKey T p < Y.moveKey T q :=
  Prod.Lex.toLex_lt_toLex.2 (.inl h)

lemma moveKey_injective : Function.Injective (Y.moveKey T) := by
  intro p q h
  obtain ⟨-, h⟩ := Prod.mk.inj (toLex.injective h)
  split_ifs at h <;> omega

/-- The permutation that moves the strands of the set `T` of positions of `Y` to the left of the
other strands of their blocks, in reversed order. -/
def movePerm : Equiv.Perm (Fin P.numStrands) :=
  (Tuple.sort (Y.moveKey T))⁻¹

variable {Y T}

lemma movePerm_lt_iff_moveKey :
    Y.movePerm T p < Y.movePerm T q ↔ Y.moveKey T p < Y.moveKey T q :=
  Tuple.sort_symm_lt_sort_symm_iff (Y.moveKey_injective T)

/-- **The strands exchanged by `movePerm`.** The strands `p < q` of `Y` are exchanged if and only
if they are in the same block and `q` moves. -/
lemma movePerm_lt_movePerm_iff (hpq : p < q) :
    Y.movePerm T q < Y.movePerm T p ↔ Y.redBlock p = Y.redBlock q ∧ q ∈ T := by
  rw [movePerm_lt_iff_moveKey]
  rcases (Y.redBlock_monotone hpq.le).lt_or_eq with hb | hb
  · exact iff_of_false (Y.moveKey_lt_of_redBlock_lt T hb).not_gt fun h => hb.ne h.1
  · rw [moveKey, moveKey, hb, Prod.Lex.toLex_lt_toLex]
    rw [Fin.lt_def] at hpq
    simp only [lt_self_iff_false, false_or, true_and]
    split_ifs with h h' <;> simp only [h, iff_true, iff_false] <;> omega

variable (Y) in
lemma monotone_moveKey_empty : Monotone (Y.moveKey ∅) := fun p q hpq => by
  rcases (Y.redBlock_monotone hpq).lt_or_eq with hb | hb
  · exact (Y.moveKey_lt_of_redBlock_lt ∅ hb).le
  · simpa [moveKey, hb, Prod.Lex.toLex_le_toLex] using hpq

variable (Y) in
@[simp] lemma movePerm_empty : Y.movePerm ∅ = 1 := by
  rw [movePerm, Tuple.sort_eq_refl_iff_monotone.2 Y.monotone_moveKey_empty]
  rfl

/-- A strand to the left of a strand that does not move stays to its left. -/
lemma movePerm_lt_movePerm_of_notMem (hq : q ∉ T) (hpq : p < q) :
    Y.movePerm T p < Y.movePerm T q :=
  lt_of_le_of_ne (not_lt.1 fun h => hq ((movePerm_lt_movePerm_iff hpq).1 h).2)
    ((Y.movePerm T).injective.ne hpq.ne)

/-- The strands exchanged by the return of `b` from its position in `Y_{T ∪ {b}}` to its position
in `Y_T`: the strand `b` and the strands of its block to its left in `Y`. -/
lemma movePerm_insert_lt_iff {b u v : Fin P.numStrands} (hb : b ∉ T) :
    (Y.movePerm (insert b T) u < Y.movePerm (insert b T) v ∧ Y.movePerm T v < Y.movePerm T u) ↔
      u = b ∧ v < b ∧ Y.redBlock v = Y.redBlock b := by
  rcases lt_trichotomy u v with huv | rfl | huv
  · have h' := movePerm_lt_movePerm_iff (Y := Y) (T := insert b T) huv
    refine iff_of_false (fun h => ?_) fun h => (huv.trans h.2.1).ne h.1
    have hv := (movePerm_lt_movePerm_iff huv).1 h.2
    exact (h'.2 ⟨hv.1, Finset.mem_insert_of_mem hv.2⟩).not_gt h.1
  · exact iff_of_false (fun h => lt_irrefl _ h.1) fun h => h.2.1.ne h.1
  · have hT : Y.movePerm T v < Y.movePerm T u ↔ ¬ Y.movePerm T u < Y.movePerm T v :=
      ⟨fun h => h.not_gt, fun h =>
        lt_of_le_of_ne (not_lt.1 h) ((Y.movePerm T).injective.ne huv.ne)⟩
    rw [hT, movePerm_lt_movePerm_iff huv, movePerm_lt_movePerm_iff huv, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hblock, rfl | hu⟩, h⟩
      exacts [⟨rfl, huv, hblock⟩, absurd ⟨hblock, hu⟩ h]
    · rintro ⟨rfl, -, hblock⟩
      exact ⟨⟨hblock, .inl rfl⟩, fun h => hb h.2⟩

/-- The strands that cross when `b` returns to its place. -/
lemma inversions_movePerm_mul_inv {T : Finset (Fin P.numStrands)} {b : Fin P.numStrands}
    (hb : b ∉ T) : inversions (Y.movePerm T * (Y.movePerm (insert b T))⁻¹) =
      ({v | v < b ∧ Y.redBlock v = Y.redBlock b} : Finset _).image fun v =>
        (Y.movePerm (insert b T) b, Y.movePerm (insert b T) v) := by
  ext ⟨p, q⟩
  obtain ⟨u, rfl⟩ := (Y.movePerm (insert b T)).surjective p
  obtain ⟨v, rfl⟩ := (Y.movePerm (insert b T)).surjective q
  have h := movePerm_insert_lt_iff (Y := Y) (u := u) (v := v) hb
  simp only [mem_inversions, Finset.mem_image, Finset.mem_filter_univ, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq]
  refine Iff.trans (by simp) (h.trans ⟨?_, ?_⟩)
  · rintro ⟨rfl, hv⟩
    exact ⟨v, hv, rfl, rfl⟩
  · rintro ⟨_, hv, rfl, rfl⟩
    exact ⟨rfl, hv⟩

end KLRW.KLRWObject
