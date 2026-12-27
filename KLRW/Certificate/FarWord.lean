/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.FarClass
public import KLRW.Minuscule.FarClassCheck
public import KLRW.Straightening.Interpretation

/-! # Words of far crossings between two states

Two states are in one far class if a word of far crossings joins them. This file searches for such
a word on the lists of strands of the two states, and tests the answer. It also has a quick test
that can only fail for states of different far classes: the blocks between the red strands must have
the same strands.

## Main definitions

* `endFarWord?`: runs a word of crossings and tests that every crossing is far.
* `farWordTo tgt src`: a candidate for a word of far crossings from `src` to `tgt`, and
  `checkFarWord Γ src w tgt`: the test that `w` is a word of far crossings from `src` to `tgt`.
* `tagBlocks`, `checkSameBlocks`: the test that the blocks of two states have the same strands.

## Main statements

* `interp_of_checkFarWord`: the raw word of a word that passes the test is the far morphism.
* `checkSameBlocks_of_isFarReachable`: states of one far class pass `checkSameBlocks`.

## Implementation notes

The algorithm of `farWordTo` is the proof of
`KLRW.KLRWObject.IsBlockMinuscule.exists_isFarReachable_forall_le`. It is not proved that it finds a
word whenever there is one. If it does not, `moveRawTerm` is `none`, and `checkMoveElt` fails
(`KLRW/Certificate/MoveElt.lean`).

All words are run on lists of strands, so that each crossing is applied only once. (The states
`KLRW.KLRWObject.afterCross` are functions on the positions: every evaluation of a strand goes
through all crossings of the word.) The test `checkSameBlocks` compares the same data as
`KLRW.KLRWObject.blockCount` for all blocks and labels, in one pass over each list.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening KLRWObject

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ}

/-! ## Words of far crossings -/

section FarWord

/-- The state that the word of crossings `w` reaches from `st`, or `none` if one of the crossings is
not far. The last crossing of the list is applied first. -/
def endFarWord? (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (st : List (StrandData V numRed)) :
    List ℕ → Option (List (StrandData V numRed))
  | [] => some st
  | k :: w => (endFarWord? Γ st w).bind fun st' =>
      if (atCross st' k).any fun x => RawState.isFar Γ x.1 x.2 then
        some ((RawGen.cross k).apply st')
      else none

/-- The last position up to `p` at which `src` has the strand of `tgt` at `p`. If there is none, the
position is `p`. -/
def lastPosUpTo (tgt src : List (StrandData V numRed)) (p : ℕ) : ℕ :=
  ((List.range (p + 1)).reverse.find? fun q => src[q]? = tgt[p]?).getD p

/-- The word of crossings that moves the strand at `q` to the right, to the position `p`: the
crossings `q, q + 1, …, p - 1`, in this order in time. -/
def moveRightWord (q p : ℕ) : List ℕ :=
  (List.range' q (p - q)).reverse

/-- A word of crossings that changes the strands of `src` at the positions `n - 1, …, 0`, in this
order, to those of `tgt`: for each position `p`, the last strand of `src` up to `p` that is equal to
the one of `tgt` at `p` moves to `p`. -/
def farWordAux (tgt : List (StrandData V numRed)) : ℕ → List (StrandData V numRed) → List ℕ
  | 0, _ => []
  | p + 1, src =>
    let w := moveRightWord (lastPosUpTo tgt src p) p
    farWordAux tgt p (endState src (w.map .cross)) ++ w

/-- A candidate for a word of far crossings from the state `src` to the state `tgt`. That it is one
is tested by `checkFarWord`. -/
def farWordTo (tgt src : List (StrandData V numRed)) : List ℕ :=
  farWordAux tgt tgt.length src

/-- The test that `w` is a word of far crossings from the state `src` to the state `tgt`. -/
def checkFarWord (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (src : List (StrandData V numRed))
    (w : List ℕ) (tgt : List (StrandData V numRed)) : Bool :=
  endFarWord? Γ src w = some tgt

variable [Fintype V] {P : KLRWStructure Γ numRed} {X Y : KLRWObject P} {w : List ℕ}
variable [DecidableRel Γ.Adj]

/-- A crossing that passes the test of `endFarWord?` is a far crossing. -/
lemma exists_isFarCross_of_any_atCross {k : ℕ}
    (h : ((atCross Y.toList k).any fun x => RawState.isFar Γ x.1 x.2) = true) :
    ∃ l : Fin (P.numStrands - 1), l.val = k ∧ Y.IsFarCross l := by
  obtain ⟨⟨s, t⟩, hst, hf⟩ := (Option.any_eq_true _ _).1 h
  have hk : k + 1 < P.numStrands := by
    by_contra hk
    simp [atCross, getElem?_toList_of_le Y (not_lt.1 hk)] at hst
  obtain ⟨i, j, ⟨rfl, rfl⟩, hij⟩ := RawState.isFar_iff.1 hf
  exact ⟨⟨k, by omega⟩, rfl, i, j, (atCross_toList_eq_some_iff Y ⟨k, by omega⟩ _ _).1 hst, hij⟩

/-- A word that `endFarWord?` can run is a word of far crossings. -/
lemma exists_isFarWord_of_endFarWord? {st : List (StrandData V numRed)}
    (h : endFarWord? Γ Y.toList w = some st) :
    ∃ v : List (Fin (P.numStrands - 1)), v.map (·.val) = w ∧ Y.IsFarWord v ∧
      (strandGenSeqEnd Y (v.map .cross)).toList = st := by
  induction w generalizing st with
  | nil => exact ⟨[], rfl, trivial, Option.some.inj h⟩
  | cons k w ih =>
    obtain ⟨st', h', hk⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, rfl, hv, rfl⟩ := ih h'
    obtain ⟨hf, hk⟩ := Option.ite_none_right_eq_some.1 hk
    obtain rfl := Option.some.inj hk
    obtain ⟨l, rfl, hl⟩ := exists_isFarCross_of_any_atCross hf
    exact ⟨l :: v, rfl, ⟨hv, hl⟩, (apply_toList _ (RawGen.toOp?_cross_val l)).symm⟩

/-- **Soundness of `checkFarWord`**: the word is a word of far crossings from `Y` to `X`. -/
theorem exists_isFarWord_of_checkFarWord (h : checkFarWord Γ Y.toList w X.toList = true) :
    ∃ v : List (Fin (P.numStrands - 1)), v.map (·.val) = w ∧ Y.IsFarWord v ∧
      strandGenSeqEnd Y (v.map .cross) = X := by
  obtain ⟨v, hv, hf, he⟩ := exists_isFarWord_of_endFarWord? (of_decide_eq_true h)
  exact ⟨v, hv, hf, toList_injective he⟩

/-- If a word passes the test, the two states are in one far class. -/
lemma isFarReachable_of_checkFarWord (h : checkFarWord Γ Y.toList w X.toList = true) :
    X.IsFarReachable Y := by
  obtain ⟨v, -, hv⟩ := exists_isFarWord_of_checkFarWord h
  exact ⟨v, hv⟩

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-- **The raw word of a far morphism.** If `w` passes the test, the raw word of `w`, from `Y`, is
the far morphism from `Y` to `X`. -/
theorem interp_of_checkFarWord (h : checkFarWord Γ Y.toList w X.toList = true) :
    (⟨Y.toList, w.map .cross⟩ : RawWord V numRed).interp θ P = farMorph θ X Y := by
  obtain ⟨v, rfl, hv, hX⟩ := exists_isFarWord_of_checkFarWord h
  rw [RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ (toOps?_map_cross v),
    farMorph_eq_wordMorph θ hv hX]

/-- A raw word that starts with a word of far crossings from `Y` to `X`. -/
lemma interp_append_of_checkFarWord (h : checkFarWord Γ Y.toList w X.toList = true)
    (gens : List RawGen) : (⟨Y.toList, gens ++ w.map .cross⟩ : RawWord V numRed).interp θ P =
      (⟨X.toList, gens⟩ : RawWord V numRed).interp θ P * farMorph θ X Y := by
  obtain ⟨v, rfl, hv, hX⟩ := exists_isFarWord_of_checkFarWord h
  rw [RawWord.interp_mk_toList, interpGens_append θ (toOps?_map_cross v), hX,
    ← RawWord.interp_mk_toList, ← RawWord.interp_mk_toList, interp_of_checkFarWord θ h]

end FarWord

/-! ## The blocks of a state -/

section Blocks

/-- The strands of a state, each with the number of its block: the number of red strands up to this
strand, plus `b`. -/
def tagBlocks : ℕ → List (StrandData V numRed) → List (ℕ × StrandData V numRed)
  | _, [] => []
  | b, .red m :: st => (b + 1, .red m) :: tagBlocks (b + 1) st
  | b, .black i :: st => (b, .black i) :: tagBlocks b st

/-- The test that each block has the same strands, with multiplicities, in the two states. -/
def checkSameBlocks (st st' : List (StrandData V numRed)) : Bool :=
  (tagBlocks 0 st).isPerm (tagBlocks 0 st')

omit [DecidableEq V] in
/-- An exchange of two neighbours that are far does not change the strands of the blocks. -/
lemma perm_tagBlocks_of_farSwap {st st' : List (StrandData V numRed)}
    (h : RawState.FarSwap Γ st st') (b : ℕ) : (tagBlocks b st).Perm (tagBlocks b st') := by
  induction h generalizing b with
  | swap h =>
    obtain ⟨i, j, ⟨rfl, rfl⟩, -⟩ := h
    exact .swap _ _ _
  | cons c _ ih => cases c <;> exact (ih _).cons _

omit [DecidableEq V] in
/-- Exchanges of neighbours that are far do not change the strands of the blocks. -/
lemma perm_tagBlocks_of_reflTransGen {st st' : List (StrandData V numRed)}
    (h : Relation.ReflTransGen (RawState.FarSwap Γ) st st') (b : ℕ) :
    (tagBlocks b st).Perm (tagBlocks b st') := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (perm_tagBlocks_of_farSwap h b)

/-- **States of one far class pass the test `checkSameBlocks`.** -/
theorem checkSameBlocks_of_isFarReachable [Fintype V] {P : KLRWStructure Γ numRed}
    {X Y : KLRWObject P} (h : X.IsFarReachable Y) :
    checkSameBlocks X.toList Y.toList = true := by
  obtain ⟨w, hw, rfl⟩ := h.symm
  exact List.isPerm_iff.2 (perm_tagBlocks_of_reflTransGen hw.reflTransGen_farSwap 0)

end Blocks

end KLRW.Certificate
