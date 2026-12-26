/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.CubeSoundness
public import KLRW.Minuscule.FarClassCheck
public import KLRW.Standard.MoveTerm

/-! # The elements of the differential between standard modules, as raw elements

The component of the differential from the standard module of `Y` to the standard module of `Y₂`
is the right multiplication with the element `KLRW.moveElt θ Y Y₂`, a signed sum over the labels.
This file computes this element as a raw element, and compares an entry of a raw certificate with
it.

## Main definitions

* `endFarWord?`: runs a word of crossings and tests that every crossing is far.
* `farWordTo tgt src`: a candidate for a word of far crossings from `src` to `tgt`, and
  `checkFarWord Γ src w tgt`: the test that `w` is a word of far crossings from `src` to `tgt`.
* `tagBlocks`, `checkSameBlocks`: the test that the blocks of two states have the same strands.
* `moveRawTerm S Y i Y₂`: the raw element of `KLRW.moveTerm θ Y i Y₂`, or `none`.
* `moveRawElt S Y Y₂`: the raw element of `KLRW.moveElt θ Y Y₂`, or `none`.
* `reflectWord`, `reflectElt`: the reflection of raw words and raw elements.
* `checkMoveElt θ P cert i j Y Y₂`: the test for the entry `(i, j)` of a certificate.

## Main statements

* `interp_moveRawTerm`, `interp_moveRawElt`: the raw elements are correct if there is an answer.
* `interp_reflectElt`: the reflection of raw elements is the one of the algebra.
* `leftComponent_eq_moveElt_of_checkMoveElt`: the soundness of `checkMoveElt`.

## Conventions

The words are listed as in `KLRW/Straightening/RawWord.lean`: the head is applied last. The element
`KLRW.moveElt θ Y Y₂` is a morphism from `Y₂` to `Y`. So the raw words of `moveRawElt` start at
`Y₂`: first a word of far crossings from `Y₂` to `Y.pullLeft a q`, then the word `pushRightWord`
from `Y.pullLeft a q` to `Y`.

The entry `(i, j)` of a certificate is a morphism from the state of the summand `i` to the state of
the summand `j`, and the map of left modules is the right multiplication with its reflection. If
this map is `KLRW.moveElt θ Y Y₂`, then `i` has the state `Y` and `j` has the state `Y₂`, and the
entry is the reflection of `KLRW.moveElt θ Y Y₂`. So `checkMoveElt` compares the entry with
`reflectElt (moveRawElt S Y Y₂)`.

## Implementation notes

The algorithm of `farWordTo` is the proof of
`KLRW.KLRWObject.IsBlockMinuscule.exists_isFarReachable_forall_le`. It is not proved that it finds a
word whenever there is one. If it does not, `moveRawTerm` is `none`, and `checkMoveElt` fails.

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

/-! ## The term of a label -/

/-- The search for a position with a property that at most one position has. -/
lemma find?_finRange_eq_some_iff {n : ℕ} {p : Fin n → Prop} [DecidablePred p]
    (hp : ∀ {a b}, p a → p b → a = b) {a : Fin n} :
    ((List.finRange n).find? fun a => p a) = some a ↔ p a := by
  have hs {b : Fin n} (h : ((List.finRange n).find? fun a => p a) = some b) : p b := by
    simpa using List.find?_some h
  refine ⟨hs, fun ha => ?_⟩
  cases h : (List.finRange n).find? fun a => p a with
  | none => simpa [ha] using List.find?_eq_none.1 h a (List.mem_finRange a)
  | some b => rw [hp (hs h) ha]

section Term

variable [Fintype V] {P : KLRWStructure Γ numRed}

/-- It is decidable whether the last red strand is at the position `a`. -/
instance decidableIsLastRed (Y : KLRWObject P) (a : Fin P.numStrands) :
    Decidable (Y.IsLastRed a) :=
  decidable_of_iff ((Y.strandSeq a).color = .red ∧ ∀ p, a < p → (Y.strandSeq p).color = .black)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The position of the last red strand. -/
def lastRedPos? (Y : KLRWObject P) : Option (Fin P.numStrands) :=
  (List.finRange P.numStrands).find? fun a => Y.IsLastRed a

/-- The generators of `pushRightWord Y a q`, which do not depend on `Y`: the strand at the
position `a` moves right to the position `q`. -/
def pushRightGens (P : KLRWStructure Γ numRed) (a q : ℕ) : List RawGen :=
  ((cycleWord a q : List (Fin (P.numStrands - 1))).reverse.map (·.val)).map .cross

/-- The strands of `Y.pullLeft a q`, computed on the list of strands of `Y`. -/
def pullLeftList (Y : KLRWObject P) (a q : ℕ) : List (StrandData V numRed) :=
  endState Y.toList (((cycleWord a q : List (Fin (P.numStrands - 1))).map (·.val)).map .cross)

/-- The list `pullLeftList Y a q` is the list of strands of `Y.pullLeft a q`. -/
lemma pullLeftList_eq_toList (Y : KLRWObject P) (a q : ℕ) :
    pullLeftList Y a q = (Y.pullLeft a q).toList :=
  endState_toList Y (toOps?_map_cross _)

variable {X Y : KLRWObject P} {i : V} {a q : Fin P.numStrands}

/-- The search for the last red strand is correct. -/
lemma lastRedPos?_eq_some_iff : lastRedPos? Y = some a ↔ Y.IsLastRed a :=
  find?_finRange_eq_some_iff IsLastRed.eq

variable [DecidableRel Γ.Adj]

/-- It is decidable whether the label `i` is free to the right at the position `q`. -/
instance decidableIsRightFree (Y : KLRWObject P) (i : V) (q : Fin P.numStrands) :
    Decidable (Y.IsRightFree i q) :=
  decidable_of_iff (Y.strandSeq q = .black i ∧
      ∀ r, q < r → RawState.isFar Γ (.black i) (Y.strandSeq r) = true)
    (by simp only [RawState.isFar_iff, IsRightFree])

/-- The position at which the label `i` is free to the right. -/
def rightFreePos? (Y : KLRWObject P) (i : V) : Option (Fin P.numStrands) :=
  (List.finRange P.numStrands).find? fun q => Y.IsRightFree i q

/-- The search for the free position of a label is correct. -/
lemma rightFreePos?_eq_some_iff : rightFreePos? Y i = some q ↔ Y.IsRightFree i q :=
  find?_finRange_eq_some_iff IsRightFree.eq

variable (S : Type*) [CommRing S]

/-- The raw element of `pushRightMorph θ Y a q * farMorph θ (Y.pullLeft a q) Y₂`. It is `[]` if the
blocks of `Y.pullLeft a q` and `Y₂` have different strands, and `none` if they have the same
strands but `farWordTo` does not find a word of far crossings. -/
def moveRawTermAt (Y : KLRWObject P) (a q : Fin P.numStrands) (Y₂ : KLRWObject P) :
    Option (RawElt S V numRed) :=
  let src := Y₂.toList
  let mid := pullLeftList Y a q
  if checkSameBlocks mid src then
    let w := farWordTo mid src
    if checkFarWord Γ src w mid then some [(1, ⟨src, pushRightGens P a q ++ w.map .cross⟩)]
    else none
  else some []

/-- The raw element of `KLRW.moveTerm θ Y i Y₂`, a morphism from `Y₂` to `Y`, or `none` if no answer
is found. -/
def moveRawTerm (Y : KLRWObject P) (i : V) (Y₂ : KLRWObject P) : Option (RawElt S V numRed) :=
  match lastRedPos? Y, rightFreePos? Y i with
  | some a, some q => if a < q then moveRawTermAt S Y a q Y₂ else some []
  | _, _ => some []

variable {S} (θ : KLRWParams S Γ) {Y₂ : KLRWObject P} {x : RawElt S V numRed}

/-- **Soundness of `moveRawTermAt`.** -/
lemma interp_moveRawTermAt (h : moveRawTermAt S Y a q Y₂ = some x) :
    RawElt.interp θ P x = pushRightMorph θ Y a q * farMorph θ (Y.pullLeft a q) Y₂ := by
  simp only [moveRawTermAt, pullLeftList_eq_toList] at h
  split_ifs at h with hb hw
  · obtain rfl := Option.some.inj h
    rw [RawElt.interp_singleton, one_smul, interp_append_of_checkFarWord θ hw,
      ← interp_pushRightWord]
    rfl
  · obtain rfl := Option.some.inj h
    rw [farMorph_of_not_isFarReachable θ (mt checkSameBlocks_of_isFarReachable hb), mul_zero,
      RawElt.interp_nil]

/-- **Soundness of `moveRawTerm`**: if there is an answer, it is the term of the label. -/
theorem interp_moveRawTerm (h : moveRawTerm S Y i Y₂ = some x) :
    RawElt.interp θ P x = moveTerm θ Y i Y₂ := by
  rw [moveRawTerm] at h
  split at h
  · rename_i a q ha hq
    rw [lastRedPos?_eq_some_iff] at ha
    rw [rightFreePos?_eq_some_iff] at hq
    split_ifs at h with haq
    · rw [moveTerm_eq θ ha haq hq, interp_moveRawTermAt θ h]
    · obtain rfl := Option.some.inj h
      exact (moveTerm_eq_zero θ (fun a' q' ha' h' hq' => haq (ha'.eq ha ▸ hq'.eq hq ▸ h')) Y₂).symm
  · rename_i hno
    obtain rfl := Option.some.inj h
    exact (moveTerm_eq_zero θ (fun a q ha _ hq =>
      hno a q (lastRedPos?_eq_some_iff.2 ha) (rightFreePos?_eq_some_iff.2 hq)) Y₂).symm

end Term

/-! ## The signed sum over the labels -/

section Sum

variable {S : Type*} [CommRing S]

/-- The sum of the raw elements `f i` over a list of labels, or `none` if one of them is `none`. -/
def rawSum? (f : V → Option (RawElt S V numRed)) : List V → Option (RawElt S V numRed)
  | [] => some []
  | i :: l => (f i).bind fun x => (rawSum? f l).map (x ++ ·)

variable [Fintype V] {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ)

/-- The interpretation of `rawSum?` is the sum of the interpretations. -/
lemma interp_rawSum? {f : V → Option (RawElt S V numRed)} {g : V → KLRWAlg θ P}
    (hf : ∀ i x, f i = some x → RawElt.interp θ P x = g i) {l : List V} {x : RawElt S V numRed}
    (h : rawSum? f l = some x) : RawElt.interp θ P x = (l.map g).sum := by
  induction l generalizing x with
  | nil =>
    obtain rfl := Option.some.inj h
    rfl
  | cons i l ih =>
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [RawElt.interp_append, hf i y hy, ih hz, List.map_cons, List.sum_cons]

variable [LinearOrder V]

/-- The multiple of a raw element by the sign of the label `i`. The sign is not computed for the
element `[]`, which is the term of most labels. -/
def signSmul (Y : KLRWObject P) (i : V) : RawElt S V numRed → RawElt S V numRed
  | [] => []
  | t :: x => RawElt.smul (Y.moveSign i : S) (t :: x)

/-- The interpretation of `signSmul`. -/
lemma interp_signSmul (Y : KLRWObject P) (i : V) (x : RawElt S V numRed) :
    RawElt.interp θ P (signSmul Y i x) = Y.moveSign i • RawElt.interp θ P x := by
  refine Eq.trans ?_ (Int.cast_smul_eq_zsmul S _ (RawElt.interp θ P x))
  cases x with
  | nil => rw [signSmul, RawElt.interp_nil, smul_zero]
  | cons t x => rw [signSmul, RawElt.interp_smul]

variable [DecidableRel Γ.Adj]

variable (S) in
/-- The raw element of `KLRW.moveElt θ Y Y₂`, a morphism from `Y₂` to `Y`: the sum over the labels,
in increasing order, of the raw terms with their signs. It is `none` if one of the terms is
`none`. -/
def moveRawElt (Y Y₂ : KLRWObject P) : Option (RawElt S V numRed) :=
  rawSum? (fun i => (moveRawTerm S Y i Y₂).map (signSmul Y i))
    (Finset.univ.sort (· ≤ ·))

/-- **Soundness of `moveRawElt`**: if there is an answer, it is the element of the differential from
the standard module of `Y` to the standard module of `Y₂`. -/
theorem interp_moveRawElt {Y Y₂ : KLRWObject P} {x : RawElt S V numRed}
    (h : moveRawElt S Y Y₂ = some x) : RawElt.interp θ P x = moveElt θ Y Y₂ := by
  rw [interp_rawSum? θ (g := fun i => Y.moveSign i • moveTerm θ Y i Y₂) (fun i y hy => ?_) h]
  · rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, moveElt]
  · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [interp_signSmul, interp_moveRawTerm θ hz]

end Sum

/-! ## The reflection of raw elements -/

section Reflection

omit [DecidableEq V] in
/-- Generators and then the same generators in the reversed order lead back to the first state.
The case of a word of crossings is `KLRW.Straightening.endState_reverse_endState`. -/
lemma endState_endState_reverse (st : List (StrandData V numRed)) (gens : List RawGen) :
    endState (endState st gens) gens.reverse = st := by
  induction gens with
  | nil => rfl
  | cons g gens ih =>
    have hg (s : List (StrandData V numRed)) : g.apply (g.apply s) = s := by
      cases g
      exacts [rfl, RawGen.apply_cross_apply_cross _ s]
    rw [List.reverse_cons, endState_append, endState_cons, endState_cons, endState_nil, hg, ih]

/-- The reflection of a raw word in a horizontal line: it starts at the end of `w`, with the
generators in the reversed order. -/
def reflectWord (w : RawWord V numRed) : RawWord V numRed :=
  ⟨endState w.src w.gens, w.gens.reverse⟩

/-- The reflection of a raw element in a horizontal line, word by word. -/
def reflectElt {S : Type*} (x : RawElt S V numRed) : RawElt S V numRed :=
  x.map fun t => (t.1, reflectWord t.2)

variable [Fintype V] {P : KLRWStructure Γ numRed}

omit [DecidableEq V] in
/-- The moves of the reversed generators are the reversed moves. -/
lemma toOps?_reverse (gens : List RawGen) :
    toOps? P gens.reverse = (toOps? P gens).map List.reverse := by
  induction gens with
  | nil => rfl
  | cons g gens ih =>
    rw [List.reverse_cons, toOps?_append, ih, toOps?_cons, toOps?_cons, toOps?_nil]
    cases g.toOp? P <;> cases toOps? P gens <;> simp

variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-- **The reflection of raw words** is the reflection of the algebra. -/
theorem interp_reflectWord (w : RawWord V numRed) :
    (reflectWord w).interp θ P = (KLRWAlg.flip θ (w.interp θ P)).unop := by
  cases h : toOps? P w.gens with
  | none =>
    rw [RawWord.interp_of_toOps?_eq_none θ h, map_zero, MulOpposite.unop_zero,
      RawWord.interp_of_toOps?_eq_none θ (by rw [reflectWord, toOps?_reverse, h, Option.map_none])]
  | some ops =>
    have hr : toOps? P w.gens.reverse = some ops.reverse := by
      rw [toOps?_reverse, h, Option.map_some]
    by_cases hM : ∃ M : KLRWObject P, M.toList = w.src
    · obtain ⟨M, hM⟩ := hM
      rw [RawWord.interp_of_src_eq θ hM.symm, interpGens_of_toOps?_eq_some θ h,
        KLRWAlg.flip_wordMorph, MulOpposite.unop_op, reflectWord, ← hM, endState_toList M h,
        RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ hr]
    · rw [RawWord.interp_of_forall_ne θ fun M h => hM ⟨M, h⟩, map_zero, MulOpposite.unop_zero]
      refine RawWord.interp_of_forall_ne θ fun N hN => hM ⟨_, (endState_toList N hr).symm.trans ?_⟩
      rw [hN, reflectWord, endState_endState_reverse]

/-- **The reflection of raw elements** is the reflection of the algebra. -/
theorem interp_reflectElt (x : RawElt S V numRed) :
    RawElt.interp θ P (reflectElt x) = (KLRWAlg.flip θ (RawElt.interp θ P x)).unop := by
  induction x with
  | nil => simp [reflectElt]
  | cons t x ih =>
    rw [RawElt.interp_cons, map_add, map_smul, MulOpposite.unop_add, MulOpposite.unop_smul, ← ih,
      ← interp_reflectWord]
    rfl

end Reflection

/-! ## The test for an entry of a certificate -/

section Check

variable [Fintype V] [LinearOrder V] [DecidableRel Γ.Adj] {S : Type*} [CommRing S] [DecidableEq S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (cert : RawCertificate S V numRed)

/-- **The test that an entry of a certificate is an element of the differential between standard
modules**: `moveRawElt S Y Y₂` has an answer, and the entry from the summand `i` (with the state
`Y`) to the summand `j` (with the state `Y₂`) straightens to its reflection. The reflection is
needed because the maps of left modules are the reflections of the entries.

Not specialized, like `RawCertificate.check`. -/
@[nospecialize]
def checkMoveElt (i j : ℕ) (Y Y₂ : KLRWObject P) : Bool :=
  (moveRawElt S Y Y₂).any fun x =>
    (normalize θ P ((cert.dElt i j).sub (reflectElt x))).isZero

variable {θ P cert} {i j : ℕ} {Y Y₂ : KLRWObject P}

/-- An entry that passes the test is the reflection of the element of the differential. -/
lemma interp_dElt_of_checkMoveElt (h : checkMoveElt θ P cert i j Y Y₂ = true) :
    RawElt.interp θ P (cert.dElt i j) = (KLRWAlg.flip θ (moveElt θ Y Y₂)).unop := by
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  have h0 := interp_eq_zero_of_isZero_normalize θ h
  rwa [RawElt.interp_sub, sub_eq_zero, interp_reflectElt, interp_moveRawElt θ hx] at h0

/-- **Soundness of `checkMoveElt`.** The component of the complex of left modules from the summand
`i` to the summand `j` is the right multiplication with `KLRW.moveElt θ Y Y₂`. -/
theorem leftComponent_eq_moveElt_of_checkMoveElt (hcert : cert.check θ P = true)
    (a b : (cert.toIdempotentSumComplexOfCheck θ P hcert).ι)
    (ha : Fin.val (n := cert.summands.length) a = i)
    (hb : Fin.val (n := cert.summands.length) b = j)
    (h : checkMoveElt θ P cert i j Y Y₂ = true) :
    leftComponent (cert.toIdempotentSumComplexOfCheck θ P hcert) a b = moveElt θ Y Y₂ := by
  rw [leftComponent_eq_unop_flip_interp_dElt hcert a b ha hb, interp_dElt_of_checkMoveElt h,
    KLRWAlg.unop_flip_unop_flip]

end Check

end KLRW.Certificate
