/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.LastBlockLength
public import KLRW.Standard.NamedStates
public import KLRW.Straightening.RawObject

/-! # A fast test for a list of named states, given by the words of their blocks

The test `KLRW.checkNamedStates` shows that a list of states with two red strands contains one state
of every far class of states whose blocks are minuscule words. It evaluates sums over all positions
of the strands. This file gives a test for the same statement that works with lists of labels: a
state is given by the words `w`, `u` of its two blocks, and stands for the strands `R w R u`. The
kernel evaluates it in a short time for `E₆` with `ω₁` and `E₇` with `ω₇`
(`KLRW/FreeStrand/ExtCases.lean`).

## Main definitions

* `KLRW.isMinusculeWord P m w`: the test that `w` is a minuscule word for the red strand `m`.
* `KLRW.twoBlockState w u`: the strands `R w R u`.
* `KLRW.checkBlockWords P Ws`: the test for a list of pairs of words.
* `KLRW.blockWordStates h`: the states of a list of pairs of words that passes the test.

## Main statements

* `KLRW.checkNamedStates_blockWordStates`: these states pass `KLRW.checkNamedStates`.
* `KLRW.map_lastBlockLength_blockWordStates`: the number of black strands of the last block is the
  length of the second word.
-/

@[expose] public section

namespace KLRW

open Straightening

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}

/-! ## The positions of a block -/

namespace KLRWObject

variable {P : KLRWStructure Γ numRed} {Y : KLRWObject P} {m : Fin numRed} {w : List V}
variable {l l' : List (StrandData V numRed)} {p : Fin P.numStrands}
variable (h : Y.toList = l ++ .red m :: (w.map .black ++ l'))

omit [DecidableEq V] [Fintype V] in
/-- The strand after the first part `l` of a list of strands is the red strand. -/
lemma getElem?_append_red_cons :
    (l ++ .red m :: (w.map .black ++ l'))[l.length]? = some (.red m) := by
  simp

omit [DecidableEq V] [Fintype V] in
/-- The strands after the red strand have the labels in the word `w`. -/
lemma getElem?_append_red_cons_map {k : ℕ} (hk : k < w.length) :
    (l ++ .red m :: (w.map .black ++ l'))[l.length + (k + 1)]? = some (.black w[k]) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_cons_succ,
    List.getElem?_append_left (by simpa using hk), List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some]

include h

/-- The red strand is at the position after `l`. -/
lemma strandSeq_eq_red_of_toList (hp : p.val = l.length) : Y.strandSeq p = .red m := by
  have := Y.getElem?_toList_fin p
  rw [h, hp, getElem?_append_red_cons] at this
  exact (Option.some_inj.1 this).symm

/-- The strands after the red strand have the labels in the word `w`. -/
lemma strandSeq_eq_black_of_toList {k : ℕ} (hk : k < w.length) (hp : p.val = l.length + (k + 1)) :
    Y.strandSeq p = .black w[k] := by
  have := Y.getElem?_toList_fin p
  rw [h, hp, getElem?_append_red_cons_map hk] at this
  exact (Option.some_inj.1 this).symm

/-- The red strand and the strands of the word `w` are in one block. -/
lemma redBlock_eq_of_toList (hp : l.length ≤ p.val) (hp' : p.val ≤ l.length + w.length) :
    Y.redBlock p = m + 1 := by
  have ha := strandSeq_eq_red_of_toList h (p := ⟨l.length, by omega⟩) rfl
  refine (redBlock_eq_of_forall_black (Fin.le_def.2 hp) fun r hr hrp => ?_).symm.trans
    (redBlock_of_strandSeq_eq_red ha)
  have hr' : l.length < r.val := Fin.lt_def.1 hr
  have hrp' : r.val ≤ p.val := Fin.le_def.1 hrp
  rw [strandSeq_eq_black_of_toList h (k := r.val - l.length - 1) (by omega) (by omega)]
  rfl

/-- The content of the first `k` strands of the word `w`. -/
lemma blockCountBefore_eq_count_take {k : ℕ} (hk : k ≤ w.length) :
    Y.blockCountBefore (m + 1) (l.length + (k + 1)) = fun i => (w.take k).count i := by
  have hlen : l.length + (w.length + 1) ≤ P.numStrands := by
    have := congrArg List.length h
    simp only [length_toList, List.length_append, List.length_cons, List.length_map] at this
    omega
  induction k with
  | zero =>
    let p : Fin P.numStrands := ⟨l.length, by omega⟩
    have hp := strandSeq_eq_red_of_toList h (p := p) rfl
    have := blockCountBefore_redBlock_of_color_eq_red (Y := Y) (p := p) (by rw [hp]; rfl)
    rw [redBlock_of_strandSeq_eq_red hp] at this
    simpa using! this
  | succ k ih =>
    let p : Fin P.numStrands := ⟨l.length + (k + 1), by omega⟩
    have hp := strandSeq_eq_black_of_toList h (p := p) (k := k) (by omega) rfl
    have := blockCountBefore_redBlock_add_one hp
    rw [redBlock_eq_of_toList h (Nat.le_add_right _ _) (by dsimp only [p]; omega)] at this
    refine (this.trans (congrArg (· + _) (ih (by omega)))).trans (funext fun i => ?_)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.count_append, Pi.add_apply]
    obtain rfl | hne := eq_or_ne i w[k]
    · simp
    · simp [hne, hne.symm]

end KLRWObject

/-! ## The test -/

variable [DecidableRel Γ.Adj]

/-- The test that `w` is a minuscule word for the red strand `m`: every letter has pairing `1` with
the weight of the red strand and the letters before it. -/
def isMinusculeWord (P : KLRWStructure Γ numRed) (m : Fin numRed) (w : List V) : Bool :=
  decide (∀ k : Fin w.length, P.contentPairing m (fun i => (w.take k).count i) w[k] = 1)

omit [DecidableEq V] [Fintype V] in
/-- The strands `R w R u`. -/
def twoBlockState (w u : List V) : List (StrandData V 2) :=
  .red 0 :: (w.map .black ++ .red 1 :: u.map .black)

variable {P : KLRWStructure Γ 2}

variable (P) in
/-- **The test for a list of named states, given by the words of their blocks.** The pair `(w, u)`
stands for the state `R w R u`. The test checks that
1. every entry is a state of `P`, and its words are minuscule words;
2. the contents of the second words are pairwise different;
3. the second word of an entry is empty;
4. if `c` is the content of the second word of an entry, `P` has more than `c i` strands with label
   `i`, and the pairing of the coroot of `i` with the weight `λ - ∑ⱼ cⱼ αⱼ` is `1`, where `λ` is the
   second red label, then `c` with one more `i` is the content of the second word of an entry. -/
def checkBlockWords (Ws : List (List V × List V)) : Bool :=
  (Ws.all fun x => RawState.isValid P (twoBlockState x.1 x.2) &&
    isMinusculeWord P 0 x.1 && isMinusculeWord P 1 x.2) &&
  decide (Ws.map fun x => fun i => x.2.count i).Nodup &&
  (Ws.any fun x => x.2.isEmpty) &&
  Ws.all fun x => decide (∀ i, x.2.count i < P.blackStrands i →
    P.contentPairing 1 (fun j => x.2.count j) i = 1 →
      ∃ y ∈ Ws, (fun j => y.2.count j) = (fun j => x.2.count j) + Pi.single i 1)

variable {Ws : List (List V × List V)}

/-- The conditions of the test, as propositions. -/
lemma checkBlockWords_iff : checkBlockWords P Ws = true ↔
    (∀ x ∈ Ws, (RawState.isValid P (twoBlockState x.1 x.2) = true ∧
      isMinusculeWord P 0 x.1 = true) ∧ isMinusculeWord P 1 x.2 = true) ∧
    (Ws.map fun x => fun i => x.2.count i).Nodup ∧ (∃ x ∈ Ws, x.2 = []) ∧
    ∀ x ∈ Ws, ∀ i, x.2.count i < P.blackStrands i →
      P.contentPairing 1 (fun j => x.2.count j) i = 1 →
        ∃ y ∈ Ws, (fun j => y.2.count j) = (fun j => x.2.count j) + Pi.single i 1 := by
  simp only [checkBlockWords, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.isEmpty_iff, and_assoc]

/-- The states `R w R u` of a list of pairs `(w, u)` that passes the test. -/
def blockWordStates (h : checkBlockWords P Ws = true) : List (KLRWObject P) :=
  Ws.attach.map fun x => .ofList _ ((checkBlockWords_iff.1 h).1 x.1 x.2).1.1

/-- A list of pairs of words has as many states as entries. -/
@[simp] lemma length_blockWordStates (h : checkBlockWords P Ws = true) :
    (blockWordStates h).length = Ws.length := by
  rw [blockWordStates, List.length_map, List.length_attach]

/-- The states `R w R u` are the states with these lists of strands. -/
lemma mem_blockWordStates {h : checkBlockWords P Ws = true} {Y : KLRWObject P} :
    Y ∈ blockWordStates h ↔ ∃ x ∈ Ws, Y.toList = twoBlockState x.1 x.2 := by
  refine List.mem_map.trans ⟨fun ⟨x, _, hx⟩ => ⟨x.1, x.2, ?_⟩, fun ⟨x, hx, hY⟩ =>
    ⟨⟨x, hx⟩, List.mem_attach _ _, KLRWObject.toList_injective ?_⟩⟩
  · rw [← hx, KLRWObject.toList_ofList]
  · rw [KLRWObject.toList_ofList, hY]

namespace KLRWObject

variable {Y : KLRWObject P} {w u : List V}

/-- A black strand of a block with a minuscule word has pairing `1` with the weight of the strands
of its block to its left. -/
lemma blockPairingBefore_eq_one_of_isMinusculeWord {l l' : List (StrandData V 2)} {m : Fin 2}
    {v : List V} (h' : Y.toList = l ++ .red m :: (v.map .black ++ l'))
    (hv : isMinusculeWord P m v = true) {p : Fin P.numStrands} (hp : l.length < p.val)
    (hp' : p.val ≤ l.length + v.length) {i : V} (hi : Y.strandSeq p = .black i) :
    Y.blockPairingBefore p i = 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hp
  have hkv : k < v.length := by omega
  have hs := strandSeq_eq_black_of_toList h' hkv (hk.trans (add_assoc _ _ _))
  obtain rfl : v[k] = i := StrandData.black.inj (hs.symm.trans hi)
  rw [blockPairingBefore_eq_contentPairing (by rw [hs]; rfl)
    (redBlock_eq_of_toList h' hp.le hp'), hk, add_assoc,
    blockCountBefore_eq_count_take h' hkv.le]
  exact of_decide_eq_true hv ⟨k, hkv⟩

variable (h : Y.toList = twoBlockState w u)
include h

omit [DecidableRel Γ.Adj] in
/-- The number of strands of `R w R u`. -/
lemma numStrands_of_toList_eq_twoBlockState : P.numStrands = w.length + u.length + 2 := by
  rw [← Y.length_toList, h, twoBlockState]
  simp only [List.length_cons, List.length_append, List.length_map]
  omega

omit [DecidableRel Γ.Adj] in
/-- The strands of `R w R u`, divided at the second red strand. -/
lemma toList_eq_append_of_toList_eq_twoBlockState :
    Y.toList = (.red 0 :: w.map .black) ++ .red 1 :: (u.map .black ++ []) := by
  rw [h, twoBlockState, List.append_nil, List.cons_append]

omit [DecidableRel Γ.Adj] in
/-- The content of the last block of `R w R u` is the content of `u`. -/
lemma blockCount_two_of_toList_eq_twoBlockState : Y.blockCount 2 = fun i => u.count i := by
  have := blockCountBefore_eq_count_take (toList_eq_append_of_toList_eq_twoBlockState h)
    (k := u.length) le_rfl
  rw [List.take_length] at this
  rw [← this, ← blockCountBefore_numStrands, numStrands_of_toList_eq_twoBlockState h]
  congr 1
  simp only [List.length_cons, List.length_map]
  omega

omit [DecidableRel Γ.Adj] in
/-- The last block of `R w R u` has as many black strands as `u` has letters. -/
lemma lastBlockLength_of_toList_eq_twoBlockState : Y.lastBlockLength = u.length := by
  have h' := toList_eq_append_of_toList_eq_twoBlockState h
  have hn := numStrands_of_toList_eq_twoBlockState h
  have ha : Y.IsLastRed ⟨w.length + 1, by omega⟩ := by
    refine ⟨by rw [strandSeq_eq_red_of_toList h' (by simp)]; rfl, fun p hp => ?_⟩
    have hp' : w.length + 1 < p.val := Fin.lt_def.1 hp
    rw [strandSeq_eq_black_of_toList h' (k := p.val - w.length - 2) (by omega)
      (by simp only [List.length_cons, List.length_map]; omega)]
    rfl
  rw [ha.lastBlockLength_eq]
  dsimp only
  omega

/-- If `w` and `u` are minuscule words, the blocks of `R w R u` are minuscule words. -/
theorem isBlockMinuscule_of_toList_eq_twoBlockState (hw : isMinusculeWord P 0 w = true)
    (hu : isMinusculeWord P 1 u = true) : Y.IsBlockMinuscule := by
  have h₁ : Y.toList = [] ++ .red 0 :: (w.map .black ++ .red 1 :: u.map .black) := h
  have h₂ := toList_eq_append_of_toList_eq_twoBlockState h
  have hn := numStrands_of_toList_eq_twoBlockState h
  have hl : (.red 0 :: w.map .black : List (StrandData V 2)).length = w.length + 1 := by simp
  refine ⟨fun p hp => by rw [strandSeq_eq_red_of_toList h₁ hp]; rfl, fun p i hi => ?_⟩
  have h0 : p.val ≠ 0 := fun h0 => by simp [strandSeq_eq_red_of_toList h₁ h0] at hi
  have h1 : p.val ≠ w.length + 1 := fun h1 => by
    simp [strandSeq_eq_red_of_toList h₂ (h1.trans hl.symm)] at hi
  obtain hlt | hlt := h1.lt_or_gt
  · exact blockPairingBefore_eq_one_of_isMinusculeWord h₁ hw (Nat.pos_of_ne_zero h0)
      (by simpa using Nat.le_of_lt_succ hlt) hi
  · exact blockPairingBefore_eq_one_of_isMinusculeWord h₂ hu (hl.trans_lt hlt) (by omega) hi

end KLRWObject

/-- The contents of the last blocks of the states of a list of pairs of words. -/
lemma map_blockCount_blockWordStates (h : checkBlockWords P Ws = true) :
    (blockWordStates h).map (·.blockCount 2) = Ws.map fun x => fun i => x.2.count i := by
  rw [blockWordStates, List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans List.attach_map_val
  exact KLRWObject.blockCount_two_of_toList_eq_twoBlockState (KLRWObject.toList_ofList _ _)

/-- The numbers of black strands of the last blocks are the lengths of the second words. -/
theorem map_lastBlockLength_blockWordStates (h : checkBlockWords P Ws = true) :
    (blockWordStates h).map (·.lastBlockLength) = Ws.map (·.2.length) := by
  rw [blockWordStates, List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans List.attach_map_val
  exact KLRWObject.lastBlockLength_of_toList_eq_twoBlockState (KLRWObject.toList_ofList _ _)

/-- **The states of a list of pairs of words that passes the test are named states**: they pass
`KLRW.checkNamedStates`, so they contain one state of every far class of states whose blocks are
minuscule words. -/
theorem checkNamedStates_blockWordStates (h : checkBlockWords P Ws = true) :
    checkNamedStates (blockWordStates h) = true := by
  have hc := checkBlockWords_iff.1 h
  have hmem (y) (hy : y ∈ Ws) : ∃ Y ∈ blockWordStates h, Y.blockCount 2 = fun i => y.2.count i := by
    have := List.mem_map_of_mem (f := fun x : List V × List V => fun i => x.2.count i) hy
    rwa [← map_blockCount_blockWordStates h, List.mem_map] at this
  refine checkNamedStates_iff.2 ⟨fun Y hY => ?_, ?_, ?_, fun Y hY i => ?_⟩
  · obtain ⟨x, hx, hYx⟩ := mem_blockWordStates.1 hY
    exact KLRWObject.isBlockMinuscule_of_toList_eq_twoBlockState hYx (hc.1 x hx).1.2 (hc.1 x hx).2
  · exact map_blockCount_blockWordStates h ▸ hc.2.1
  · obtain ⟨x, hx, hx0⟩ := hc.2.2.1
    refine (hmem x hx).imp fun Y hY => ⟨hY.1, hY.2.trans (funext fun i => ?_)⟩
    rw [hx0, List.count_nil, Pi.zero_apply]
  · obtain ⟨x, hx, hYx⟩ := mem_blockWordStates.1 hY
    rw [KLRWObject.blockCount_two_of_toList_eq_twoBlockState hYx]
    intro hlt hp
    obtain ⟨y, hy, hyx⟩ := hc.2.2.2 x hx i hlt hp
    exact (hmem y hy).imp fun Y hY => ⟨hY.1, hY.2.trans hyx⟩

end KLRW
