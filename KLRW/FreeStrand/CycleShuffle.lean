/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.LehmerCode
public import KLRW.Standard.CycleSlide

/-! # The shuffle of a strand that moves left

The strand that moves left from the position `q` to the position `a` is the reflection of the
shuffle of the cycle `KLRW.cyclePerm a q`. This file proves this, and general facts on the diagram
`KLRW.pullLeftMorph` of this strand.

## Main statements

* `KLRW.normalWord_cyclePerm`: the normal word of a cycle is its cycle word.
* `KLRW.shuffleSource_cyclePerm`, `KLRW.unop_flip_shuffleMorph_cyclePerm`: the source and the
  reflection of the shuffle of a cycle.
* `KLRW.pullLeftMorph_mem_blockHom`: a strand that moves left inside its block gives a diagram
  inside the blocks.
* `KLRW.pullLeftMorph_succ`: the first step of a strand that moves left.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {α : Type*} [PartialOrder α] {blk : Fin P.numStrands → α}

/-- The cycle word that moves the strand at `q` to the left is a normal word on `m > q` strands. -/
lemma isNormalWord_cycleWord {n a q m : ℕ} (haq : a ≤ q) (hq : q < m) (hm : m ≤ n) :
    IsNormalWord m (cycleWord a q : List (Fin (n - 1))) := by
  induction m, hq using Nat.le_induction with
  | base => simpa using (IsNormalWord.nil (by omega)).succ a haq hm
  | succ m _ ih => simpa using (ih (by omega)).succ m le_rfl hm

/-- The normal word of the cycle `cyclePerm a q` is its cycle word. -/
lemma normalWord_cyclePerm {n a : ℕ} {q : Fin n} (haq : a ≤ q.val) :
    normalWord (cyclePerm a q.val : Equiv.Perm (Fin n)) = cycleWord a q.val := by
  rw [← normalWord_wordPerm (isNormalWord_cycleWord haq q.isLt le_rfl), wordPerm_cycleWord]

/-- The source of the shuffle `cyclePerm a t` is `Y` with the strand at `t` moved left to `a`. -/
lemma shuffleSource_cyclePerm (Y : KLRWObject P) {a : ℕ} {t : Fin P.numStrands}
    (hat : a ≤ t.val) : shuffleSource Y (cyclePerm a t.val) = Y.pullLeft a t.val := by
  rw [shuffleSource, normalWord_cyclePerm hat, KLRWObject.pullLeft]

variable (θ) in
/-- The reflection of the shuffle `cyclePerm a t` is the strand that moves left from `t` to `a`. -/
lemma unop_flip_shuffleMorph_cyclePerm (Y : KLRWObject P) {a : ℕ} {t : Fin P.numStrands}
    (hat : a ≤ t.val) : (KLRWAlg.flip θ (shuffleMorph θ Y (cyclePerm a t.val))).unop =
      pullLeftMorph θ Y a t.val := by
  rw [← unop_flip_pushRightMorph, shuffleMorph, shuffleSource_cyclePerm Y hat,
    normalWord_cyclePerm hat, pushRightMorph]

variable (θ) in
/-- A strand that moves left inside its block gives a diagram inside the blocks. -/
lemma pullLeftMorph_mem_blockHom (hblk : Monotone blk) (Y : KLRWObject P) {a t : Fin P.numStrands}
    (h : blk a = blk t) : pullLeftMorph θ Y a t ∈ blockHom θ blk Y (Y.pullLeft a t) :=
  wordMorph_mem_blockHom ((crossingsIn_map_cross _).2 fun _ =>
    blk_adjLeft_eq_of_mem_cycleWord hblk rfl rfl h) rfl

/-! ## The first step -/

variable {W : KLRWObject P} {a : ℕ} {k : Fin (P.numStrands - 1)}

/-- **The first step of the strand that moves left** from `k + 1` to `a` is the crossing `k`. -/
lemma pullLeftMorph_succ (hak : a ≤ k.val) : pullLeftMorph θ W a (k.val + 1) =
    pullLeftMorph θ (W.afterCross k) a k.val * wordMorph θ W [.cross k] := by
  rw [pullLeftMorph, pullLeftMorph, ← cycleWord_append hak (Nat.le_succ _),
    cycleWord_eq_cons (Nat.lt_succ_self _), cycleWord_self, List.map_append, wordMorph_append]
  rfl

end KLRW
