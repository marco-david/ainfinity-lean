/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Basic
public import KLRW.Standard.PullLeft

/-! # The blocks after a strand has moved to the left

Let `Y` be a state and `a ≤ q` two positions, and let the strand at `q` be black. This file compares
the blocks (`KLRW.KLRWObject.redBlock`) of `Y` and of the state `Y.pullLeft a q`, in which this
strand has moved to the position `a`.

## Main statements

* `KLRW.KLRWObject.redBlock_pullLeft_cyclePerm`: the other strands stay in their blocks;
  `KLRW.KLRWObject.redBlock_pullLeft_of_ne` is the case of the last strand.
* `KLRW.KLRWObject.redBlock_pullLeft_self_add_one`: if the strand at `a` is red, the moved strand
  goes to the block before the block of `a`.
* `KLRW.KLRWObject.redBlock_pullLeft_lt`: in this case, the moved strand is the last strand of its
  block.
* `KLRW.KLRWObject.IsLastRed.pullLeft`: if the last red strand is at the position `a`, it is at the
  position `a + 1` after the move.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

namespace KLRWObject

section Blocks

variable {Y : KLRWObject P} {a a' p q : Fin P.numStrands}

/-- The strands other than the moved strand stay in their blocks. -/
lemma redBlock_pullLeft_cyclePerm (hq : (Y.strandSeq q).color = .black) (haq : a ≤ q)
    {r : Fin P.numStrands} (hr : r ≠ q) :
    (Y.pullLeft a q).redBlock (cyclePerm a.val q.val r) = Y.redBlock r := by
  refine (Finset.card_equiv (cyclePerm a.val q.val) fun t => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_Iic, strandSeq_pullLeft_cyclePerm hq]
  refine and_congr_left fun ht => ?_
  have htq : t ≠ q := fun h => by simp [h, hq] at ht
  rw [← not_lt, ← not_lt, cyclePerm_lt_iff haq hr htq]

/-- If the strand at `a` is red, the strand that moves to the position `a` goes to the block before
the block of `a`. -/
lemma redBlock_pullLeft_self_add_one (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) :
    (Y.pullLeft a q).redBlock a + 1 = Y.redBlock a := by
  have hc : adjRight (⟨a.val, by omega⟩ : Fin (P.numStrands - 1)) = cyclePerm a.val q.val a :=
    Fin.ext (by rw [val_cyclePerm_apply_eq_ite haq.le]; simp [haq, haq.ne])
  have h := (Y.pullLeft a q).redBlock_adjRight ⟨a.val, by omega⟩
  rwa [hc, redBlock_pullLeft_cyclePerm hq haq.le haq.ne, strandSeq_pullLeft_cyclePerm hq, ha,
    ite_eq_left rfl, eq_comm] at h

/-- The strand of `Y.pullLeft a q` at the position `a + 1` is the strand of `Y` at `a`. -/
lemma color_pullLeft_eq_red (ha : (Y.strandSeq a).color = .red)
    (hq : (Y.strandSeq q).color = .black) (haq : a < q) (hp : p.val = a.val + 1) :
    ((Y.pullLeft a q).strandSeq p).color = .red := by
  rwa [strandSeq_pullLeft_of_mem hq le_rfl haq hp]

/-- If the last red strand of `Y` is at the position `a`, the strands of `Y.pullLeft a q` to the
right of `a + 1` are black. -/
lemma color_pullLeft_eq_black (hblack : ∀ p, a < p → (Y.strandSeq p).color = .black)
    (haq : a < q) (hp : a.val + 1 < p.val) :
    ((Y.pullLeft a q).strandSeq p).color = .black := by
  obtain ⟨r, rfl⟩ := (cyclePerm a.val q.val).surjective p
  rw [strandSeq_pullLeft_cyclePerm (hblack q haq)]
  refine hblack r ?_
  rw [val_cyclePerm_apply_eq_ite haq.le] at hp
  split_ifs at hp <;> omega

/-- After a black strand has moved to the left of the last red strand, the last red strand is one
step further to the right. -/
lemma IsLastRed.pullLeft (ha : Y.IsLastRed a) (haq : a < q) (ha' : a'.val = a.val + 1) :
    (Y.pullLeft a q).IsLastRed a' :=
  ⟨color_pullLeft_eq_red ha.1 (ha.2 q haq) haq ha',
    fun _ hp => color_pullLeft_eq_black ha.2 haq (ha' ▸ hp)⟩

/-- After the move the last red strand is at the position `a + 1`. -/
lemma IsLastRed.pullLeft_add_one (ha : Y.IsLastRed a) (haq : a < q) :
    (Y.pullLeft a q).IsLastRed ⟨a.val + 1, (Nat.succ_le_of_lt haq).trans_lt q.isLt⟩ :=
  ha.pullLeft haq rfl

/-- The moved strand is not in the last block. -/
lemma IsLastRed.redBlock_pullLeft_self_ne (ha : Y.IsLastRed a) (haq : a < q) :
    (Y.pullLeft a q).redBlock a ≠ numRed := by
  have := redBlock_pullLeft_self_add_one ha.1 (ha.2 q haq) haq
  have := redBlock_eq_numRed ha.2
  omega

end Blocks

section LastStrand

variable {ℓ : Fin P.numStrands} {a : ℕ} {U : KLRWObject P}

/-- If the last strand of `U` is black and moves left to the position `a`, the other strands stay in
their blocks. This is `redBlock_pullLeft_cyclePerm` for the last strand, by the positions after the
move. -/
lemma redBlock_pullLeft_of_ne (hℓ : ℓ.val + 1 = P.numStrands)
    (hU : (U.strandSeq ℓ).color = .black) (ha : a ≤ ℓ.val) {p : Fin P.numStrands}
    (hp : p.val ≠ a) :
    (U.pullLeft a ℓ.val).redBlock p = U.redBlock ((cyclePerm a ℓ.val)⁻¹ p) := by
  have hr : (cyclePerm a ℓ.val)⁻¹ p ≠ ℓ := fun h => hp <| by
    rw [Equiv.Perm.inv_eq_iff_eq.1 h]
    exact val_cyclePerm_apply ha ℓ.isLt
  simpa using redBlock_pullLeft_cyclePerm (a := ⟨a, hℓ ▸ Nat.lt_succ_of_le ha⟩) hU ha hr

/-- If the strand of `U` at the position `a` is red, a black strand that moves left to the position
`a` is the last strand of its block. -/
lemma redBlock_pullLeft_lt (hU : (U.strandSeq ℓ).color = .black) (ha : a < ℓ.val)
    {p q : Fin P.numStrands} (hp : p.val = a) (hred : (U.strandSeq p).color = .red)
    (hpq : p < q) : (U.pullLeft a ℓ.val).redBlock p < (U.pullLeft a ℓ.val).redBlock q := by
  have hr : ((U.pullLeft a ℓ.val).strandSeq ⟨p.val + 1, by omega⟩).color = .red := by
    rwa [strandSeq_pullLeft_of_mem hU hp.ge (hp ▸ ha) rfl]
  exact (redBlock_lt_of_color_eq_red (Fin.lt_def.2 (Nat.lt_succ_self _)) hr).trans_le
    (redBlock_monotone _ (Fin.le_def.2 hpq))

end LastStrand

end KLRWObject

end KLRW
