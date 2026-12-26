/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.WordCommutation
public import KLRW.Basis.WordPerm
public import KLRW.Flip
public import KLRW.Minuscule.Basic

/-! # The state in which a strand has moved to the left

Let `W` be a state and `a ≤ q` two positions. This file defines the state `W.pullLeft a q`, in which
the strand at `q` has moved to the position `a`, and describes its strands and its states after a
crossing. It is about states only and does not use the KLRW algebra. The diagrams of the moving
strand are in `KLRW/Standard/CycleSlide.lean`.

## Main definitions

* `KLRW.KLRWObject.pullLeft W a q`: the state `W` with the strand at `q` moved left to `a`.

## Main statements

* `KLRW.KLRWObject.strandSeq_pullLeft`: the strands of `W.pullLeft a q`.
* `KLRW.KLRWObject.isFarCross_pullLeft_iff_of_far`,
  `KLRW.KLRWObject.isFarCross_pullLeft_iff_of_mem`: the far crossings of `W.pullLeft a q`.
* `KLRW.KLRWObject.pullLeft_pullLeft_comm`: moving two strands to the left, in the two orders, gives
  the same state.

## Implementation notes

The state `W.pullLeft a q` is defined for all `a` and `q`. The description of its strands needs the
moving strand to be black: a crossing of two red strands does not move them.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-! ## The crossings of a braid -/

/-- The three crossings of a braid lead to the same state in both orders. -/
lemma strandGenSeqEnd_braid (M : KLRWObject P) (b : Fin (P.numStrands - 2)) :
    strandGenSeqEnd M [.cross (braidCrossRight b), .cross (braidCrossLeft b),
        .cross (braidCrossRight b)] =
      strandGenSeqEnd M [.cross (braidCrossLeft b), .cross (braidCrossRight b),
        .cross (braidCrossLeft b)] :=
  (M.afterCross_braid b).symm

/-- Two crossings at consecutive positions are the two crossings of a braid. -/
lemma exists_eq_braidCross {n : ℕ} {k k' : Fin (n - 1)} (hk : k'.val = k.val + 1) :
    ∃ b : Fin (n - 2), k = braidCrossLeft b ∧ k' = braidCrossRight b :=
  (exists_braidCross_eq hk.symm).imp fun _ h => ⟨h.1.symm, h.2.symm⟩

/-- A braid has no correction term if, whenever its outer strands have the same label `i`, its
middle strand is black with a label that is not adjacent to `i`. -/
lemma KLRWObject.AtBraid.not_braidHasCorrection {N : KLRWObject P} {b : Fin (P.numStrands - 2)}
    {d₁ d₂ d₃ : StrandData V numRed} (hN : N.AtBraid b d₁ d₂ d₃)
    (h : ∀ i, d₃ = .black i → d₁ = .black i → ∃ j, d₂ = .black j ∧ ¬ Γ.Adj i j) :
    ¬ N.BraidHasCorrection b := by
  obtain ⟨rfl, rfl, rfl⟩ := hN
  rintro (⟨i, j, hij, h₁, h₂, h₃⟩ | ⟨m, i, h₁, h₂, h₃⟩) <;>
    obtain ⟨j', hj', hn⟩ := h i h₃ h₁
  · exact hn (StrandData.black.inj (hj'.symm.trans h₂) ▸ hij)
  · simp [h₂] at hj'

/-! ## Moving a strand to the left -/

namespace KLRWObject

variable (W : KLRWObject P)

/-- The state `W` with the strand at the position `q` moved left to the position `a ≤ q`; the
strands at the positions `a, …, q - 1` move one step to the right. (The description holds if the
strand at `q` is black. Red strands do not cross.) -/
def pullLeft (a q : ℕ) : KLRWObject P :=
  strandGenSeqEnd W ((cycleWord a q).map .cross)

/-- A strand that moves left by no step stays in place. -/
lemma pullLeft_of_le {a q : ℕ} (h : q ≤ a) : W.pullLeft a q = W := by
  rw [pullLeft, cycleWord_eq_nil_of_le h]
  rfl

@[simp] lemma pullLeft_self (a : ℕ) : W.pullLeft a a = W :=
  W.pullLeft_of_le le_rfl

/-- Moving a strand from `q` to `b` and then to `a` moves it from `q` to `a`. -/
lemma pullLeft_pullLeft {a b q : ℕ} (hab : a ≤ b) (hbq : b ≤ q) :
    (W.pullLeft b q).pullLeft a b = W.pullLeft a q := by
  rw [pullLeft, pullLeft, pullLeft, ← strandGenSeqEnd_append, ← List.map_append,
    cycleWord_append hab hbq]

/-- The last step of the strand that moves left to the position `k`. -/
lemma afterCross_pullLeft {k : Fin (P.numStrands - 1)} {q : ℕ} (h : k.val < q) :
    (W.pullLeft (k.val + 1) q).afterCross k = W.pullLeft k.val q := by
  rw [pullLeft, pullLeft, cycleWord_eq_cons h]
  rfl

/-- The first step of the strand that moves right from the position `k`. -/
lemma pullLeft_afterCross {k : Fin (P.numStrands - 1)} {q : ℕ} (h : k.val < q) :
    (W.pullLeft k.val q).afterCross k = W.pullLeft (k.val + 1) q := by
  rw [← W.afterCross_pullLeft h, afterCross_afterCross]

/-- Running the reversed crossings leads back from `W.pullLeft a q` to `W`. -/
lemma strandGenSeqEnd_pullLeft (a q : ℕ) :
    strandGenSeqEnd (W.pullLeft a q) ((cycleWord a q).reverse.map .cross) = W := by
  rw [List.map_reverse, pullLeft, strandGenSeqEnd_reverse]

/-- The first part of the path from `a` to `q` leads to the state in which the moving strand is at
the position `b`. -/
lemma strandGenSeqEnd_pullLeft_of_le {a b q : ℕ} (hab : a ≤ b) (hbq : b ≤ q) :
    strandGenSeqEnd (W.pullLeft a q) ((cycleWord a b).reverse.map .cross) = W.pullLeft b q := by
  rw [← W.pullLeft_pullLeft hab hbq, strandGenSeqEnd_pullLeft]

/-! ### The strands -/

section Strands

variable {W} {a : ℕ} {q : Fin P.numStrands}

/-- The strands of `W.pullLeft a q`, by the permutation of the crossings. -/
lemma strandSeq_pullLeft (hq : (W.strandSeq q).color = .black) (a : ℕ) :
    (W.pullLeft a q.val).strandSeq = W.strandSeq ∘ ⇑(cyclePerm a q.val)⁻¹ :=
  strandSeq_strandGenSeqEnd_map_cross (isCrossable_cycleWord hq a)

/-- The strand at the position `a` of `W.pullLeft a q` is the moving strand. -/
lemma strandSeq_pullLeft_of_eq (hq : (W.strandSeq q).color = .black) (haq : a ≤ q.val)
    {p : Fin P.numStrands} (hp : p.val = a) :
    (W.pullLeft a q.val).strandSeq p = W.strandSeq q := by
  rw [strandSeq_pullLeft hq, Function.comp_apply, cyclePerm_inv_apply_of_eq haq q.isLt hp]

/-- The strands that the moving strand crosses are one step further to the right in
`W.pullLeft a q`. -/
lemma strandSeq_pullLeft_of_mem (hq : (W.strandSeq q).color = .black) {p p' : Fin P.numStrands}
    (hap : a ≤ p.val) (hpq : p.val < q.val) (hp' : p'.val = p.val + 1) :
    (W.pullLeft a q.val).strandSeq p' = W.strandSeq p := by
  rw [strandSeq_pullLeft hq, Function.comp_apply, cyclePerm_inv_apply_of_lt q.isLt hap hpq hp']

/-- The strands away from the path are at the same positions in `W.pullLeft a q`. -/
lemma strandSeq_pullLeft_of_far (hq : (W.strandSeq q).color = .black) {p : Fin P.numStrands}
    (hp : p.val < a ∨ q.val < p.val) : (W.pullLeft a q.val).strandSeq p = W.strandSeq p := by
  have hfix : cyclePerm a q.val p = p := hp.elim cyclePerm_apply_of_lt cyclePerm_apply_of_gt
  rw [strandSeq_pullLeft hq, Function.comp_apply, Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm]

/-- The strands at the crossing `k + 1` of `W.pullLeft a q` are the strands at the crossing `k`
of `W`, if the moving strand passes them. -/
lemma strandSeq_pullLeft_adj {k k' : Fin (P.numStrands - 1)}
    (hq : (W.strandSeq q).color = .black) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val) :
    (W.pullLeft a q).strandSeq (adjLeft k') = W.strandSeq (adjLeft k) ∧
      (W.pullLeft a q).strandSeq (adjRight k') = W.strandSeq (adjRight k) :=
  ⟨strandSeq_pullLeft_of_mem hq hak (by rw [val_adjLeft]; omega) hk,
    strandSeq_pullLeft_of_mem hq (by rw [val_adjRight]; omega) hkq
      (by rw [val_adjRight, val_adjRight, hk])⟩

/-- A crossing away from the path of the moving strand is far before the move if and only if it is
far after it. -/
lemma isFarCross_pullLeft_iff_of_far {k : Fin (P.numStrands - 1)}
    (hq : (W.strandSeq q).color = .black) (h : k.val + 1 < a ∨ q.val < k.val) :
    (W.pullLeft a q).IsFarCross k ↔ W.IsFarCross k :=
  isFarCross_congr (strandSeq_pullLeft_of_far hq (by rw [val_adjLeft]; omega))
    (strandSeq_pullLeft_of_far hq (by rw [val_adjRight]; omega))

/-- The crossing `k + 1` of `W.pullLeft a q` is far if and only if the crossing `k` of `W` is, if
the moving strand passes the two strands. -/
lemma isFarCross_pullLeft_iff_of_mem {k k' : Fin (P.numStrands - 1)}
    (hq : (W.strandSeq q).color = .black) (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q.val) : (W.pullLeft a q).IsFarCross k' ↔ W.IsFarCross k :=
  isFarCross_congr (strandSeq_pullLeft_adj hq hk hak hkq).1
    (strandSeq_pullLeft_adj hq hk hak hkq).2

/-- The strand of `Y` at the position `r` is at the position `cyclePerm a q r` of
`Y.pullLeft a q`. -/
lemma strandSeq_pullLeft_cyclePerm {Y : KLRWObject P} {a q : Fin P.numStrands}
    (hq : (Y.strandSeq q).color = .black) (r : Fin P.numStrands) :
    (Y.pullLeft a q).strandSeq (cyclePerm a.val q.val r) = Y.strandSeq r := by
  simp [strandSeq_pullLeft hq]

end Strands

/-! ### The states after a crossing -/

variable {a : ℕ} {k k' : Fin (P.numStrands - 1)} {q : ℕ}

/-- After the crossing of the positions `q` and `q + 1`, the strand at `q` is at `q + 1`. -/
lemma pullLeft_afterCross_of_eq (hak : a ≤ k.val) :
    (W.afterCross k).pullLeft a (k.val + 1) = W.pullLeft a k.val := by
  rw [← pullLeft_pullLeft _ hak (Nat.le_succ _),
    ← (W.afterCross k).afterCross_pullLeft (Nat.lt_succ_self _), pullLeft_self,
    afterCross_afterCross]

/-- A crossing away from the path from `q` to `a` commutes with it. -/
lemma pullLeft_afterCross_of_far (h : k.val + 1 < a ∨ q < k.val) :
    (W.afterCross k).pullLeft a q = (W.pullLeft a q).afterCross k :=
  strandGenSeqEnd_map_cross_afterCross W fun l hl => by
    have := mem_cycleWord.mp hl
    omega

/-- A crossing of two strands that the moving strand passes is one step further to the right
after the strand has moved to the left. -/
lemma pullLeft_afterCross_of_mem (hk : k'.val = k.val + 1) (hak : a ≤ k.val)
    (hkq : k.val + 1 < q) :
    (W.afterCross k).pullLeft a q = (W.pullLeft a q).afterCross k' := by
  obtain ⟨b, rfl, rfl⟩ := exists_eq_braidCross hk
  rw [← pullLeft_pullLeft _ hak (by omega), ← pullLeft_pullLeft W hak (by omega),
    ← pullLeft_afterCross_of_far _ (.inr (by omega))]
  congr 1
  rw [val_braidCrossLeft, pullLeft, pullLeft, cycleWord_eq_append_braidCross b le_rfl hkq,
    cycleWord_self]
  simp only [List.nil_append, List.map_cons, strandGenSeqEnd_cons, StrandGenOp.apply_cross]
  have hfar : ∀ l ∈ (cycleWord (b.val + 2) q : List (Fin (P.numStrands - 1))),
      (braidCrossLeft b).val + 1 < l.val ∨ l.val + 1 < (braidCrossLeft b).val :=
    fun l hl => .inl (mem_cycleWord.mp hl).1
  rw [strandGenSeqEnd_map_cross_afterCross W hfar, afterCross_braid]

variable {W} in
/-- Moving the strand at the position `k + 1` of `W` left to `a` gives the same state if this
strand first crosses its left neighbour. -/
lemma pullLeft_afterCross_adjLeft (hak : a ≤ k.val) :
    (W.afterCross k).pullLeft a (adjLeft k) = W.pullLeft a (adjRight k) := by
  have h := (W.afterCross k).pullLeft_afterCross_of_eq hak
  rwa [afterCross_afterCross, eq_comm] at h

/-- **The sources agree.** Moving the strand at `p` to `a` and then the strand at `q` to `a` gives
the same state as moving the strand at `q` to `a` and then the strand of `p`, which is now at
`p + 1`, to `a + 1`. -/
theorem pullLeft_pullLeft_comm (W : KLRWObject P) {a p : ℕ} {q : Fin P.numStrands}
    (hap : a ≤ p) (hpq : p < q.val) :
    (W.pullLeft a p).pullLeft a q = (W.pullLeft a q).pullLeft (a + 1) (p + 1) := by
  induction p, hap using Nat.le_induction generalizing W with
  | base => rw [pullLeft_self, pullLeft_self]
  | succ n han ih =>
    obtain ⟨k, rfl⟩ : ∃ k : Fin (P.numStrands - 1), k.val = n := ⟨⟨n, by omega⟩, rfl⟩
    let k' : Fin (P.numStrands - 1) := ⟨k.val + 1, by omega⟩
    have h₁ := (W.afterCross k).pullLeft_afterCross_of_eq han
    have h₂ := ((W.pullLeft a q).afterCross k').pullLeft_afterCross_of_eq (k := k')
      (Nat.succ_le_succ han)
    rw [afterCross_afterCross] at h₁ h₂
    rw [h₁, ih _ (by omega), W.pullLeft_afterCross_of_mem (k' := k') rfl han hpq]
    exact h₂.symm

end KLRWObject

end KLRW
