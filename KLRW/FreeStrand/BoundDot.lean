/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.BlockVanishing
public import KLRW.FreeStrand.CyclotomicIdeal
public import KLRW.Standard.BlockMove

/-! # The dots of the bound strands vanish modulo the cyclotomic ideal

Let `Y` be a state with a red strand at the position `ρ`, followed by black strands with pairing `1`
up to the position `q`. In the state `Y.pullLeft ρ q` the strand at `q` has moved to the left of the
red strand, and the positions `ρ + 1, …, q` are a red strand followed by black strands with pairing
`1`. This file proves that the dots of these black strands lie in the cyclotomic ideal of
`Y.pullLeft ρ q`, if the positions `ρ + 1, …, q` are in one block.

## Main results

* `KLRW.isBlockIdealFamily_cyclotomicIdeal`: the cyclotomic ideals of a block function are a block
  ideal family, so the results of `KLRW/FreeStrand/BlockVanishing.lean` apply to them.
* `KLRW.KLRWObject.IsMinusculeBetween.pullLeft`: the strands between `ρ` and `q` stay minuscule.
* `KLRW.wordMorph_dot_mem_cyclotomicIdeal_pullLeft`: the dots of the bound strands vanish.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {α : Type*} {blk : Fin P.numStrands → α}

variable (θ blk) in
/-- **The cyclotomic ideals of a block function are a block ideal family**: they are closed under
right multiplication by crossings inside the blocks, and they contain the idempotents of the
violated states. -/
theorem isBlockIdealFamily_cyclotomicIdeal : IsBlockIdealFamily blk (cyclotomicIdeal θ blk) where
  mul_cross_mem _ k hk _ hx := mul_mem_cyclotomicIdeal hx
    (wordMorph_mem_blockHom ((crossingsIn_cons_cross k []).2 ⟨hk, crossingsIn_nil⟩) rfl)
  idemMorph_mem _ k hk hred := idemMorph_mem_cyclotomicIdeal ⟨k, hk, hred⟩

variable [DecidableRel Γ.Adj] {Y : KLRWObject P} {ρ a q p : Fin P.numStrands}

/-- If the strands of `Y` between the red strand at `ρ` and the position `q` are minuscule, the
strands of `Y.pullLeft ρ q` at the positions `ρ + 2, …, q` are black with pairing `1`. -/
lemma KLRWObject.IsMinusculeBetween.exists_strandSeq_pullLeft_eq_black
    (hY : Y.IsMinusculeBetween ρ q) (hq : (Y.strandSeq q).color = .black)
    {r : Fin P.numStrands} (hr : ρ.val + 1 < r.val) (hrq : r ≤ q) :
    ∃ i, (Y.pullLeft ρ q).strandSeq r = .black i ∧
      (Y.pullLeft ρ q).blockPairingBefore r i = 1 := by
  rw [Fin.le_def] at hrq
  let s : Fin P.numStrands := ⟨r.val - 1, by omega⟩
  have hs : r.val = s.val + 1 := by dsimp only [s]; omega
  have hρs : ρ < s := Fin.lt_def.2 (by omega)
  have hsq : s < q := Fin.lt_def.2 (by omega)
  obtain ⟨i, hi, hi1⟩ := hY.2 s hρs hsq
  refine ⟨i, ?_, ?_⟩
  · rw [strandSeq_pullLeft_of_mem hq hρs.le hsq hs, hi]
  · rw [blockPairingBefore_pullLeft_of_mem hY.1 hq hρs.le hsq hs, hi1]

/-- If the strands of `Y` between the red strand at `ρ` and the position `q` are minuscule, then the
strands of `Y.pullLeft ρ q` between the red strand, now at `ρ + 1`, and a position `p ≤ q` are
minuscule. -/
lemma KLRWObject.IsMinusculeBetween.pullLeft (hY : Y.IsMinusculeBetween ρ q)
    (hq : (Y.strandSeq q).color = .black) (hρq : ρ < q) (ha : a.val = ρ.val + 1) (hpq : p ≤ q) :
    (Y.pullLeft ρ q).IsMinusculeBetween a p := by
  refine ⟨color_pullLeft_eq_red hY.1 hq hρq ha, fun r har hrp => ?_⟩
  rw [Fin.lt_def, ha] at har
  exact hY.exists_strandSeq_pullLeft_eq_black hq har (hrp.le.trans hpq)

/-- **The dots of the bound strands vanish.** Let `Y` have a red strand at `ρ` and black strands
with pairing `1` strictly between `ρ` and `q`, and let the positions `ρ + 1, …, q` be in one block.
After the black strand at `q` has moved to `ρ`, the dots at the positions `ρ + 2, …, q` lie in the
cyclotomic ideal. -/
theorem wordMorph_dot_mem_cyclotomicIdeal_pullLeft (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hY : Y.IsMinusculeBetween ρ q)
    (hq : (Y.strandSeq q).color = .black)
    (hblk : ∀ p p', ρ < p → p ≤ q → ρ < p' → p' ≤ q → blk p = blk p')
    (hp : ρ.val + 1 < p.val) (hpq : p ≤ q) :
    wordMorph θ (Y.pullLeft ρ q) [.dot p] ∈ cyclotomicIdeal θ blk (Y.pullLeft ρ q) := by
  let a : Fin P.numStrands := ⟨ρ.val + 1, by omega⟩
  have hρa : ρ < a := Fin.lt_def.2 (Nat.lt_succ_self _)
  have hap : a < p := hp
  have hρq : ρ < q := (hρa.trans hap).trans_le hpq
  have hM := hY.pullLeft hq hρq (a := a) rfl (le_refl q)
  obtain ⟨j, hj, hj1⟩ := hY.exists_strandSeq_pullLeft_eq_black hq hp hpq
  exact ((isBlockIdealFamily_cyclotomicIdeal θ
    blk).idemMorph_mem_and_dot_mem_of_isMinusculeBetween hr ht hu hap (fun r har hrp =>
      hblk _ _ (hρa.trans_le har) (hrp.trans hpq) hρa (hap.le.trans hpq)) (hM.of_le hpq) hj).2 hj1

end KLRW
