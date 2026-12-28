/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.GluedBlock

/-! # The last block of a set of glued crossings

Let `B` be a nonempty set of glued crossings whose blocks are minuscule words of a state `Y`. The
last block of `B` goes from the left strand of its first crossing `k₁` to the right strand of its
last crossing `k₀`. The short exact sequence of this block (`KLRW/FreeStrand/GluedBlockIdeal.lean`)
is the step of the inductions on `B`. This file makes `k₁` and `k₀` functions of `B`.

## Main definitions

* `KLRW.lastBlockFirst B hB`: the first crossing `k₁` of the last block. The last crossing `k₀` is
  `B.max' hB`.

## Main statements

* `KLRW.KLRWObject.IsGluedMinuscule.lastBlock`: the data of a step of the induction, for the
  crossings `lastBlockFirst B hB` and `B.max' hB`.
* `KLRW.KLRWObject.IsGluedMinuscule.erase_max'`,
  `KLRW.KLRWObject.IsGluedMinuscule.pullLeft_erase_lastBlockFirst`: without `k₀`, respectively
  without `k₁` and after the last strand of the block has moved to the left, the blocks stay
  minuscule words.
-/

@[expose] public section

namespace KLRW

/-! ## The first crossing of the last block -/

section LastBlockFirst

variable {n : ℕ} {B : Finset (Fin (n - 1))}

/-- The first crossing of the last block of a nonempty set `B` of glued crossings: the least
crossing `k` such that all crossings from `k` to the last crossing of `B` are glued. -/
def lastBlockFirst (B : Finset (Fin (n - 1))) (hB : B.Nonempty) : Fin (n - 1) :=
  (Finset.univ.filter fun k => ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B).min'
    ⟨B.max' hB, Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun _ h h' => h'.antisymm h ▸ B.max'_mem hB⟩⟩

/-- All crossings of the last block are glued. -/
lemma mem_of_lastBlockFirst_le (hB : B.Nonempty) {l : Fin (n - 1)} (h : lastBlockFirst B hB ≤ l)
    (h' : l ≤ B.max' hB) : l ∈ B := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun k => ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B)
  exact (Finset.mem_filter.1 (hmem _)).2 l h h'

/-- The first crossing of the last block is the least one from which on all crossings are glued. -/
lemma lastBlockFirst_le (hB : B.Nonempty) {k : Fin (n - 1)}
    (h : ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B) : lastBlockFirst B hB ≤ k :=
  Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- The first crossing of the last block is not after its last crossing. -/
lemma lastBlockFirst_le_max' (hB : B.Nonempty) : lastBlockFirst B hB ≤ B.max' hB :=
  lastBlockFirst_le hB fun _ h h' => h'.antisymm h ▸ B.max'_mem hB

/-- The first crossing of the last block is glued. -/
lemma lastBlockFirst_mem (hB : B.Nonempty) : lastBlockFirst B hB ∈ B :=
  mem_of_lastBlockFirst_le hB le_rfl (lastBlockFirst_le_max' hB)

/-- From the first crossing of the last block on, the glued crossings are those up to the last
one. -/
lemma mem_iff_le_max'_of_lastBlockFirst_le (hB : B.Nonempty) {k : Fin (n - 1)}
    (h : lastBlockFirst B hB ≤ k) :
    k ∈ B ↔ k ≤ B.max' hB :=
  ⟨B.le_max' k, mem_of_lastBlockFirst_le hB h⟩

@[deprecated (since := "2026-12-28")]
alias mem_iff_le_max' := mem_iff_le_max'_of_lastBlockFirst_le

/-- A crossing `k` of the last block is its first crossing if the crossing before `k` is not
glued. -/
lemma lastBlockFirst_eq (hB : B.Nonempty) {k : Fin (n - 1)}
    (h : ∀ l, k ≤ l → l ≤ B.max' hB → l ∈ B) (hle : k ≤ B.max' hB)
    (hk : ∀ l ∈ B, adjRight l ≠ adjLeft k) : lastBlockFirst B hB = k := by
  refine (lastBlockFirst_le hB h).antisymm (le_of_not_gt fun hlt => ?_)
  rw [Fin.lt_def] at hlt
  rw [Fin.le_def] at hle
  refine hk ⟨k.val - 1, by omega⟩ (mem_of_lastBlockFirst_le hB (Fin.le_def.2 ?_)
    (Fin.le_def.2 ?_)) (Fin.ext ?_)
  · exact Nat.le_sub_one_of_lt hlt
  · exact (Nat.sub_le _ _).trans hle
  · simp only [val_adjRight, val_adjLeft]
    omega

end LastBlockFirst

/-- Without its largest element, a nonempty finite set has one element less. Stated for sets of
elements of `Fin (n - 1)`, the case used here. -/
lemma _root_.Finset.card_erase_max' {n : ℕ} {B : Finset (Fin (n - 1))} (hB : B.Nonempty) :
    (B.erase (B.max' hB)).card = B.card - 1 :=
  Finset.card_erase_of_mem (B.max'_mem hB)

@[deprecated (since := "2026-12-28")]
alias card_erase_max' := Finset.card_erase_max'

/-- Without the first crossing of the last block, there is one glued crossing less. -/
lemma card_erase_lastBlockFirst {n : ℕ} {B : Finset (Fin (n - 1))} (hB : B.Nonempty) :
    (B.erase (lastBlockFirst B hB)).card = B.card - 1 :=
  Finset.card_erase_of_mem (lastBlockFirst_mem hB)

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed}

namespace KLRWObject

variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

namespace IsGluedMinuscule

variable [DecidableRel Γ.Adj]

/-- The last block starts with a red strand. -/
lemma color_adjLeft_lastBlockFirst (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    (Y.strandSeq (adjLeft (lastBlockFirst B hB))).color = .red := by
  obtain ⟨k₁, -, hle, hred, hl⟩ := h.exists_first (B.max'_mem hB)
  rwa [lastBlockFirst_eq hB hl hle (h.adjRight_ne_of_color_eq_red hred)]

/-- Cutting the last glued crossing keeps the blocks minuscule words. -/
theorem erase_max' (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    Y.IsGluedMinuscule (B.erase (B.max' hB)) :=
  h.erase_last (lastBlockFirst_le_max' hB) fun _ => mem_iff_le_max'_of_lastBlockFirst_le hB

/-- If the last strand of the last block moves to the first position of this block, and this
position is split off, the blocks stay minuscule words. -/
theorem pullLeft_erase_lastBlockFirst (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) :
    (Y.pullLeft (adjLeft (lastBlockFirst B hB)) (adjRight (B.max' hB))).IsGluedMinuscule
      (B.erase (lastBlockFirst B hB)) :=
  h.pullLeft_erase_first (lastBlockFirst_le_max' hB)
    (fun _ => mem_iff_le_max'_of_lastBlockFirst_le hB) (h.color_adjLeft_lastBlockFirst hB)

/-- **The data of a step of the induction, for explicit crossings.** This is
`KLRW.KLRWObject.IsGluedMinuscule.exists_lastBlock` with `k₁ = lastBlockFirst B hB` and
`k₀ = B.max' hB`. The last block goes from the left strand `ρ` of `k₁` to the right strand `q` of
`k₀`. The other conclusions are `lastBlockFirst_mem`, `Finset.max'_mem`, `erase_max'` and
`pullLeft_erase_lastBlockFirst`. -/
theorem lastBlock (h : Y.IsGluedMinuscule B) (hB : B.Nonempty) {ρ q : Fin P.numStrands}
    (hρ : ρ = adjLeft (lastBlockFirst B hB)) (hq : q = adjRight (B.max' hB)) : ρ < q ∧
      (∀ p, gluedBlock B p = gluedBlock B q ↔ ρ ≤ p ∧ p ≤ q) ∧
      (∀ p p', gluedBlock (B.erase (B.max' hB)) p = gluedBlock (B.erase (B.max' hB)) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = q ↔ p' = q)) ∧
      (∀ p p', gluedBlock (B.erase (lastBlockFirst B hB)) p =
          gluedBlock (B.erase (lastBlockFirst B hB)) p' ↔
        gluedBlock B p = gluedBlock B p' ∧ (p = ρ ↔ p' = ρ)) ∧
      (Y.strandSeq ρ).color = .red ∧
      (∀ p, ρ < p → p ≤ q → (Y.strandSeq p).color = .black) ∧
      Y.IsMinusculeBetween ρ q := by
  subst hρ hq
  exact h.lastBlock_of_forall_mem_iff (lastBlockFirst_le_max' hB)
    (fun _ => mem_iff_le_max'_of_lastBlockFirst_le hB) (h.color_adjLeft_lastBlockFirst hB)

end IsGluedMinuscule

end KLRWObject

end KLRW
