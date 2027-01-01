/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Strand.RawStrandStep

/-! # The test of a block that is built one strand at a time

A raw tower is a list of raw steps (`RawStrandStep`), the last step first. It starts with the block
with one summand for the state with one red strand and no black strand, and every step adds a black
strand at the right end. So the raw tower also lists the labels of the black strands.

## Main definitions

* `towerBlock`: the raw block after the last step.
* `checkTower`: the test of all steps.

## Main statements

* `exists_isStrandTower`: soundness. The raw block after the last step describes an augmented block
  that is built one strand at a time (`KLRW.AugmentedBlock.IsStrandTower`). If the parameters are
  units, this block is a resolution.
-/

@[expose] public section

namespace KLRW.Certificate

variable {S V : Type*} [CommRing S]

/-- The labels of the black strands of a raw tower, from right to left. -/
abbrev towerWord (T : List (RawStrandStep S V)) : List V := T.map (·.letter)

/-- The raw block after the last step of a raw tower. -/
def towerBlock : List (RawStrandStep S V) → RawBlock S V 1
  | [] => .single [.red 0]
  | s :: _ => s.retract.block

variable [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]

/-- **The test of a raw tower**: the test of every step. -/
def checkTower (θ : KLRWParams S Γ) (ω : DominantWeight Γ) : List (RawStrandStep S V) → Bool
  | [] => true
  | s :: T => s.check θ ω (towerWord T) (towerBlock T) && checkTower θ ω T

variable {θ : KLRWParams S Γ} {ω : DominantWeight Γ} {T : List (RawStrandStep S V)}

/-- The first steps of a tower that passes the test pass the test. -/
lemma checkTower_drop (h : checkTower θ ω T = true) (k : ℕ) :
    checkTower θ ω (T.drop k) = true := by
  induction k generalizing T with
  | zero => exact h
  | succ k ih =>
    cases T with
    | nil => rfl
    | cons s T => exact ih (Bool.and_eq_true_iff.1 h).2

/-- **Soundness of the test of a raw tower.** -/
theorem exists_isStrandTower (h : checkTower θ ω T = true) :
    ∃ (D : AugmentedBlock θ (.ofWord ω (towerWord T))) (e : D.complex.ι → ℕ),
      (towerBlock T).Describes D e ∧ D.state = .ofWord ω (towerWord T) ∧
        D.glued = Finset.univ ∧ D.IsStrandTower := by
  induction T with
  | nil =>
    refine ⟨.single θ (.ofWord ω []), fun _ => 0, ?_, rfl, ?_, .single _⟩
    · have := RawBlock.describes_single (θ := θ) (.ofWord ω [])
      rwa [KLRWObject.toList_ofWord] at this
    · have hn : (KLRWStructure.ofWord ω (towerWord ([] : List (RawStrandStep S V)))).numStrands =
        1 := KLRWStructure.numStrands_ofWord ω []
      exact (Finset.univ_eq_empty_iff.2 ⟨fun k => by have := k.isLt; omega⟩).symm
  | cons s T ih =>
    obtain ⟨hs, hT⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨D, e, hB, hD, hG, hTower⟩ := ih hT
    obtain ⟨E, t, hE, hst, hGE, ⟨step⟩⟩ := RawStrandStep.exists_strandStep hB hD hG hs
    exact ⟨E, t, hE, hst, hGE, hTower.step step⟩

end KLRW.Certificate
