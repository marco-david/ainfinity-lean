/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Straightening.Interpretation

/-! # The element of a generator

A raw generator `g` does not determine an element of the KLRW algebra by itself, since its diagram
depends on the object at which it is applied. This file defines the element `interpGen θ P g`, the
sum of the diagrams of `g` at all objects, and proves that it acts on raw words as `g` does.

## Main definitions and statements

* `interpGen θ P g`: the element of the generator `g`.
* `interpGen_mul_interp`: a raw word followed by `g` is `interpGen θ P g` times the word, since the
  diagram of `g` at any object other than the end of the word multiplies it to zero.
-/

@[expose] public section

namespace KLRW.Straightening

open KLRWObject

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] [Fintype V]

/-- The element of the KLRW algebra of a raw generator: the sum of its diagrams at all objects,
or `0` if its position is out of range. -/
noncomputable def interpGen (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (g : RawGen) :
    KLRWAlg θ P :=
  ∑ N : KLRWObject P, interpGens θ N [g]

variable {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ)

/-- The diagram of a generator at the object `N` times a raw word: the word followed by the
generator if the word ends at `N`, and zero otherwise. -/
lemma interpGens_singleton_mul_interp (N : KLRWObject P) (g : RawGen) (w : RawWord V numRed) :
    interpGens θ N [g] * w.interp θ P =
      if endState w.src w.gens = N.toList then
        (⟨w.src, g :: w.gens⟩ : RawWord V numRed).interp θ P else 0 := by
  rw [← RawWord.interp_mk_toList, RawWord.interp_mul_interp]
  rfl

/-- A raw word followed by a generator is the product of the generator and the word. -/
theorem interpGen_mul_interp (g : RawGen) (w : RawWord V numRed) :
    interpGen θ P g * w.interp θ P = (⟨w.src, g :: w.gens⟩ : RawWord V numRed).interp θ P := by
  rw [interpGen, Finset.sum_mul]
  simp_rw [interpGens_singleton_mul_interp]
  rcases exists_toList_eq_or_isValid_eq_false (P := P) w.src with ⟨M, hM⟩ | hv
  · cases hops : toOps? P w.gens with
    | none =>
      rw [RawWord.interp_of_toOps?_eq_none θ (w := ⟨w.src, g :: w.gens⟩)
        (toOps?_append_eq_none_iff (l₁ := [g]).2 (.inr hops))]
      simp
    | some ops =>
      rw [← hM, endState_toList M hops, Finset.sum_eq_single (strandGenSeqEnd M ops)]
      · rw [ite_eq_left rfl]
      · exact fun N _ hN => ite_eq_right fun h => hN (toList_injective h).symm
      · exact fun h => absurd (Finset.mem_univ _) h
  · rw [RawWord.interp_of_isValid_eq_false θ (w := ⟨w.src, g :: w.gens⟩) hv]
    simp

end KLRW.Straightening
