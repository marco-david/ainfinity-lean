/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule

/-! # Renaming the summands of a complex

Two complexes of idempotent summands have the same complex of projective left modules, up to the
names of the summands, if a bijection between the summands respects the degrees, the idempotents and
the components. This file compares their tuples and their differentials. Equality of the objects is
not needed, since the left modules only depend on the idempotents in the algebra.
-/

public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T T' : IdempotentSumComplex (KLRWCat θ P)} (e : T.ι ≃ T'.ι)

/-- The differential after a renaming of the summands. -/
lemma leftD_comp_equiv (hd : ∀ a b, leftComponent T' (e a) (e b) = leftComponent T a b)
    (w : T'.ι → KLRWAlg θ P) : leftD T (w ∘ e) = leftD T' w ∘ e := by
  funext b
  simp only [leftD_apply, Function.comp_apply, ← hd]
  exact e.sum_comp fun a => w a * leftComponent T' a (e b)

/-- The tuples of degree `m` after a renaming of the summands. -/
lemma comp_equiv_mem_leftModule_iff (hdeg : ∀ a, T'.deg (e a) = T.deg a)
    (hidem : ∀ a, leftIdem T' (e a) = leftIdem T a) {w : T'.ι → KLRWAlg θ P} {m : ℕ} :
    w ∘ e ∈ leftModule T m ↔ w ∈ leftModule T' m := by
  simp only [mem_leftModule_iff, Function.comp_apply, ← hidem, ← hdeg]
  exact and_congr (e.forall_congr_right (q := fun a => w a * leftIdem T' a = w a))
    (e.forall_congr_right (q := fun a => T'.deg a ≠ m → w a = 0))

end KLRW
