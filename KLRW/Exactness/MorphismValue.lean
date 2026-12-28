/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Flip

/-! # Algebra elements of morphisms, and their reflections

Small facts about the KLRW algebra, its reflection `KLRWAlg.flip` and the KLRW category that the
complexes of left modules use (`KLRW/Exactness/LeftModule.lean`): the element `e_Y x e_X` is a
morphism, a morphism moves the idempotent of its target to that of its source, the algebra elements
of sums and of zero, and the reflections of products and of zero.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- The element `e_Y * x * e_X` is a morphism from `X` to `Y`. -/
lemma idemMorph_mul_mul_idemMorph_mem_klrwHom (X Y : KLRWObject P) (x : KLRWAlg θ P) :
    idemMorph θ Y * x * idemMorph θ X ∈ klrwHom θ X Y :=
  ⟨x, by simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    mul_assoc]⟩

/-- A morphism from `M` to `N` moves the idempotent of `N` to the idempotent of `M`. -/
lemma idemMorph_mul_mul_of_mem {S V : Type*} {numRed : ℕ} [DecidableEq V]
    [Fintype V] {Γ : SimpleGraph V} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
    {M N : KLRWObject P} {D : KLRWAlg θ P} (hD : D ∈ klrwHom θ M N) (f : KLRWAlg θ P) :
    idemMorph θ N * (D * f) = D * (idemMorph θ M * f) := by
  rw [← mul_assoc, idemMorph_mul_of_mem _ hD, ← mul_assoc, mul_idemMorph_of_mem _ hD]

@[deprecated (since := "2026-12-28")]
alias Certificate.idemMorph_mul_mul_of_mem := idemMorph_mul_mul_of_mem

/-- The reflection reverses products. -/
lemma unop_flip_mul (x y : KLRWAlg θ P) :
    (KLRWAlg.flip θ (x * y)).unop = (KLRWAlg.flip θ y).unop * (KLRWAlg.flip θ x).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- The reflection of zero is zero. -/
lemma unop_flip_zero : (KLRWAlg.flip θ (0 : KLRWAlg θ P)).unop = 0 :=
  congrArg MulOpposite.unop (map_zero (KLRWAlg.flip θ))

/-- The algebra element of a finite sum of morphisms is the sum of their algebra elements. -/
lemma KLRWCat.sum_val {ι : Type*} {X Y : KLRWCat θ P} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  Submodule.coe_sum _ _ _

/-- The algebra element of the zero morphism is zero. -/
@[simp]
lemma KLRWCat.zero_val {X Y : KLRWCat θ P} : (0 : X ⟶ Y).val = 0 :=
  rfl

end KLRW
