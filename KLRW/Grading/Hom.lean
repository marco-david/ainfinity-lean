/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Basic

/-! # The `q`-grading and the morphisms of the KLRW category

The spaces of morphisms `klrwHom θ X Y` of the KLRW category are homogeneous for the `q`-grading
of the KLRW algebra: the homogeneous components of a morphism from `X` to `Y` are again morphisms
from `X` to `Y`. The reason is that the idempotents have degree `0`, so multiplying by them
commutes with taking homogeneous components.

## Main results

* `KLRW.KLRWAlg.coe_decompose_idemMorph_mul_mul_idemMorph`: the component of degree `n` of
  `e_Y * a * e_X` is `e_Y * aₙ * e_X`.
* `KLRW.KLRWAlg.decompose_mem_klrwHom`: the homogeneous components of a morphism are morphisms.
* `KLRW.KLRWAlg.klrwHom_isHomogeneous`: the same statement, as `Submodule.IsHomogeneous`.
* `KLRW.KLRWAlg.mem_klrwHom_iff_forall_decompose_mem`: an element is a morphism from `X` to `Y`
  if and only if all its homogeneous components are.
* `KLRW.Certificate.idemMorph_mul_mul_idemMorph_mem_grading`: idempotents on both sides do not
  change the degree.
-/

@[expose] public section

namespace KLRW

open DirectSum

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {S : Type*} [CommRing S] {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ)

namespace KLRWAlg

/-- Multiplying by idempotents commutes with taking homogeneous components, because the
idempotents have degree `0`: the component of degree `n` of `e_Y * a * e_X` is
`e_Y * aₙ * e_X`. -/
theorem coe_decompose_idemMorph_mul_mul_idemMorph (X Y : KLRWObject P) (a : KLRWAlg θ P)
    (n : ℤ) :
    (decompose (grading θ P) (idemMorph θ Y * a * idemMorph θ X) n : KLRWAlg θ P) =
      idemMorph θ Y * decompose (grading θ P) a n * idemMorph θ X := by
  rw [coe_decompose_mul_of_right_mem_zero _ (idemMorph_mem_grading θ X),
    coe_decompose_mul_of_left_mem_zero _ (idemMorph_mem_grading θ Y)]

variable {θ}

/-- The homogeneous components of a morphism from `X` to `Y` are morphisms from `X` to `Y`. -/
theorem decompose_mem_klrwHom {X Y : KLRWObject P} {a : KLRWAlg θ P} (ha : a ∈ klrwHom θ X Y)
    (n : ℤ) : (decompose (grading θ P) a n : KLRWAlg θ P) ∈ klrwHom θ X Y := by
  rw [mem_klrwHom_iff] at ha ⊢
  rw [← coe_decompose_idemMorph_mul_mul_idemMorph, ha]

variable (θ)

/-- The space of morphisms from `X` to `Y` is a homogeneous submodule of the KLRW algebra. -/
theorem klrwHom_isHomogeneous (X Y : KLRWObject P) :
    (klrwHom θ X Y).IsHomogeneous (grading θ P) :=
  fun n _ ha => decompose_mem_klrwHom ha n

variable {θ}

/-- An element is a morphism from `X` to `Y` if and only if all its homogeneous components
are. -/
theorem mem_klrwHom_iff_forall_decompose_mem {X Y : KLRWObject P} {a : KLRWAlg θ P} :
    a ∈ klrwHom θ X Y ↔
      ∀ n, (decompose (grading θ P) a n : KLRWAlg θ P) ∈ klrwHom θ X Y :=
  (klrwHom_isHomogeneous θ X Y).mem_iff _

end KLRWAlg

end KLRW

namespace KLRW.Certificate

open KLRWAlg

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- Idempotents on both sides do not change the degree. -/
lemma idemMorph_mul_mul_idemMorph_mem_grading (X Y : KLRWObject P) {x : KLRWAlg θ P} {d : ℤ}
    (hx : x ∈ grading θ P d) : idemMorph θ X * x * idemMorph θ Y ∈ grading θ P d := by
  simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (idemMorph_mem_grading θ X) hx)
    (idemMorph_mem_grading θ Y)

end KLRW.Certificate
