/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.CupComplex
public import KLRW.Deformation.Polynomial

/-! # Deformations of a resolution of the cup module around a point with unit coordinates

Let `θ` be parameters in a polynomial ring `k[x_i]`, and let `θ₀` be their value at `x = 0`. For
example `θ = θ₀ + x`, with one variable for every parameter. Let `T` be a graded complex over the
KLRW algebra with the parameters `θ₀` whose summands are the full objects `X_a`, and which resolves
the cup module of a state (`KLRW/Deformation/CupComplex.lean`).

A *deformation* of the differential `D₀` of `T` is a matrix `D` with entries in
`e_{X_b} A e_{X_a}`, where `A` is the KLRW algebra with the parameters `θ`, that is homogeneous of
the same degrees as `D₀` and has the value `D₀` at `x = 0`. This file shows, for every `N`:

* there is a deformation with `D * D = 0` modulo the `N`-th power of the ideal of the variables;
* two deformations with square zero are conjugate by some `1 + H`, with `H = 0` at `x = 0`, modulo
  the `N`-th power of the ideal of the variables.

So around such a point the differential extends in all directions of the parameters, in essentially
one way. The statements are formal in the variables: nothing is said about points far from `θ₀`,
and the uniqueness is for differentials with the same value at `θ₀`. The hypothesis on the shifts,
that no summand of degree `1` (for the uniqueness) or `2` (for the existence) has the same shift as
the summand of degree `0`, holds for linear resolutions.

At the point where all parameters are zero the hypothesis of exactness fails.

## Main statements

* `KLRW.exists_deformation_dMatrix`: the existence to every order.
* `KLRW.exists_gauge_dMatrix`: the uniqueness up to conjugation to every order.
-/

public section

namespace KLRW

open MvPolynomial KLRWAlg CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {k σ : Type*} [CommRing k]
variable {θ : KLRWParams (MvPolynomial σ k) Γ}
variable {T : IdempotentSumComplex (KLRWCat (θ.map constantCoeff) P)} {a₀ : T.ι} {s : T.ι → ℤ}

omit [DecidableRel Γ.Adj] in
/-- The idempotents of the objects specialize to the idempotents of a complex whose summands are
full objects. -/
lemma baseChange_idemMorph_eq_idem (hid : ∀ a, T.idem a = 𝟙 _) :
    (fun a => baseChange constantCoeff θ (idemMorph θ (T.obj a).toKLRWObject)) =
      fun a => (T.idem a).val :=
  funext fun a => by rw [baseChange_idemMorph, hid]; rfl

variable (hL : IsCupModuleInDegreeZero (θ.map constantCoeff) (T.obj a₀).toKLRWObject)
  (h₀ : ∀ a, T.deg a = 0 ↔ a = a₀) (hid : ∀ a, T.idem a = 𝟙 _)
  (hex : ∀ Y : KLRWObject P, IsExactAt T Y) (hT : IsGradedComplex T s)

include hL h₀ hid hex hT

/-- **The existence of a deformation to every order.** Let `T` be a graded resolution of the cup
module of a state, with full objects as summands, over the value of the parameters `θ` at `x = 0`.
If no summand of degree `2` has the same shift as the summand of degree `0`, then for every `N` the
differential of `T` extends to a graded matrix `D` over the parameters `θ` whose square lies in the
`N`-th power of the ideal of the variables. -/
theorem exists_deformation_dMatrix (hs : ∀ a, T.deg a = 2 → s a ≠ s a₀) (N : ℕ) :
    ∃ D ∈ gradedEnd (grading θ P) (fun a => idemMorph θ (T.obj a).toKLRWObject) T.deg s 1,
      D.map (baseChange constantCoeff θ) = dMatrix T ∧
      ∀ b a, (D * D) b a ∈
        idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  refine exists_mul_self_mem_of_isUnobstructed (fun a => isIdempotentElem_idemMorph _)
    (fun a => idemMorph_mem_grading θ _) ?_ (dMatrix_mul_dMatrix T) ?_ N
  · rw [baseChange_idemMorph_eq_idem hid]
    exact hT.dMatrix_mem_gradedEnd
  · rw [baseChange_idemMorph_eq_idem hid]
    exact isUnobstructed_dMatrix hL h₀ (hid a₀) hex hT hs

/-- **The uniqueness of a deformation up to conjugation, to every order.** Let `T` be a graded
resolution of the cup module of a state, with full objects as summands, over the value of the
parameters `θ` at `x = 0`. If no summand of degree `1` has the same shift as the summand of degree
`0`, then two graded differentials `D` and `D'` over the parameters `θ` that extend the differential
of `T` are conjugate to every order: for every `N` there is a graded endomorphism `H` with value `0`
at `x = 0` such that `D' * (1 + H) - (1 + H) * D` lies in the `N`-th power of the ideal of the
variables. -/
theorem exists_gauge_dMatrix [DecidableEq T.ι] (hs : ∀ a, T.deg a = 1 → s a ≠ s a₀)
    {D D' : Matrix T.ι T.ι (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (grading θ P) (fun a => idemMorph θ (T.obj a).toKLRWObject) T.deg s 1)
    (hD' : D' ∈ gradedEnd (grading θ P) (fun a => idemMorph θ (T.obj a).toKLRWObject) T.deg s 1)
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (hD₀ : D.map (baseChange constantCoeff θ) = dMatrix T)
    (hD₀' : D'.map (baseChange constantCoeff θ) = dMatrix T) (N : ℕ) :
    ∃ H ∈ gradedEnd (grading θ P) (fun a => idemMorph θ (T.obj a).toKLRWObject) T.deg s 0,
      H.map (baseChange constantCoeff θ) = 0 ∧
      ∀ b a, (D' * (1 + H) - (1 + H) * D) b a ∈
        idealOfVars σ k ^ N • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  refine exists_gauge_of_isRigid (fun a => isIdempotentElem_idemMorph _)
    (fun a => idemMorph_mem_grading θ _) hD hD' hDD hDD' (hD₀'.trans hD₀.symm) ?_ N
  rw [hD₀, baseChange_idemMorph_eq_idem hid]
  exact isRigid_dMatrix hL h₀ (hid a₀) hex hT hs

end KLRW
