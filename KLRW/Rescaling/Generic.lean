/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BaseChange
public import Mathlib.RingTheory.Localization.Basic

/-! # The universal invertible parameters

The parameters of the KLRW algebra whose values are units have a universal case. Over a
commutative ring `S`, it is the ring `UnitParamRing S Γ` of Laurent polynomials in one variable for
each value `r i`, `t d` and `u i`, with the parameters `univUnitParams S Γ` whose values are the
variables. All parameters over a commutative ring `T` whose values are units are the image of
`univUnitParams S Γ` under exactly one homomorphism `UnitParamRing S Γ →+* T` that extends a given
`f : S →+* T`. This is the sense in which `univUnitParams S Γ` are the *generic* parameters.

A rescaling of the generators can be mapped along a ring homomorphism (`KLRWRescaling.map` in
`KLRW/Rescaling/Basic.lean`), and this commutes with base change (`KLRW/Rescaling/Algebra.lean`,
`KLRW/Rescaling/Category.lean`). So a rescaling over `UnitParamRing S Γ` specializes to every case
of unit parameters: see `KLRW/Certificate/ResolutionGeneric.lean`.

## Main definitions

* `KLRW.UnitParamRing S Γ`: the ring of Laurent polynomials.
* `KLRW.univUnitParams S Γ`: the universal invertible parameters.

## Main statements

* `KLRW.existsUnique_algHom_univUnitParams`, `KLRW.existsUnique_ringHom_univUnitParams`: the
  universal property, for an `S`-algebra `T` and for a homomorphism `f : S →+* T`.

## Implementation notes

The ring is the localization of the polynomial ring of `univParams S Γ` at the submonoid that the
variables generate. Mathlib has no type of its own for Laurent polynomials in several variables;
they are also the monoid algebra of `ParamIndex Γ →₀ ℤ`. The localization reuses `univParams` and
the universal property of the polynomial ring, and needs no finiteness of the graph.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} {Γ : SimpleGraph V} {S T : Type*} [CommRing S] [CommRing T]

/-! ## The universal parameters -/

/-- The ring of Laurent polynomials over `S` in one variable for each value `r i`, `t d`, `u i` of
the parameters of a KLRW algebra: the polynomial ring with the variables inverted. -/
abbrev UnitParamRing {V : Type*} (S : Type*) [CommRing S] (Γ : SimpleGraph V) : Type _ :=
  Localization (Submonoid.closure
    (Set.range (MvPolynomial.X : ParamIndex Γ → MvPolynomial (ParamIndex Γ) S)))

/-- The universal invertible parameters: their values are the variables of the ring
`UnitParamRing S Γ` of Laurent polynomials. -/
noncomputable def univUnitParams {V : Type*} (S : Type*) [CommRing S] (Γ : SimpleGraph V) :
    KLRWParams (UnitParamRing S Γ) Γ :=
  (univParams S Γ).map (algebraMap _ _)

/-- Every variable is a unit in the ring of Laurent polynomials. -/
lemma isUnit_algebraMap_X (x : ParamIndex Γ) :
    IsUnit (algebraMap (MvPolynomial (ParamIndex Γ) S) (UnitParamRing S Γ) (.X x)) :=
  IsLocalization.map_units (UnitParamRing S Γ)
    (⟨.X x, Submonoid.subset_closure ⟨x, rfl⟩⟩ : Submonoid.closure (Set.range MvPolynomial.X))

lemma isUnit_univUnitParams_r (i : V) : IsUnit ((univUnitParams S Γ).r i) :=
  isUnit_algebraMap_X (.r i)

lemma isUnit_univUnitParams_t (d : Γ.Dart) : IsUnit ((univUnitParams S Γ).t d) :=
  isUnit_algebraMap_X (.t d)

lemma isUnit_univUnitParams_u (i : V) : IsUnit ((univUnitParams S Γ).u i) :=
  isUnit_algebraMap_X (.u i)

/-- Two homomorphisms of `S`-algebras from the ring of Laurent polynomials agree if they agree on
the universal invertible parameters. -/
lemma UnitParamRing.algHom_ext [Algebra S T] {φ ψ : UnitParamRing S Γ →ₐ[S] T}
    (h : (univUnitParams S Γ).map (φ : UnitParamRing S Γ →+* T) =
      (univUnitParams S Γ).map (ψ : UnitParamRing S Γ →+* T)) : φ = ψ := by
  refine Localization.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_)
  cases x with
  | r i => exact congrArg (·.r i) h
  | t d => exact congrArg (·.t d) h
  | u i => exact congrArg (·.u i) h

/-- **The universal property of the universal invertible parameters.** For parameters `θ` over a
commutative `S`-algebra `T` whose values are units, there is exactly one homomorphism of
`S`-algebras from the ring of Laurent polynomials to `T` that maps the universal invertible
parameters to `θ`. -/
theorem existsUnique_algHom_univUnitParams [Algebra S T] {θ : KLRWParams T Γ}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃! φ : UnitParamRing S Γ →ₐ[S] T,
      (univUnitParams S Γ).map (φ : UnitParamRing S Γ →+* T) = θ := by
  let g : MvPolynomial (ParamIndex Γ) S →ₐ[S] T := MvPolynomial.aeval (ParamIndex.eval θ)
  have hg : Submonoid.closure (Set.range MvPolynomial.X) ≤ (IsUnit.submonoid T).comap g := by
    rw [Submonoid.closure_le]
    rintro _ ⟨x, rfl⟩
    cases x <;> simp [g, IsUnit.mem_submonoid_iff, ParamIndex.eval, hr, ht, hu]
  refine existsUnique_of_exists_of_unique
    ⟨IsLocalization.liftAlgHom (f := g) fun y => hg y.2, ?_⟩
    fun φ ψ hφ hψ => UnitParamRing.algHom_ext (hφ.trans hψ.symm)
  ext <;> exact (IsLocalization.lift_eq _ _).trans (MvPolynomial.aeval_X _ _)

/-- **The universal property, for a homomorphism of rings.** For `f : S →+* T` and parameters `θ`
over `T` whose values are units, there is exactly one ring homomorphism from the ring of Laurent
polynomials to `T` that extends `f` and maps the universal invertible parameters to `θ`. -/
theorem existsUnique_ringHom_univUnitParams (f : S →+* T) {θ : KLRWParams T Γ}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃! φ : UnitParamRing S Γ →+* T,
      φ.comp (algebraMap S (UnitParamRing S Γ)) = f ∧ (univUnitParams S Γ).map φ = θ := by
  let := f.toAlgebra
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_algHom_univUnitParams (S := S) hr ht hu
  refine ⟨φ, ⟨φ.comp_algebraMap, hφ⟩, fun ψ hψ => ?_⟩
  exact congrArg (fun χ : UnitParamRing S Γ →ₐ[S] T => (χ : UnitParamRing S Γ →+* T))
    (huniq { ψ with commutes' := RingHom.congr_fun hψ.1 } hψ.2)

/-- The ring of Laurent polynomials over a nontrivial ring is nontrivial: it specializes to `S`,
with all parameters `1`. -/
lemma UnitParamRing.nontrivial [Nontrivial S] : Nontrivial (UnitParamRing S Γ) :=
  let ⟨φ, _⟩ := existsUnique_ringHom_univUnitParams (RingHom.id S) (θ := KLRWParams.one S Γ)
    (fun _ => isUnit_one) (fun _ => isUnit_one) (fun _ => isUnit_one)
  φ.domain_nontrivial

end KLRW
