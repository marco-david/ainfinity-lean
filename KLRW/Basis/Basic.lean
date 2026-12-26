/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BaseChange
public import KLRW.Basis.Independence
public import KLRW.PolynomialRep.Relations

/-! # The basis theorem for the KLRW algebra

For objects `X`, `Y` of a KLRW structure, the morphisms `klrwHom θ X Y` $= e_Y A e_X$ are a free
module over the coefficient ring, with basis the normal diagrams $y^a ψ_v e_X$: one normal word
`v` for each way of matching the strands of `X` with the strands of `Y` without crossing two red
strands, and a monomial $y^a$ in the dots on the black strands of `Y`. This holds for every
commutative ring and all parameters.

## Main definitions

* `KLRW.polyRepHom θ X Y`: the operator from the polynomial ring of `X` to the polynomial ring of
  `Y` by which an element of the KLRW algebra acts in the polynomial representation.
* `KLRW.normalBasis θ X Y`: the basis of `klrwHom θ X Y` of the normal diagrams.

## Main statements

* `KLRW.linearIndependent_normalMorph_of_isNondegenerate`: over a domain with nondegenerate
  parameters, the normal diagrams are linearly independent, because their operators in the
  polynomial representation are.
* `KLRW.polyRepHom_injOn_klrwHom`: over a domain with nondegenerate parameters, the polynomial
  representation is faithful on the morphisms between two objects.
* `KLRW.linearIndependent_normalMorph`: the normal diagrams are linearly independent, over
  every commutative ring and for all parameters.
* `KLRW.normalBasis_apply`: the elements of `normalBasis` are the normal diagrams.

## Proof

The normal diagrams span by `klrwHom_eq_span_normalMorph` (`KLRW/Basis/Spanning.lean`). Over a
domain with nonzero parameters, their operators in the polynomial representation
(`KLRW/PolynomialRep/Relations.lean`) are linearly independent
(`KLRW/Basis/Independence.lean`). The universal parameters over `ℤ[r, t, u]` are of this kind,
all parameters are specializations of the universal ones, and linear independence of the normal
diagrams is preserved by specialization (`KLRW/Basis/BaseChange.lean`).

The polynomial representation depends on a linear order of the labels. The basis theorem does
not: a finite type has a linear order.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

/-! ## Operators between the polynomial rings of two objects -/

section PolyRepHom

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-- The operator from the polynomial ring of `X` to the polynomial ring of `Y` by which an
element of the KLRW algebra acts in the polynomial representation. -/
noncomputable def polyRepHom (X Y : KLRWObject P) :
    KLRWAlg θ P →ₗ[S]
      MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S where
  toFun x := LinearMap.proj Y ∘ₗ polyRep θ x ∘ₗ
    LinearMap.single S (fun _ => MvPolynomial (Fin P.numStrands) S) X
  map_add' x y := LinearMap.ext fun f => by simp
  map_smul' c x := LinearMap.ext fun f => by simp

@[simp] lemma polyRepHom_apply (X Y : KLRWObject P) (x : KLRWAlg θ P)
    (f : MvPolynomial (Fin P.numStrands) S) :
    polyRepHom θ X Y x f = polyRep θ x (Pi.single X f) Y := rfl

/-- A word from `X` to `Y` acts from the polynomial ring of `X` to that of `Y` by its
operator. -/
lemma polyRepHom_wordMorph {X Y : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : strandGenSeqEnd X ops = Y) :
    polyRepHom θ X Y (wordMorph θ X ops) = wordAction θ X ops := by
  refine LinearMap.ext fun f => ?_
  rw [polyRepHom_apply, polyRep_wordMorph, h, Pi.single_eq_same, Pi.single_eq_same]

lemma polyRepHom_normalMorph {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y) :
    polyRepHom θ X Y (normalMorph θ X i.1 i.2) =
      wordAction θ X (dotsWord i.1 ++ i.2.map .cross) :=
  polyRepHom_wordMorph θ (by rw [strandGenSeqEnd_dotsWord_append]; exact hi.2.2.1)

/-- Over a domain with nondegenerate parameters, the operators of the normal diagrams from `X` to
`Y` are linearly independent. -/
lemma linearIndependent_polyRepHom_normalMorph [IsDomain S] (hθ : θ.IsNondegenerate)
    (X Y : KLRWObject P) :
    LinearIndependent S fun i : normalIndexSet X Y =>
      polyRepHom θ X Y (normalMorph θ X i.1.1 i.1.2) := by
  convert linearIndependent_wordAction_normalIndexSet θ hθ X Y using 1
  exact funext fun i => polyRepHom_normalMorph θ i.2

/-- With a linear order on the labels: over a domain with nondegenerate parameters, the normal
diagrams are linearly independent, because their operators are. -/
lemma linearIndependent_normalMorph_of_linearOrder [IsDomain S] (hθ : θ.IsNondegenerate)
    (X Y : KLRWObject P) :
    LinearIndependent S (fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) :=
  .of_comp (polyRepHom θ X Y) (linearIndependent_polyRepHom_normalMorph θ hθ X Y)

variable {θ} in
/-- With a linear order on the labels: over a domain with nondegenerate parameters, the
polynomial representation is faithful on the morphisms from `X` to `Y`, because the operators of
the normal diagrams, which span the morphisms, are linearly independent. -/
theorem polyRepHom_injOn_klrwHom [IsDomain S] (hθ : θ.IsNondegenerate) (X Y : KLRWObject P) :
    Set.InjOn (polyRepHom θ X Y) (klrwHom θ X Y) := by
  rw [← span_range_normalMorph]
  exact LinearMap.injOn_of_disjoint_ker subset_rfl
    (Submodule.range_ker_disjoint (linearIndependent_polyRepHom_normalMorph θ hθ X Y))

end PolyRepHom

/-- A linear order on a finite type, whose decidable equality is the given one. It is used to
apply the polynomial representation, which needs an order on the labels, to a type of labels that
only has decidable equality. -/
@[reducible] noncomputable def linearOrderOfFintype (V : Type*) [inst : DecidableEq V]
    [Fintype V] : LinearOrder V :=
  { PartialOrder.lift (Fintype.equivFin V) (Fintype.equivFin V).injective with
    le_total := fun a b => le_total (Fintype.equivFin V a) (Fintype.equivFin V b)
    toDecidableLE := fun a b =>
      inferInstanceAs (Decidable (Fintype.equivFin V a ≤ Fintype.equivFin V b))
    toDecidableEq := inst
    toDecidableLT := fun a b =>
      inferInstanceAs (Decidable (Fintype.equivFin V a < Fintype.equivFin V b)) }

/-- The universal parameters are nondegenerate. -/
lemma univParams_isNondegenerate {V : Type*} (Γ : SimpleGraph V) (R : Type*) [CommRing R]
    [Nontrivial R] : (univParams R Γ).IsNondegenerate :=
  ⟨fun _ => X_ne_zero _, fun _ => X_ne_zero _, fun _ => X_ne_zero _⟩

/-! ## The basis theorem -/

section Basis

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

variable {θ} in
/-- Over a domain with nondegenerate parameters, the normal diagrams from `X` to `Y` are linearly
independent. -/
theorem linearIndependent_normalMorph_of_isNondegenerate [IsDomain S] (hθ : θ.IsNondegenerate)
    (X Y : KLRWObject P) :
    LinearIndependent S (fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) :=
  @linearIndependent_normalMorph_of_linearOrder V (linearOrderOfFintype V) _ Γ numRed S _ θ P _
    hθ X Y

/-- **Basis theorem, linear independence.** For every commutative ring and all parameters, the
normal diagrams $y^a ψ_v e_X$ from `X` to `Y` are linearly independent. -/
theorem linearIndependent_normalMorph (X Y : KLRWObject P) :
    LinearIndependent S (fun i : normalIndexSet X Y => normalMorph θ X i.1.1 i.1.2) := by
  obtain ⟨f, rfl⟩ := exists_map_univParams θ
  exact linearIndependent_normalMorph_map f _ X Y
    (linearIndependent_normalMorph_of_isNondegenerate (univParams_isNondegenerate Γ ℤ) X Y)

/-- **Basis theorem.** The basis of the morphisms from `X` to `Y` in the KLRW algebra that
consists of the normal diagrams $y^a ψ_v e_X$: `v` runs over the normal words that take `X` to
`Y` without crossing two red strands, and `a` over the exponents of the dots on the black strands
of `Y`. -/
noncomputable def normalBasis (X Y : KLRWObject P) :
    Module.Basis (normalIndexSet X Y) S (klrwHom θ X Y) :=
  (Module.Basis.span (linearIndependent_normalMorph θ X Y)).map
    (LinearEquiv.ofEq _ _ (span_range_normalMorph θ X Y))

@[simp] lemma normalBasis_apply (X Y : KLRWObject P) (i : normalIndexSet X Y) :
    (normalBasis θ X Y i : KLRWAlg θ P) = normalMorph θ X i.1.1 i.1.2 := by
  simp [normalBasis, Module.Basis.span_apply]

end Basis

end KLRW
