/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.GradedRing
public import KLRW.ForMathlib.WeightedFreeAlgebra
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Quotients of a weighted free algebra by homogeneous relations

Let `deg : X → M` assign degrees to the generators of `FreeAlgebra R X`, and let `r` be a relation
on the free algebra. This file shows that the quotient `(ringConGen r).Quotient` is graded by `M`,
provided that `r` only relates homogeneous elements, of the same degree unless they vanish in the
quotient.

## Main definitions

* `FreeAlgebra.quotientGrading deg r n`: the image in the quotient of the elements of the free
  algebra that are homogeneous of degree `n`.
* `FreeAlgebra.IsHomogeneousRelPair deg c x y`: `x` and `y` are homogeneous, of the same degree
  unless `x` is zero modulo the congruence `c`.
* `FreeAlgebra.quotientGradedAlgebra deg r hr`: the quotient is a graded algebra with these
  components.

## Implementation notes

The construction follows Mathlib's gradings of the tensor and exterior algebras. The universal
property of the free algebra gives an algebra map `FreeAlgebra.weightedToDirectSum deg r` into
`⨁ n, quotientGrading deg r n`, which sends a generator `x` to its class in degree `deg x`, hence a
homogeneous element of degree `n` to its class in degree `n`. Related elements have the same image,
so the map descends to the quotient (`FreeAlgebra.quotientDecompose deg r hr`), and
`GradedAlgebra.ofAlgHom` turns it into the grading.
-/

@[expose] public section

noncomputable section

namespace FreeAlgebra

open DirectSum

variable {R : Type*} [CommSemiring R] {X : Type*} {M : Type*} [AddMonoid M] (deg : X → M)
  (r : FreeAlgebra R X → FreeAlgebra R X → Prop)

/-- The component of degree `n` of the quotient of the free algebra by the relations `r`: the
image of the elements of the free algebra that are homogeneous of degree `n`. -/
def quotientGrading (n : M) : Submodule R (ringConGen r).Quotient :=
  (weightedHomogeneousSubmodule R deg n).map ((ringConGen r).mkₐ R).toLinearMap

variable {deg r}

/-- An element of the quotient is homogeneous of degree `n` if and only if it is the image of
an element of the free algebra that is homogeneous of degree `n`. -/
lemma mem_quotientGrading_iff {n : M} {q : (ringConGen r).Quotient} :
    q ∈ quotientGrading deg r n ↔
      ∃ a ∈ weightedHomogeneousSubmodule R deg n, (ringConGen r).mk' a = q :=
  Iff.rfl

lemma mk'_mem_quotientGrading {n : M} {a : FreeAlgebra R X}
    (ha : a ∈ weightedHomogeneousSubmodule R deg n) :
    (ringConGen r).mk' a ∈ quotientGrading deg r n :=
  mem_quotientGrading_iff.2 ⟨a, ha, rfl⟩

/-- The components of the quotient contain `1` in degree `0` and are closed under
multiplication. -/
instance quotientGrading.gradedMonoid : SetLike.GradedMonoid (quotientGrading deg r) where
  one_mem := mk'_mem_quotientGrading one_mem_weightedHomogeneousSubmodule
  mul_mem := by
    rintro m n _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact mk'_mem_quotientGrading (mul_mem_weightedHomogeneousSubmodule ha hb)

variable (deg) in
/-- The pair `(x, y)` is a homogeneous relation for the congruence `c`: `x` and `y` are
homogeneous, of the same degree unless `x` is zero modulo `c`. If `r` only relates such pairs, the
quotient by `r` inherits the grading (`FreeAlgebra.quotientGradedAlgebra`). -/
def IsHomogeneousRelPair (c : RingCon (FreeAlgebra R X)) (x y : FreeAlgebra R X) : Prop :=
  ∃ m n, x ∈ weightedHomogeneousSubmodule R deg m ∧ y ∈ weightedHomogeneousSubmodule R deg n ∧
    (m = n ∨ c.mk' x = 0)

/-- Homogeneous elements of the same degree form a homogeneous relation. -/
lemma IsHomogeneousRelPair.of_mem {c : RingCon (FreeAlgebra R X)} {x y : FreeAlgebra R X}
    {m n : M} (hx : x ∈ weightedHomogeneousSubmodule R deg m)
    (hy : y ∈ weightedHomogeneousSubmodule R deg n) (h : m = n) : IsHomogeneousRelPair deg c x y :=
  ⟨m, n, hx, hy, .inl h⟩

/-- Homogeneous elements form a homogeneous relation if the first one is zero modulo `c`. -/
lemma IsHomogeneousRelPair.of_mk'_eq_zero {c : RingCon (FreeAlgebra R X)} {x y : FreeAlgebra R X}
    {m n : M} (hx : x ∈ weightedHomogeneousSubmodule R deg m)
    (hy : y ∈ weightedHomogeneousSubmodule R deg n) (h : c.mk' x = 0) :
    IsHomogeneousRelPair deg c x y :=
  ⟨m, n, hx, hy, .inr h⟩

/-! ## The map into the direct sum of the components -/

section ToDirectSum

variable [DecidableEq M]

variable (deg r) in
/-- The algebra map from the free algebra to the direct sum of the components of the quotient that
sends a generator `x` to its class in degree `deg x`. -/
def weightedToDirectSum : FreeAlgebra R X →ₐ[R] ⨁ n, quotientGrading deg r n :=
  lift R fun x => of (fun n => quotientGrading deg r n) (deg x)
    ⟨(ringConGen r).mk' (ι R x), mk'_mem_quotientGrading (ι_mem_weightedHomogeneousSubmodule x)⟩

lemma weightedToDirectSum_prod_map_ι (l : List X) :
    weightedToDirectSum deg r (l.map (ι R)).prod =
      of (fun n => quotientGrading deg r n) (l.map deg).sum ⟨(ringConGen r).mk' (l.map (ι R)).prod,
        mk'_mem_quotientGrading (prod_map_ι_mem_weightedHomogeneousSubmodule l)⟩ := by
  induction l with
  | nil => exact map_one _
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    rw [weightedToDirectSum, lift_ι_apply, of_mul_of]
    exact of_eq_of_coe_eq (map_mul (ringConGen r).mk' _ _).symm (.inl rfl)

/-- The map into the direct sum sends a homogeneous element of degree `n` to its class in degree
`n`. -/
lemma weightedToDirectSum_of_mem {n : M} {a : FreeAlgebra R X}
    (ha : a ∈ weightedHomogeneousSubmodule R deg n) :
    weightedToDirectSum deg r a =
      of (fun n => quotientGrading deg r n) n ⟨_, mk'_mem_quotientGrading ha⟩ := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl, rfl⟩ := ha
    exact weightedToDirectSum_prod_map_ι l
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add a b _ _ ha hb => rw [map_add, ha, hb, ← map_add]; rfl
  | smul c a _ ha => rw [_root_.map_smul, ha, ← lof_eq_of R, ← _root_.map_smul]; rfl

end ToDirectSum

/-! ## The grading of the quotient -/

variable (hr : ∀ x y, r x y → IsHomogeneousRelPair deg (ringConGen r) x y)
  [DecidableEq M]
include hr

/-- Related elements have the same image in the direct sum. -/
lemma weightedToDirectSum_eq_of_rel {x y : FreeAlgebra R X} (h : r x y) :
    weightedToDirectSum deg r x = weightedToDirectSum deg r y := by
  obtain ⟨m, n, hx, hy, hmn⟩ := hr x y h
  rw [weightedToDirectSum_of_mem hx, weightedToDirectSum_of_mem hy]
  exact of_eq_of_coe_eq ((RingCon.eq _).2 (RingConGen.Rel.of x y h)) hmn

variable (deg r) in
/-- The decomposition of the quotient of the free algebra by the relations `r` into its homogeneous
components: the algebra map that sends the class of a generator `x` to itself, in degree
`deg x`. -/
def quotientDecompose : (ringConGen r).Quotient →ₐ[R] ⨁ n, quotientGrading deg r n :=
  (ringConGen r).liftₐ (weightedToDirectSum deg r)
    (RingCon.ringConGen_le.2 fun _ _ h => weightedToDirectSum_eq_of_rel hr h)

/-- The decomposition sends a homogeneous element of degree `n` to itself, in degree `n`. -/
lemma quotientDecompose_coe (n : M) (q : quotientGrading deg r n) :
    quotientDecompose deg r hr q = of (fun n => quotientGrading deg r n) n q := by
  obtain ⟨_, a, ha, rfl⟩ := q
  exact weightedToDirectSum_of_mem ha

/-- The sum of the components of an element of the quotient is the element. -/
lemma coeAlgHom_comp_quotientDecompose :
    (DirectSum.coeAlgHom (quotientGrading deg r)).comp (quotientDecompose deg r hr) =
      AlgHom.id R (ringConGen r).Quotient := by
  refine RingCon.Quotient.hom_extₐ (FreeAlgebra.hom_ext (funext fun x => ?_))
  change DirectSum.coeAlgHom _ (weightedToDirectSum deg r (ι R x)) = _
  rw [weightedToDirectSum, lift_ι_apply, coeAlgHom_of]
  rfl

variable (deg r) in
/-- The quotient of the free algebra by relations `r` between homogeneous elements is graded by
the images of the homogeneous elements. The hypothesis `hr` asks that related elements be
homogeneous, of the same degree unless they vanish in the quotient. -/
abbrev quotientGradedAlgebra : GradedAlgebra (quotientGrading deg r) :=
  GradedAlgebra.ofAlgHom _ (quotientDecompose deg r hr) (coeAlgHom_comp_quotientDecompose hr)
    (quotientDecompose_coe hr)

/-- The quotient is the internal direct sum of its components. -/
theorem isInternal_quotientGrading : DirectSum.IsInternal (quotientGrading deg r) :=
  letI := quotientGradedAlgebra deg r hr
  Decomposition.isInternal _

omit hr in
/-- The class of a homogeneous element of degree `n` has only a component of degree `n`, whichever
decomposition of the quotient is used. -/
lemma decompose_quotientGrading_mk' [Decomposition (quotientGrading deg r)] {n : M}
    {a : FreeAlgebra R X} (ha : a ∈ weightedHomogeneousSubmodule R deg n) :
    decompose (quotientGrading deg r) ((ringConGen r).mk' a) =
      of (fun n => quotientGrading deg r n) n ⟨_, mk'_mem_quotientGrading ha⟩ :=
  decompose_of_mem _ _

/-- Every decomposition of the quotient into its components is `FreeAlgebra.quotientDecompose`. -/
theorem decompose_quotientGrading_apply [Decomposition (quotientGrading deg r)]
    (q : (ringConGen r).Quotient) :
    decompose (quotientGrading deg r) q = quotientDecompose deg r hr q :=
  (Equiv.eq_symm_apply _).1 (AlgHom.congr_fun (coeAlgHom_comp_quotientDecompose hr) q).symm

end FreeAlgebra
