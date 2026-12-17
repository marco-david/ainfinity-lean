/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import KLRW.Grading.WeightedFreeAlgebra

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

The decomposition is detected by the *coaction*
`FreeAlgebra.quotientCoaction deg r hr : (ringConGen r).Quotient →ₐ[R] AddMonoidAlgebra _ M`,
which sends the class of a homogeneous element `a` of degree `n` to `single n a`. It descends
from the algebra map `FreeAlgebra.weightedCoaction deg r` on the free algebra because related
elements have the same image. The coaction shows that the sum of the components is direct
(`DirectSum.IsInternal`), and its coefficients compute the homogeneous components
(`FreeAlgebra.coe_decompose_quotientGrading_apply`).
-/

@[expose] public section

noncomputable section

namespace FreeAlgebra

open AddMonoidAlgebra DirectSum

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

variable (deg r)

/-- The coaction of `M` on the free algebra, with values in the monoid algebra over the
quotient: it sends a generator `x` to `single (deg x) x`, hence a homogeneous element `a` of
degree `n` to `single n a`. -/
def weightedCoaction : FreeAlgebra R X →ₐ[R] AddMonoidAlgebra (ringConGen r).Quotient M :=
  lift R fun x => single (deg x) ((ringConGen r).mk' (ι R x))

variable {deg r}

lemma weightedCoaction_prod_map_ι (l : List X) :
    weightedCoaction deg r (l.map (ι R)).prod =
      single (l.map deg).sum ((ringConGen r).mk' (l.map (ι R)).prod) := by
  induction l with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih]
    simp [weightedCoaction]

/-- The coaction sends a homogeneous element `a` of degree `n` to `single n a`. -/
lemma weightedCoaction_of_mem {n : M} {a : FreeAlgebra R X}
    (ha : a ∈ weightedHomogeneousSubmodule R deg n) :
    weightedCoaction deg r a = single n ((ringConGen r).mk' a) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl, rfl⟩ := ha
    exact weightedCoaction_prod_map_ι l
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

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

variable (hr : ∀ x y, r x y → IsHomogeneousRelPair deg (ringConGen r) x y)
include hr

/-- Related elements have the same image under the coaction. -/
lemma weightedCoaction_eq_of_rel {x y : FreeAlgebra R X} (h : r x y) :
    weightedCoaction deg r x = weightedCoaction deg r y := by
  have hxy : (ringConGen r).mk' x = (ringConGen r).mk' y :=
    (RingCon.eq _).2 (RingConGen.Rel.of x y h)
  obtain ⟨m, n, hx, hy, rfl | h0⟩ := hr x y h
  · rw [weightedCoaction_of_mem hx, weightedCoaction_of_mem hy, hxy]
  · rw [weightedCoaction_of_mem hx, weightedCoaction_of_mem hy, ← hxy, h0, single_zero,
      single_zero]

variable (deg r) in
/-- The coaction of `M` on the quotient of the free algebra by the relations `r`, with values in
the monoid algebra over the quotient: it sends a homogeneous element `q` of degree `n` to
`single n q` (`FreeAlgebra.quotientCoaction_of_mem`). -/
def quotientCoaction :
    (ringConGen r).Quotient →ₐ[R] AddMonoidAlgebra (ringConGen r).Quotient M :=
  (ringConGen r).liftₐ (weightedCoaction deg r)
    (RingCon.ringConGen_le.2 fun _ _ h => weightedCoaction_eq_of_rel hr h)

@[simp]
lemma quotientCoaction_coe (a : FreeAlgebra R X) :
    quotientCoaction deg r hr (a : (ringConGen r).Quotient) = weightedCoaction deg r a :=
  rfl

/-- The coaction sends a homogeneous element `q` of degree `n` to `single n q`. -/
lemma quotientCoaction_of_mem {n : M} {q : (ringConGen r).Quotient}
    (hq : q ∈ quotientGrading deg r n) : quotientCoaction deg r hr q = single n q := by
  obtain ⟨a, ha, rfl⟩ := mem_quotientGrading_iff.1 hq
  exact weightedCoaction_of_mem ha

variable [DecidableEq M]

/-- The coefficient of degree `m` of the coaction applied to a sum of homogeneous elements is the
summand of degree `m`. -/
lemma coeff_quotientCoaction_coeAddMonoidHom (f : ⨁ i, quotientGrading deg r i)
    (m : M) :
    (quotientCoaction deg r hr (DirectSum.coeAddMonoidHom (quotientGrading deg r) f)).coeff m =
      f m := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of, quotientCoaction_of_mem hr x.2, DirectSum.coe_of_apply]
    split_ifs <;> simp [*]
  | add f g hf hg => simp [hf, hg]

omit hr in
/-- Every element of the quotient is a sum of homogeneous elements. -/
lemma mk'_mem_mrange_coeAddMonoidHom (a : FreeAlgebra R X) :
    (ringConGen r).mk' a ∈
      AddMonoidHom.mrange (DirectSum.coeAddMonoidHom (quotientGrading deg r)) := by
  refine Submodule.iSup_induction (weightedHomogeneousSubmodule R deg)
    (motive := fun a => (ringConGen r).mk' a ∈ _) (mem_iSup_weightedHomogeneousSubmodule a)
    (fun n a ha => ?_) (by simp) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
  exact ⟨DirectSum.of _ n ⟨_, mk'_mem_quotientGrading ha⟩, DirectSum.coeAddMonoidHom_of ..⟩

/-- The quotient is the internal direct sum of its components. -/
theorem isInternal_quotientGrading : DirectSum.IsInternal (quotientGrading deg r) := by
  refine ⟨fun f g h => DFinsupp.ext fun m => Subtype.ext ?_, fun q => ?_⟩
  · rw [← coeff_quotientCoaction_coeAddMonoidHom hr, h,
      coeff_quotientCoaction_coeAddMonoidHom hr]
  · obtain ⟨a, rfl⟩ := (ringConGen r).mk'_surjective q
    exact mk'_mem_mrange_coeAddMonoidHom a

variable (deg r) in
/-- The quotient of the free algebra by relations `r` between homogeneous elements is graded by
the images of the homogeneous elements. The hypothesis `hr` asks that related elements be
homogeneous, of the same degree unless they vanish in the quotient. -/
abbrev quotientGradedAlgebra : GradedAlgebra (quotientGrading deg r) where
  __ := quotientGrading.gradedMonoid
  __ := (isInternal_quotientGrading hr).chooseDecomposition

/-- The homogeneous components of an element of the quotient are the coefficients of its image
under the coaction. -/
theorem coe_decompose_quotientGrading_apply [DirectSum.Decomposition (quotientGrading deg r)]
    (q : (ringConGen r).Quotient) (m : M) :
    (DirectSum.decompose (quotientGrading deg r) q m : (ringConGen r).Quotient) =
      (quotientCoaction deg r hr q).coeff m := by
  rw [← coeff_quotientCoaction_coeAddMonoidHom hr]
  exact congr((quotientCoaction deg r hr
    $(((DirectSum.decompose (quotientGrading deg r)).symm_apply_apply q))).coeff m)

end FreeAlgebra
