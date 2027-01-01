/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange
public import KLRW.Exactness.LeftModule
public import KLRW.Placement.Hom
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # The placing functor

A placement `κ` of `P` in `P'` gives an additive functor from the KLRW category of `P` to the one of
`P'`: on states it is `κ.obj`, and on morphisms it is the placing map
(`KLRW/Placement/Hom.lean`). So a complex `T` of formal direct summands of `P` gives the complex
`T.map (κ.functor θ)` of `P'`, the complex `T` next to the fixed strands.

The placing map commutes with the reflection of diagrams in a horizontal line. So the idempotents
and the components of the complex of projective left modules of `T.map (κ.functor θ)` are the placed
ones. It also commutes with the base change of the coefficients.

## Main definitions

* `KLRW.Placement.functor`: the placing functor, which is `S`-linear.

## Main statements

* `KLRW.Placement.hom_unop_flip`: the placing map commutes with the reflection.
* `KLRW.Placement.hom_baseChange`: the placing map commutes with base change.
* `KLRW.Placement.leftIdem_map_functor`, `KLRW.Placement.leftComponent_map_functor`: the matrices of
  a placed complex.
* `KLRW.Placement.leftD_map_functor`, `KLRW.Placement.hom_comp_mem_leftModule`: the placed tuples of
  elements.
-/

@[expose] public section

namespace KLRW.Placement

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n n' n'' : ℕ}
variable {P : KLRWStructure Γ n} {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} (κ : Placement P P')

/-! ## Reflection and base change -/

/-- **The placing map commutes with the reflection** of diagrams in a horizontal line. -/
theorem hom_unop_flip (a : KLRWAlg θ P) :
    κ.hom θ (KLRWAlg.flip θ a).unop = (KLRWAlg.flip θ (κ.hom θ a)).unop := by
  induction a using KLRWAlg.induction_wordMorph with
  | word X ops =>
    rw [KLRWAlg.flip_wordMorph, hom_wordMorph, KLRWAlg.flip_wordMorph, MulOpposite.unop_op,
      MulOpposite.unop_op, hom_wordMorph, obj_strandGenSeqEnd, List.map_reverse]
  | zero => simp only [map_zero, MulOpposite.unop_zero]
  | add x y hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]
  | smul c x hx => simp only [map_smul, MulOpposite.unop_smul, hx]

/-- **The placing map commutes with base change** along a homomorphism of the coefficient rings. -/
theorem hom_baseChange {S' : Type*} [CommRing S'] (φ : S →+* S') (a : KLRWAlg θ P) :
    κ.hom (θ.map φ) (KLRWAlg.baseChange φ θ a) = KLRWAlg.baseChange φ θ (κ.hom θ a) := by
  induction a using KLRWAlg.induction_wordMorph with
  | word X ops => simp only [KLRWAlg.baseChange_wordMorph, hom_wordMorph]
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [KLRWAlg.baseChange_smul, map_smul, hx]

/-! ## The functor -/

variable (θ)

/-- **The placing functor** from the KLRW category of `P` to the one of `P'`: a state `X` is mapped
to `κ.obj X`, and a morphism to the placed morphism. -/
noncomputable def functor : KLRWCat θ P ⥤ KLRWCat θ P' where
  obj X := KLRWCat.of θ (κ.obj X.toKLRWObject)
  map g := ⟨κ.hom θ g.val, κ.hom_mem_klrwHom g.property⟩
  map_id X := KLRWCat.hom_ext (κ.hom_idemMorph θ X.toKLRWObject)
  map_comp g h := KLRWCat.hom_ext (map_mul (κ.hom θ) h.val g.val)

@[simp] lemma functor_obj_toKLRWObject (X : KLRWCat θ P) :
    ((κ.functor θ).obj X).toKLRWObject = κ.obj X.toKLRWObject := rfl

@[simp] lemma functor_map_val {X Y : KLRWCat θ P} (g : X ⟶ Y) :
    ((κ.functor θ).map g).val = κ.hom θ g.val := rfl

/-- The placing functor is additive. -/
instance : (κ.functor θ).Additive where
  map_add {_ _ g h} := KLRWCat.hom_ext (map_add (κ.hom θ) g.val h.val)

/-- The placing functor is linear. -/
instance : (κ.functor θ).Linear S where
  map_smul g c := KLRWCat.hom_ext (map_smul (κ.hom θ) c g.val)

/-- The placing functor of a window inside a window is the composition of the placing functors. -/
lemma comp_functor (κ' : Placement P' P'') :
    (κ'.comp κ).functor θ = κ.functor θ ⋙ κ'.functor θ :=
  Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq <| KLRWCat.hom_ext <| comp_hom θ κ κ' g.val

/-! ## Placed complexes -/

variable {θ} (T : IdempotentSumComplex (KLRWCat θ P))

/-- The idempotents of a placed complex are the placed idempotents. -/
lemma leftIdem_map_functor (a : T.ι) :
    leftIdem (T.map (κ.functor θ)) a = κ.hom θ (leftIdem T a) := (κ.hom_unop_flip _).symm

/-- The components of a placed complex are the placed components. -/
lemma leftComponent_map_functor (a b : T.ι) :
    leftComponent (T.map (κ.functor θ)) a b = κ.hom θ (leftComponent T a b) :=
  (κ.hom_unop_flip _).symm

/-- The differential of a placed tuple is the placed differential. -/
lemma leftD_map_functor (x : T.ι → KLRWAlg θ P) :
    leftD (T.map (κ.functor θ)) (fun a => κ.hom θ (x a)) = fun a => κ.hom θ (leftD T x a) := by
  funext b
  simp only [leftD_apply, leftComponent_map_functor, map_sum, map_mul]

variable {T} in
/-- A placed tuple of degree `m` is a tuple of degree `m` of the placed complex. -/
lemma hom_comp_mem_leftModule {m : ℕ} {x : T.ι → KLRWAlg θ P} (hx : x ∈ leftModule T m) :
    (fun a => κ.hom θ (x a)) ∈ leftModule (T.map (κ.functor θ)) m :=
  ⟨fun a => by rw [leftIdem_map_functor, ← map_mul, mul_leftIdem_of_mem_leftModule hx],
    fun _ ha => (congrArg _ (eq_zero_of_mem_leftModule hx ha)).trans (map_zero _)⟩

end KLRW.Placement
