/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Rescaling.Algebra
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # The rescaling equivalence of KLRW categories

The rescaling of the KLRW algebra (`KLRW/Rescaling/Algebra.lean`) fixes the idempotents, so it
gives a functor between the KLRW categories with the parameters `θ` and `θ'`, the identity on
objects. If the scalars are units, it is an equivalence of categories, with inverse the rescaling
by the inverse scalars.

## Main definitions

* `KLRW.KLRWCat.rescale hρ : KLRWCat θ P ⥤ KLRWCat θ' P`: the rescaling functor, `S`-linear and
  the identity on objects, for `hρ : ρ.IsCompatible θ θ'`.
* `KLRW.KLRWCat.rescaleEquiv hρ hinv : KLRWCat θ P ≌ KLRWCat θ' P`: the rescaling equivalence,
  for `hinv : ρ.IsInverse ρ'`.

## Main statements

* `KLRW.KLRWCat.baseChange_comp_rescale_comp_baseChange`: rescaling commutes with base change, as
  functors.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
  {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S] {θ θ' : KLRWParams S Γ}
  {ρ : KLRWRescaling S Γ}

namespace KLRWCat

variable (hρ : ρ.IsCompatible θ θ')

/-- The rescaling functor `KLRWCat θ P ⥤ KLRWCat θ' P`: the identity on objects, and the
rescaling `KLRWRescaling.algHom ρ hρ` of the KLRW algebra on morphisms. -/
noncomputable def rescale : KLRWCat θ P ⥤ KLRWCat θ' P where
  obj X := ⟨X.toKLRWObject⟩
  map g := ⟨ρ.algHom hρ g.val, KLRWRescaling.algHom_mem_klrwHom hρ g.property⟩
  map_id X := hom_ext (KLRWRescaling.algHom_idemMorph hρ X.toKLRWObject)
  map_comp g h := hom_ext (map_mul _ h.val g.val)

@[simp] lemma rescale_obj_toKLRWObject (X : KLRWCat θ P) :
    ((rescale hρ).obj X).toKLRWObject = X.toKLRWObject :=
  rfl

@[simp] lemma rescale_map_val {X Y : KLRWCat θ P} (g : X ⟶ Y) :
    ((rescale hρ).map g).val = ρ.algHom hρ g.val :=
  rfl

/-- The rescaling functor is additive. -/
instance : (rescale (P := P) hρ).Additive where
  map_add {_ _ g h} := hom_ext (map_add _ g.val h.val)

/-- The rescaling functor is `S`-linear. -/
instance : (rescale (P := P) hρ).Linear S where
  map_smul g c := hom_ext (map_smul (ρ.algHom hρ) c g.val)

/-- **Rescaling commutes with base change**, as functors of KLRW categories: base change along `f`,
rescaling by `ρ` and base change along `φ` compose to base change along `φ.comp f` and rescaling by
the image of `ρ`. All these functors are the identity on objects, so this is an equality. -/
theorem baseChange_comp_rescale_comp_baseChange {T U : Type*} [CommRing T] [CommRing U]
    (f : S →+* T) (φ : T →+* U) {θ : KLRWParams S Γ} {θ' : KLRWParams T Γ} {ρ : KLRWRescaling T Γ}
    (hρ : ρ.IsCompatible (θ.map f) θ') :
    (baseChange (P := P) f θ ⋙ rescale hρ) ⋙ baseChange φ θ' =
      baseChange (φ.comp f) θ ⋙ rescale (hρ.map_comp φ) :=
  Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq <| hom_ext <|
    (ρ.baseChange_algHom φ hρ _).trans <|
      congrArg ((ρ.map φ).algHom (hρ.map φ)) (KLRWAlg.baseChange_comp f θ φ g.val).symm

variable {ρ' : KLRWRescaling S Γ} (hinv : ρ.IsInverse ρ')

/-- Rescaling by `ρ`, then by an inverse `ρ'`, is the identity on morphisms. -/
@[simp] lemma rescale_map_rescale_map {X Y : KLRWCat θ P} (g : X ⟶ Y) :
    (rescale (hρ.symm hinv)).map ((rescale hρ).map g) = g :=
  hom_ext (KLRWRescaling.algHom_algHom hρ hinv g.val)

/-- Rescaling by `ρ`, then by an inverse `ρ'`, is isomorphic to the identity functor (each
component is an identity). -/
noncomputable def rescaleCompRescaleIso : rescale hρ ⋙ rescale (hρ.symm hinv) ≅ 𝟭 (KLRWCat θ P) :=
  NatIso.ofComponents (fun X => Iso.refl _) fun g => hom_ext <| by
    rw [comp_val, comp_val, Functor.comp_map, rescale_map_rescale_map hρ hinv]
    exact (idemMorph_mul_of_mem _ g.property).trans (mul_idemMorph_of_mem _ g.property).symm

/-- The rescaling equivalence `KLRWCat θ P ≌ KLRWCat θ' P`, for a rescaling `ρ` compatible with
`θ` and `θ'` whose scalars have inverses `ρ'`. Its inverse is the rescaling by `ρ'`; both are the
identity on objects. -/
noncomputable def rescaleEquiv : KLRWCat θ P ≌ KLRWCat θ' P :=
  .mk (rescale hρ) (rescale (hρ.symm hinv)) (rescaleCompRescaleIso hρ hinv).symm
    (rescaleCompRescaleIso (hρ.symm hinv) hinv.symm)

@[simp] lemma rescaleEquiv_functor : (rescaleEquiv hρ hinv).functor = rescale (P := P) hρ :=
  rfl

@[simp] lemma rescaleEquiv_inverse :
    (rescaleEquiv hρ hinv).inverse = rescale (P := P) (hρ.symm hinv) :=
  rfl

include hinv in
/-- The rescaling functor is full, since it is an equivalence. -/
lemma full_rescale : (rescale (P := P) hρ).Full :=
  (rescaleEquiv hρ hinv).full_functor

include hinv in
/-- The rescaling functor is faithful, since it is an equivalence. -/
lemma faithful_rescale : (rescale (P := P) hρ).Faithful :=
  (rescaleEquiv hρ hinv).faithful_functor

end KLRWCat

end KLRW
