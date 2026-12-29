/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ModuleComplex
public import KLRW.Rescaling.Category

/-! # Rescaling a projective resolution of a cup module

A rescaling of the generators with inverse scalars is an isomorphism between the KLRW algebras with
two different parameters. This file carries a projective resolution of a cup module, given by a
complex of formal direct summands and an augmentation, from one algebra to the other.

`RawCertificate.exists_projectiveResolution_rescale` does this for a complex with one summand of
degree zero, whose idempotent is the identity. Here the summands and the augmentation are arbitrary.
Minimal complexes need this: their part of degree zero can be a sum of proper summands of `A e_X`.

The left modules `leftModule T n` are defined by reflected elements, and the reflection does not
commute with the rescaling (a crossing of strands labeled `i` and `j` becomes one of `j` and `i`).
So the isomorphism that is used is the rescaling between two reflections
(`KLRW.KLRWRescaling.leftRingEquiv`).

## Main statements

* `KLRW.KLRWRescaling.exists_projectiveResolution_map_rescale`: the rescaled complex is a
  projective resolution of the cup module for the new parameters.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type u'} [CommRing S] {θ θ' : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

namespace KLRWRescaling

variable {ρ ρ' : KLRWRescaling S Γ} (hρ : ρ.IsCompatible θ θ') (hinv : ρ.IsInverse ρ')

/-- The rescaling between two reflections, as an isomorphism of rings. -/
noncomputable def leftRingEquiv : KLRWAlg θ P ≃+* KLRWAlg θ' P where
  toFun a := (KLRWAlg.flip θ' (ρ.algHom hρ (KLRWAlg.flip θ a).unop)).unop
  invFun a := (KLRWAlg.flip θ (ρ'.algHom (hρ.symm hinv) (KLRWAlg.flip θ' a).unop)).unop
  left_inv a := by
    beta_reduce
    rw [KLRWAlg.unop_flip_unop_flip, algHom_algHom hρ hinv, KLRWAlg.unop_flip_unop_flip]
  right_inv a := by
    beta_reduce
    rw [KLRWAlg.unop_flip_unop_flip, algHom_algHom (hρ.symm hinv) hinv.symm,
      KLRWAlg.unop_flip_unop_flip]
  map_mul' a b := by simp only [map_mul, MulOpposite.unop_mul]
  map_add' a b := by simp only [map_add, MulOpposite.unop_add]

lemma leftRingEquiv_apply (a : KLRWAlg θ P) : leftRingEquiv hρ hinv a =
    (KLRWAlg.flip θ' (ρ.algHom hρ (KLRWAlg.flip θ a).unop)).unop := rfl

@[simp] lemma leftRingEquiv_idemMorph (X : KLRWObject P) :
    leftRingEquiv hρ hinv (idemMorph θ X) = idemMorph θ' X := by
  rw [leftRingEquiv_apply, KLRWAlg.flip_idemMorph, MulOpposite.unop_op, algHom_idemMorph,
    KLRWAlg.flip_idemMorph, MulOpposite.unop_op]

@[simp] lemma leftRingEquiv_violatedIdem :
    leftRingEquiv hρ hinv (violatedIdem θ P) = violatedIdem θ' P := by
  rw [leftRingEquiv_apply, KLRWAlg.flip_violatedIdem, MulOpposite.unop_op, algHom_violatedIdem,
    KLRWAlg.flip_violatedIdem, MulOpposite.unop_op]

/-- The isomorphism carries the two-sided ideal of the violated idempotent to that ideal. -/
lemma leftRingEquiv_mem_span_violatedIdem_iff {a : KLRWAlg θ P} :
    leftRingEquiv hρ hinv a ∈ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal ↔
      a ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal := by
  simp only [TwoSidedIdeal.mem_asIdeal]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := TwoSidedIdeal.apply_mem_span_image_of_mem_span (leftRingEquiv hρ hinv).symm h
    rwa [Set.image_singleton, RingEquiv.symm_apply_apply, ← leftRingEquiv_violatedIdem hρ hinv,
      RingEquiv.symm_apply_apply] at this
  · have := TwoSidedIdeal.apply_mem_span_image_of_mem_span (leftRingEquiv hρ hinv) h
    rwa [Set.image_singleton, leftRingEquiv_violatedIdem] at this

/-! ### The complex -/

variable {T : IdempotentSumComplex (KLRWCat θ P)}

lemma leftIdem_map_rescale (a : T.ι) :
    leftIdem (T.map (KLRWCat.rescale hρ)) a = leftRingEquiv hρ hinv (leftIdem T a) := by
  rw [leftRingEquiv_apply, leftIdem, leftIdem, KLRWAlg.unop_flip_unop_flip]
  rfl

lemma leftComponent_map_rescale (a b : T.ι) :
    leftComponent (T.map (KLRWCat.rescale hρ)) a b =
      leftRingEquiv hρ hinv (leftComponent T a b) := by
  rw [leftRingEquiv_apply, leftComponent, leftComponent, KLRWAlg.unop_flip_unop_flip]
  rfl

variable {n : ℕ} {x : T.ι → KLRWAlg θ P}

/-- The isomorphism carries the modules of `T` to those of the rescaled complex. -/
lemma comp_mem_leftModule_map_rescale_iff :
    leftRingEquiv hρ hinv ∘ x ∈ leftModule (T.map (KLRWCat.rescale hρ)) n ↔ x ∈ leftModule T n := by
  refine and_congr (forall_congr' fun a => ?_) (forall₂_congr fun a _ => ?_)
  · rw [leftIdem_map_rescale hρ hinv, Function.comp_apply, ← map_mul, EquivLike.apply_eq_iff_eq]
  · exact map_eq_zero_iff _ (leftRingEquiv hρ hinv).injective

/-- The isomorphism carries the differential of `T` to that of the rescaled complex. -/
lemma leftD_map_rescale_comp :
    leftD (T.map (KLRWCat.rescale hρ)) (leftRingEquiv hρ hinv ∘ x) =
      leftRingEquiv hρ hinv ∘ leftD T x := by
  funext b
  refine Eq.trans ?_ (map_sum (leftRingEquiv hρ hinv) _ _).symm
  exact Finset.sum_congr rfl fun a _ => by
    rw [leftComponent_map_rescale hρ hinv, Function.comp_apply, map_mul]

/-- Every tuple over the new algebra is the image of a tuple over the old one. -/
lemma exists_comp_eq (y : T.ι → KLRWAlg θ' P) : ∃ x, leftRingEquiv hρ hinv ∘ x = y :=
  ⟨(leftRingEquiv hρ hinv).symm ∘ y, funext fun a => RingEquiv.apply_symm_apply _ (y a)⟩

/-- A tuple is a boundary of the rescaled complex if and only if it comes from a boundary. -/
lemma exists_leftD_map_rescale_eq_iff :
    (∃ w ∈ leftModule (T.map (KLRWCat.rescale hρ)) n,
        leftD (T.map (KLRWCat.rescale hρ)) w = leftRingEquiv hρ hinv ∘ x) ↔
      ∃ w ∈ leftModule T n, leftD T w = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨w, rfl⟩ := exists_comp_eq hρ hinv w
    rw [leftD_map_rescale_comp hρ hinv] at h
    exact ⟨w, (comp_mem_leftModule_map_rescale_iff hρ hinv).1 hw,
      (leftRingEquiv hρ hinv).injective.comp_left h⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, (comp_mem_leftModule_map_rescale_iff hρ hinv).2 hw, leftD_map_rescale_comp hρ hinv⟩

include hinv in
/-- Exactness in positive degrees is preserved by the rescaling. -/
lemma exists_leftD_map_rescale_eq (h : ∀ x ∈ leftModule T (n + 1), leftD T x = 0 →
    ∃ w ∈ leftModule T (n + 2), leftD T w = x) (y : T.ι → KLRWAlg θ' P)
    (hy : y ∈ leftModule (T.map (KLRWCat.rescale hρ)) (n + 1))
    (hd : leftD (T.map (KLRWCat.rescale hρ)) y = 0) :
    ∃ w ∈ leftModule (T.map (KLRWCat.rescale hρ)) (n + 2),
      leftD (T.map (KLRWCat.rescale hρ)) w = y := by
  obtain ⟨x, rfl⟩ := exists_comp_eq hρ hinv y
  rw [leftD_map_rescale_comp hρ hinv] at hd
  refine (exists_leftD_map_rescale_eq_iff hρ hinv).2
    (h x ((comp_mem_leftModule_map_rescale_iff hρ hinv).1 hy) (funext fun a => ?_))
  exact (map_eq_zero_iff _ (leftRingEquiv hρ hinv).injective).1 (congrFun hd a)

/-! ### The cup module -/

/-- The isomorphism on the quotients by the two-sided ideals of the violated idempotents. -/
noncomputable def leftQuotientEquiv :
    (KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) ≃+
      KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal :=
  QuotientAddGroup.congr _ _ (leftRingEquiv hρ hinv).toAddEquiv <| by
    ext y
    obtain ⟨a, rfl⟩ := (leftRingEquiv hρ hinv).surjective y
    refine ⟨?_, fun h => ⟨a, (leftRingEquiv_mem_span_violatedIdem_iff hρ hinv).1 h, rfl⟩⟩
    rintro ⟨b, hb, h⟩
    exact (leftRingEquiv hρ hinv).injective h ▸
      (leftRingEquiv_mem_span_violatedIdem_iff hρ hinv).2 hb

lemma leftQuotientEquiv_mk (a : KLRWAlg θ P) :
    leftQuotientEquiv hρ hinv (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (leftRingEquiv hρ hinv a) := rfl

lemma leftQuotientEquiv_smul (a : KLRWAlg θ P)
    (z : KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) :
    leftQuotientEquiv hρ hinv (a • z) =
      leftRingEquiv hρ hinv a • leftQuotientEquiv hρ hinv z := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_smul, leftQuotientEquiv_mk, leftQuotientEquiv_mk,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul, map_mul]

/-- The isomorphism of the quotients carries the cup module of `X` to that of `X`. -/
lemma leftQuotientEquiv_mem_span_iff (X : KLRWObject P)
    {z : KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal} :
    leftQuotientEquiv hρ hinv z ∈ Submodule.span (KLRWAlg θ' P)
        {(Submodule.Quotient.mk (idemMorph θ' X) :
          KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)} ↔
      z ∈ Submodule.span (KLRWAlg θ P) {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton,
    (leftRingEquiv hρ hinv).surjective.exists]
  refine exists_congr fun a => ?_
  rw [← leftRingEquiv_idemMorph hρ hinv, ← leftQuotientEquiv_mk, ← leftQuotientEquiv_smul,
    EquivLike.apply_eq_iff_eq]

variable {X : KLRWObject P}

/-- The preimage of a tuple of the rescaled complex. -/
lemma symm_comp_mem_leftModule {y : T.ι → KLRWAlg θ' P}
    (hy : y ∈ leftModule (T.map (KLRWCat.rescale hρ)) n) :
    (leftRingEquiv hρ hinv).symm ∘ y ∈ leftModule T n := by
  obtain ⟨x, rfl⟩ := exists_comp_eq hρ hinv y
  convert! (comp_mem_leftModule_map_rescale_iff hρ hinv).1 hy
  exact funext fun a => RingEquiv.symm_apply_apply _ (x a)

/-- The augmentation of the rescaled complex. -/
noncomputable def rescaleAugmentation (π : leftModule T 0 →ₗ[KLRWAlg θ P]
      Submodule.span (KLRWAlg θ P) {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}) :
    leftModule (T.map (KLRWCat.rescale hρ)) 0 →ₗ[KLRWAlg θ' P]
      Submodule.span (KLRWAlg θ' P) {(Submodule.Quotient.mk (idemMorph θ' X) :
        KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)} where
  toFun y := ⟨leftQuotientEquiv hρ hinv
      (π ⟨(leftRingEquiv hρ hinv).symm ∘ y.1, symm_comp_mem_leftModule hρ hinv y.2⟩).1,
    (leftQuotientEquiv_mem_span_iff hρ hinv X).2 (π _).2⟩
  map_add' y z := Subtype.ext <| by
    have h : (⟨(leftRingEquiv hρ hinv).symm ∘ (y + z).1,
        symm_comp_mem_leftModule hρ hinv (y + z).2⟩ : leftModule T 0) =
        ⟨_, symm_comp_mem_leftModule hρ hinv y.2⟩ + ⟨_, symm_comp_mem_leftModule hρ hinv z.2⟩ :=
      Subtype.ext (funext fun a => map_add (leftRingEquiv hρ hinv).symm (y.1 a) (z.1 a))
    refine (congrArg (fun w => leftQuotientEquiv hρ hinv (π w).1) h).trans ?_
    rw [LinearMap.map_add, Submodule.coe_add, map_add]
    rfl
  map_smul' c y := Subtype.ext <| by
    have h : (⟨(leftRingEquiv hρ hinv).symm ∘ (c • y).1,
        symm_comp_mem_leftModule hρ hinv (c • y).2⟩ : leftModule T 0) =
        (leftRingEquiv hρ hinv).symm c • ⟨_, symm_comp_mem_leftModule hρ hinv y.2⟩ :=
      Subtype.ext (funext fun a => map_mul (leftRingEquiv hρ hinv).symm c (y.1 a))
    refine (congrArg (fun w => leftQuotientEquiv hρ hinv (π w).1) h).trans ?_
    rw [LinearMap.map_smul, Submodule.coe_smul, leftQuotientEquiv_smul,
      RingEquiv.apply_symm_apply]
    rfl

lemma coe_rescaleAugmentation (π : leftModule T 0 →ₗ[KLRWAlg θ P]
      Submodule.span (KLRWAlg θ P) {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})
    (x : leftModule T 0) :
    (rescaleAugmentation hρ hinv π ⟨leftRingEquiv hρ hinv ∘ x.1,
      (comp_mem_leftModule_map_rescale_iff hρ hinv).2 x.2⟩).1 =
        leftQuotientEquiv hρ hinv (π x).1 := by
  refine congrArg (fun y => leftQuotientEquiv hρ hinv (π y).1) (Subtype.ext ?_)
  exact funext fun a => RingEquiv.symm_apply_apply _ (x.1 a)

include hinv in
/-- **Rescaling a projective resolution of a cup module.** Let the complex `T` over the KLRW algebra
with the parameters `θ` be exact in positive degrees, and let `π` be a surjective augmentation to
the cup module of `X` whose kernel is the image of the first differential. Then for a rescaling with
inverse scalars from `θ` to `θ'`, the image of `T` is a projective resolution of the cup module of
`X` over the KLRW algebra with the parameters `θ'`. -/
theorem exists_projectiveResolution_map_rescale
    (h : ∀ n, ∀ x ∈ leftModule T (n + 1), leftD T x = 0 →
      ∃ w ∈ leftModule T (n + 2), leftD T w = x)
    {π : leftModule T 0 →ₗ[KLRWAlg θ P] Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}}
    (hπ : Function.Surjective π) (hker : LinearMap.ker π = LinearMap.range (leftDRestrict T 0)) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ' P) (Submodule.span (KLRWAlg θ' P)
        {(Submodule.Quotient.mk (idemMorph θ' X) :
          KLRWAlg θ' P ⧸ (TwoSidedIdeal.span {violatedIdem θ' P}).asIdeal)})),
      R.complex = leftChainComplex (T.map (KLRWCat.rescale hρ)) := by
  refine ⟨leftProjectiveResolutionOfSurjective _ (rescaleAugmentation hρ hinv π)
    (fun n => exists_leftD_map_rescale_eq hρ hinv (h n)) ?_ ?_, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := (leftQuotientEquiv hρ hinv).surjective z
    obtain ⟨x, hx⟩ := hπ ⟨z, (leftQuotientEquiv_mem_span_iff hρ hinv X).1 hz⟩
    exact ⟨_, Subtype.ext ((coe_rescaleAugmentation hρ hinv π x).trans (by rw [hx]))⟩
  · ext ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := exists_comp_eq hρ hinv y
    have hx := (comp_mem_leftModule_map_rescale_iff hρ hinv).1 hy
    rw [mem_range_leftDRestrict_iff, exists_leftD_map_rescale_eq_iff hρ hinv, LinearMap.mem_ker,
      ← mem_range_leftDRestrict_iff (x := ⟨x, hx⟩), ← hker, LinearMap.mem_ker, Subtype.ext_iff]
    rw [coe_rescaleAugmentation hρ hinv π ⟨x, hx⟩, Submodule.coe_zero, Subtype.ext_iff]
    exact (leftQuotientEquiv hρ hinv).map_eq_zero_iff

end KLRWRescaling

end KLRW
