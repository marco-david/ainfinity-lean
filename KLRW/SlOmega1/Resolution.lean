/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.DegreeZero
public import KLRW.Exactness.KoszulComparison
public import KLRW.SlOmega1.Complex
public import KLRW.SlOmega1.EdgeRelation
public import KLRW.SlOmega1.Violated

/-! # The projective resolution of the cup module for `sl_{n+2}` and `ω₁`, for all `n`

Let `A` be the KLRW algebra of the structure `structureA n` (type `A_{n+1}`, one black strand
for each simple root, red strands labeled by the first and the last fundamental weight), over a
commutative ring `S` and with parameters `t` and `u` that are units. Let `f` be the sum of the
idempotents of the violated objects and `X` the cup object. This file proves, for all `n` at
once and without a certificate, that the complex `cupComplex` of `KLRW/SlOmega1/Complex.lean` is
a projective resolution of the cup module `A e_X / A f A e_X`
(`KLRW.SlOmega1.projectiveResolution`).

The complex of the morphisms from an object `Y` into `cupComplex` is the commutative model of
`KLRW/SlOmega1/Model.lean` (`KLRW.SlOmega1.polyFamily_homD`).

* If `Y` is not the cup object, some edge is reversed in `Y` and some edge is not, and the model
  is contractible (`Model.diff_contraction_add`).
* If `Y` is the cup object, the model retracts onto the Koszul complex of the first `n + 1` edge
  polynomials, which are the variables of the polynomial ring up to an automorphism
  (`KLRW.SlOmega1.edgeAlgEquiv`).
* The objects of the summands of degree one have exactly one reversed edge, so their idempotents
  lie in `A f A`.

## Main statements

* `KLRW.SlOmega1.hasContractingHomotopy_cupComplex`: contractibility at the other objects.
* `KLRW.SlOmega1.hasKoszulComparison_cupComplex`: the comparison with the Koszul complex at the
  cup object.
* `KLRW.SlOmega1.isExactInDegree_zero_cupComplex_of_ne`: exactness in degree zero at the objects
  other than the cup object.
* `KLRW.SlOmega1.cupResolution`, `KLRW.SlOmega1.projectiveResolution`: the projective
  resolution of the cup module, for coefficients `c` with `∑ e, c e * edgePoly θ e = 0` that are
  units, and for the explicit coefficients `edgeCoeff θ`.
* `KLRW.SlOmega1.cupResolution_complex`, `KLRW.SlOmega1.projectiveResolution_complex`: the
  complex of these resolutions is the complex of left modules of `cupComplex`.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial CategoryTheory

variable {n : ℕ} {S : Type*} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1)))
variable (c : Fin (n + 2) → S)

/-! ## The coefficients of the model -/

variable {θ c} in
/-- The relation between the edge polynomials is the hypothesis of the model at every object. -/
lemma sum_C_mul_lowerPoly_mul_raisePoly (hc : ∑ e, C (c e) * edgePoly θ e = 0)
    (Y : KLRWObject (structureA n)) :
    ∑ e, C (c e) * (lowerPoly θ Y e * raisePoly θ Y e) = 0 := by
  simpa only [lowerPoly_mul_raisePoly] using hc

variable {c} in
/-- At an edge that is not reversed, the component of the exterior multiplication is a unit. -/
lemma C_mul_raisePoly_mul_C_inv {f : Fin (n + 2)} (hcf : IsUnit (c f))
    {Y : KLRWObject (structureA n)} (hf : f ∉ reversedEdges Y) :
    C (c f) * raisePoly θ Y f * C (↑hcf.unit⁻¹ : S) = 1 := by
  rw [raisePoly, ite_eq_right hf, mul_one, ← C_mul, hcf.mul_val_inv, C_1]

/-- At the cup object no edge is reversed, so the components of the differential that remove an
edge are the edge polynomials. -/
lemma lowerPoly_cupObject (e : Fin (n + 2)) : lowerPoly θ (cupObject n) e = edgePoly θ e := by
  rw [lowerPoly, reversedEdges_cupObject, ite_eq_right (Finset.notMem_empty e)]

/-! ## The contraction -/

/-- The contraction of the model at the edges `f` and `g`, on the families of morphisms from `Y`
into the summands of the complex. The scalar `u` is the inverse of the coefficient of `f`. -/
noncomputable def cupContraction (Y : KLRWObject (structureA n)) (f : Fin (n + 2)) (u : S)
    (g : Fin (n + 2)) : (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) →ₗ[S]
      (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :=
  onFamilies θ Y
    (Model.contraction (lowerPoly θ Y) (raisePoly θ Y) (fun e => C (c e)) f (C u) g)

lemma polyFamily_cupContraction (Y : KLRWObject (structureA n)) (f : Fin (n + 2)) (u : S)
    (g : Fin (n + 2)) (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    polyFamily θ Y (cupContraction θ c Y f u g z) =
      Model.contraction (lowerPoly θ Y) (raisePoly θ Y) (fun e => C (c e)) f (C u) g
        (polyFamily θ Y z) :=
  polyFamily_onFamilies θ Y
    (fun _ => Model.isTruncated_contraction _ _ _ _ _ _ (Fintype.card_fin _).le) z

variable {c} in
/-- The homotopy identity `D h + h D = 1`, if the edge `g` is reversed in `Y` and `f` is not. -/
lemma sum_cupContraction_comp_cupDiff_add (hc : ∑ e, C (c e) * edgePoly θ e = 0)
    {Y : KLRWObject (structureA n)} {f g : Fin (n + 2)} (hcf : IsUnit (c f))
    (hg : g ∈ reversedEdges Y) (hf : f ∉ reversedEdges Y)
    (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    (fun b => ∑ a, cupContraction θ c Y f ↑hcf.unit⁻¹ g z a ≫ cupDiff θ c a b) +
      cupContraction θ c Y f ↑hcf.unit⁻¹ g (fun b => ∑ a, z a ≫ cupDiff θ c a b) = z := by
  refine polyFamily_injective θ Y ?_
  rw [map_add, polyFamily_sum_comp_cupDiff, polyFamily_cupContraction, polyFamily_cupContraction,
    polyFamily_sum_comp_cupDiff]
  exact Model.diff_contraction_add (sum_C_mul_lowerPoly_mul_raisePoly hc Y)
    (C_mul_raisePoly_mul_C_inv θ hcf hf) (ite_eq_left hg) (fun h => hf (h ▸ hg)) _

/-! ## The comparison with the Koszul complex -/

section Comparison

/-- The homotopy of the model at the last edge, on the families of morphisms from `Y` into the
summands of the complex. The scalar `u` is the inverse of the coefficient of the last edge. -/
noncomputable def cupHomotopy (Y : KLRWObject (structureA n)) (u : S) :
    (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) →ₗ[S]
      (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :=
  onFamilies θ Y (Model.homotopy (Fin.last (n + 1)) (C u))

/-- The projection of the families of morphisms from the cup object onto the Koszul complex: the
projection of the model onto the functions that vanish at the sets with the last edge, with the
first `n + 1` edge polynomials as the variables. -/
noncomputable def cupToKoszul (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (u : S) :
    (∀ a : CupIndex n, KLRWCat.of θ (cupObject n) ⟶ summandObj θ a) →ₗ[S]
      (Finset (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) S) :=
  (edgeAlgEquiv θ ht hu).symm.toLinearMap.compLeft _ ∘ₗ
    (Model.koszulRestrict Fin.castSuccOrderEmb).restrictScalars S ∘ₗ
    (Model.projection (lowerPoly θ (cupObject n)) (raisePoly θ (cupObject n))
      (fun e => C (c e)) (Fin.last (n + 1)) (C u)).restrictScalars S ∘ₗ
    polyFamily θ (cupObject n)

/-- The inclusion of the Koszul complex into the families of morphisms from the cup object: the
variables become the first `n + 1` edge polynomials, and the functions are extended by zero to
the sets with the last edge. -/
noncomputable def koszulToCup (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    (Finset (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) S) →ₗ[S]
      (∀ a : CupIndex n, KLRWCat.of θ (cupObject n) ⟶ summandObj θ a) :=
  familyOfPoly θ (cupObject n) ∘ₗ
    (Model.koszulExtend Fin.castSuccOrderEmb (Fin.last (n + 1))).restrictScalars S ∘ₗ
    (edgeAlgEquiv θ ht hu).toLinearMap.compLeft _

lemma polyFamily_cupHomotopy (Y : KLRWObject (structureA n)) (u : S)
    (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    polyFamily θ Y (cupHomotopy θ Y u z) =
      Model.homotopy (Fin.last (n + 1)) (C u) (polyFamily θ Y z) :=
  polyFamily_onFamilies θ Y (fun _ => Model.isTruncated_homotopy _ _) z

variable (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

lemma cupToKoszul_apply (u : S)
    (z : ∀ a : CupIndex n, KLRWCat.of θ (cupObject n) ⟶ summandObj θ a) (J : Finset (Fin (n + 1))) :
    cupToKoszul θ c ht hu u z J = (edgeAlgEquiv θ ht hu).symm
      (Model.koszulRestrict Fin.castSuccOrderEmb
        (Model.projection (lowerPoly θ (cupObject n)) (raisePoly θ (cupObject n))
          (fun e => C (c e)) (Fin.last (n + 1)) (C u) (polyFamily θ (cupObject n) z)) J) :=
  rfl

lemma polyFamily_koszulToCup (y : Finset (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) S) :
    polyFamily θ (cupObject n) (koszulToCup θ ht hu y) =
      Model.koszulExtend Fin.castSuccOrderEmb (Fin.last (n + 1))
        fun J => edgeAlgEquiv θ ht hu (y J) :=
  polyFamily_familyOfPoly θ _ (Model.isTruncated_koszulExtend _ (Fintype.card_fin _).le _)

/-- The first `n + 1` edges do not contain the last edge. -/
lemma castSuccOrderEmb_ne_last (k : Fin (n + 1)) :
    Fin.castSuccOrderEmb k ≠ Fin.last (n + 1) :=
  Fin.castSucc_ne_last k

/-- Every edge other than the last edge is one of the first `n + 1` edges. -/
lemma mem_range_castSuccOrderEmb (e : Fin (n + 2)) (he : e ≠ Fin.last (n + 1)) :
    e ∈ Set.range (Fin.castSuccOrderEmb (n := n + 1)) :=
  Fin.exists_castSucc_eq.2 he

variable {c} in
/-- The inclusion after the projection is the projection of the model. -/
lemma polyFamily_koszulToCup_cupToKoszul (hcl : IsUnit (c (Fin.last (n + 1))))
    (z : ∀ a : CupIndex n, KLRWCat.of θ (cupObject n) ⟶ summandObj θ a) :
    polyFamily θ (cupObject n)
        (koszulToCup θ ht hu (cupToKoszul θ c ht hu ↑hcl.unit⁻¹ z)) =
      Model.projection (lowerPoly θ (cupObject n)) (raisePoly θ (cupObject n))
        (fun e => C (c e)) (Fin.last (n + 1)) (C ↑hcl.unit⁻¹) (polyFamily θ (cupObject n) z) := by
  simp only [polyFamily_koszulToCup, cupToKoszul_apply, AlgEquiv.apply_symm_apply]
  refine Model.koszulExtend_koszulRestrict mem_range_castSuccOrderEmb
    (Model.isReduced_projection (C_mul_raisePoly_mul_C_inv θ hcl ?_) _)
  rw [reversedEdges_cupObject]
  exact Finset.notMem_empty _

variable {c} in
/-- The homotopy identity: `1 - D h - h D` is the projection onto the Koszul complex followed by
its inclusion. -/
lemma sum_cupHomotopy_comp_cupDiff_add (hcl : IsUnit (c (Fin.last (n + 1))))
    (z : ∀ a : CupIndex n, KLRWCat.of θ (cupObject n) ⟶ summandObj θ a) :
    (fun b => ∑ a, cupHomotopy θ _ ↑hcl.unit⁻¹ z a ≫ cupDiff θ c a b) +
        cupHomotopy θ _ ↑hcl.unit⁻¹ (fun b => ∑ a, z a ≫ cupDiff θ c a b) +
      koszulToCup θ ht hu (cupToKoszul θ c ht hu ↑hcl.unit⁻¹ z) = z := by
  refine polyFamily_injective θ _ ?_
  rw [map_add, map_add, polyFamily_sum_comp_cupDiff, polyFamily_cupHomotopy,
    polyFamily_cupHomotopy, polyFamily_sum_comp_cupDiff, polyFamily_koszulToCup_cupToKoszul,
    Model.diff_homotopy_add]

variable {c} in
/-- The projection onto the Koszul complex commutes with the differentials. -/
lemma cupToKoszul_sum_comp_cupDiff (hc : ∑ e, C (c e) * edgePoly θ e = 0)
    (hcl : IsUnit (c (Fin.last (n + 1))))
    (z : ∀ a : CupIndex n, KLRWCat.of θ (cupObject n) ⟶ summandObj θ a) :
    cupToKoszul θ c ht hu ↑hcl.unit⁻¹ (fun b => ∑ a, z a ≫ cupDiff θ c a b) =
      koszulD (cupToKoszul θ c ht hu ↑hcl.unit⁻¹ z) := by
  have hf : Fin.last (n + 1) ∉ reversedEdges (cupObject n) := by simp [reversedEdges_cupObject]
  funext J
  rw [cupToKoszul_apply, polyFamily_sum_comp_cupDiff,
    Model.projection_diff (sum_C_mul_lowerPoly_mul_raisePoly hc _),
    Model.koszulRestrict_diff _ _ _ castSuccOrderEmb_ne_last mem_range_castSuccOrderEmb
      (Model.isReduced_projection (C_mul_raisePoly_mul_C_inv θ hcl hf) _), koszulD_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, map_mul, lowerPoly_cupObject, cupToKoszul_apply]
  congr 2
  exact (AlgEquiv.symm_apply_eq _).2 (edgeAlgEquiv_X θ ht hu k).symm

/-- The inclusion of the Koszul complex commutes with the differentials. -/
lemma sum_koszulToCup_comp_cupDiff (y : Finset (Fin (n + 1)) → MvPolynomial (Fin (n + 1)) S) :
    (fun b => ∑ a, koszulToCup θ ht hu y a ≫ cupDiff θ c a b) =
      koszulToCup θ ht hu (koszulD y) := by
  refine polyFamily_injective θ _ ?_
  rw [polyFamily_sum_comp_cupDiff, polyFamily_koszulToCup, polyFamily_koszulToCup,
    Model.diff_koszulExtend _ _ _ castSuccOrderEmb_ne_last mem_range_castSuccOrderEmb]
  congr 1
  funext J
  simp only [koszulD_apply, map_sum, map_zsmul, map_mul, edgeAlgEquiv_X, lowerPoly_cupObject,
    Fin.coe_castSuccOrderEmb]

end Comparison

/-! ## Exactness -/

section Exactness

variable (hc : ∑ e, C (c e) * edgePoly θ e = 0)

/-- **The complex of the morphisms from an object other than the cup object is contractible.** -/
theorem hasContractingHomotopy_cupComplex (hcu : ∀ e, IsUnit (c e))
    {Y : KLRWObject (structureA n)} (hY : Y ≠ cupObject n) :
    (cupComplex θ c hc).HasContractingHomotopy S (KLRWCat.of θ Y) := by
  obtain ⟨g, f, hg, hf⟩ := exists_mem_reversedEdges_and_notMem hY
  refine ⟨cupContraction θ c Y f ↑(hcu f).unit⁻¹ g, fun z => ?_⟩
  rw [homIdem_cupComplex]
  exact sum_cupContraction_comp_cupDiff_add θ hc (hcu f) hg hf z

/-- **The complex of the morphisms from the cup object retracts onto the Koszul complex** of the
variables `X_0, …, X_n`. -/
theorem hasKoszulComparison_cupComplex (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) :
    (cupComplex θ c hc).HasKoszulComparison S (KLRWCat.of θ (cupObject n)) (Fin (n + 1)) := by
  have hcl := hcu (Fin.last (n + 1))
  refine ⟨cupHomotopy θ _ ↑hcl.unit⁻¹, koszulToCup θ ht hu, cupToKoszul θ c ht hu ↑hcl.unit⁻¹,
    fun z => ?_, cupToKoszul_sum_comp_cupDiff θ ht hu hc hcl,
    sum_koszulToCup_comp_cupDiff θ c ht hu, fun k J hJ z => ?_⟩
  · rw [homIdem_cupComplex]
    exact sum_cupHomotopy_comp_cupDiff_add θ ht hu hcl z
  · refine (congrArg (edgeAlgEquiv θ ht hu).symm ?_).trans (map_zero _)
    exact Model.koszulRestrict_apply_eq_zero_of_isConcentrated (Model.isConcentrated_projection
      _ _ _ _ _ (isConcentrated_polyFamily_homRestrict θ _ c hc k z)) hJ

/-- The complex of the morphisms from any object is exact in positive degrees. -/
theorem isExactInDegree_succ_cupComplex (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (k : ℕ) (Y : KLRWObject (structureA n)) :
    (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ Y) (k + 1) := by
  by_cases hY : Y = cupObject n
  · exact hY ▸ (hasKoszulComparison_cupComplex θ c hc hcu ht hu).isExactInDegree_succ k
  · exact (hasContractingHomotopy_cupComplex θ c hc hcu hY).isExactInDegree (k + 1)

/-- The complex of the morphisms from an object other than the cup object is exact in degree
zero. -/
theorem isExactInDegree_zero_cupComplex_of_ne (hcu : ∀ e, IsUnit (c e))
    {Y : KLRWObject (structureA n)} (hY : Y ≠ cupObject n) :
    (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ Y) 0 :=
  (hasContractingHomotopy_cupComplex θ c hc hcu hY).isExactInDegree 0

end Exactness

/-! ## The first differential -/

/-- The components of the differential from the summands of degree one lie in the two-sided
ideal of the violated idempotent. -/
theorem cupDiff_val_mem_span_violatedIdem (a b : CupIndex n)
    (ha : a.1.1.card + 2 * a.1.2 = 1) :
    (cupDiff θ c a b).val ∈ TwoSidedIdeal.span {violatedIdem θ (structureA n)} := by
  rw [← mul_idemMorph_of_mem _ (cupDiff θ c a b).property]
  refine TwoSidedIdeal.mul_mem_left _ _ _ (idemMorph_mem_span_violatedIdem_of_card_eq_one ?_)
  change (reversedEdges (repState a.1.1)).card = 1
  rw [reversedEdges_repState_cupIndex]
  omega

/-! ## The resolution -/

/-- The only summand of degree zero is the pair of the empty set and the number zero. -/
lemma cupIndex_deg_eq_zero_iff (a : CupIndex n) :
    a.1.1.card + 2 * a.1.2 = 0 ↔ a = ⟨(∅, 0), Nat.zero_le _⟩ := by
  simp [Subtype.ext_iff, Prod.ext_iff]

/-- **The projective resolution of the cup module for `sl_{n+2}` and `ω₁`**, for all `n`: if
the parameters `t` and `u` are units and `c` are units with `∑ e, c e * edgePoly θ e = 0`, the
complex `cupComplex θ c hc` of projective left modules over the KLRW algebra `A` resolves
`A e_X / A f A e_X`, for the cup object `X` and the violated idempotent `f`. -/
noncomputable def cupResolution (hc : ∑ e, C (c e) * edgePoly θ e = 0)
    (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ (structureA n))
      (Submodule.span (KLRWAlg θ (structureA n))
        {(Submodule.Quotient.mk (idemMorph θ (cupObject n)) :
          KLRWAlg θ (structureA n) ⧸
            (TwoSidedIdeal.span {violatedIdem θ (structureA n)}).asIdeal)})) :=
  (leftProjectiveResolutionOfViolated (T := cupComplex θ c hc)
    (fun a b ha _ => cupDiff_val_mem_span_violatedIdem θ c a b ha)
    (fun _ hZ => isExactInDegree_zero_cupComplex_of_ne θ c hc hcu fun h =>
      not_isViolated_cupObject (h ▸ hZ))
    (isExactInDegree_succ_cupComplex θ c hc hcu ht hu) cupIndex_deg_eq_zero_iff rfl).ofIso
    (LinearEquiv.ofEq _ _ (by rw [← repState_empty]; rfl)).toModuleIso

/-- The complex of `cupResolution` is the complex of projective left modules of `cupComplex`. -/
lemma cupResolution_complex (hc : ∑ e, C (c e) * edgePoly θ e = 0)
    (hcu : ∀ e, IsUnit (c e)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    (cupResolution θ c hc hcu ht hu).complex = leftChainComplex (cupComplex θ c hc) :=
  rfl

/-- **The projective resolution of the cup module for `sl_{n+2}` and `ω₁`**, for all `n` and
all parameters `t` and `u` that are units, with the explicit coefficients `edgeCoeff θ` of the
differential. -/
noncomputable def projectiveResolution (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ (structureA n))
      (Submodule.span (KLRWAlg θ (structureA n))
        {(Submodule.Quotient.mk (idemMorph θ (cupObject n)) :
          KLRWAlg θ (structureA n) ⧸
            (TwoSidedIdeal.span {violatedIdem θ (structureA n)}).asIdeal)})) :=
  cupResolution θ (edgeCoeff θ) (sum_edgeCoeff_mul_edgePoly θ) (isUnit_edgeCoeff ht hu) ht hu

/-- The complex of `projectiveResolution` is the complex of projective left modules of
`cupComplex`, for the coefficients `edgeCoeff θ`. -/
lemma projectiveResolution_complex (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    (projectiveResolution θ ht hu).complex =
      leftChainComplex (cupComplex θ (edgeCoeff θ) (sum_edgeCoeff_mul_edgePoly θ)) :=
  rfl

end KLRW.SlOmega1
