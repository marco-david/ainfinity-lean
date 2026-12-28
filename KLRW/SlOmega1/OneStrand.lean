/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.SlOmega1.AllParameters
public import KLRW.SlOmega1.UnitCoefficients
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! # The cup module of `sl₂`, for all parameters

The KLRW algebra of `sl₂` and `ω₁` with one black strand between two red strands has a single
parameter `u`, an element of the commutative ring `S` of coefficients. This file describes what the
hypothesis "`u` is a unit" is needed for.

* The complex `P_X → P_1 ⊕ P_2 → P_X` with the coefficients `1`, `-1` resolves the cup module `L` if
  and only if `u` is not a zero divisor. So `u` need not be a unit.
* The cup module is `S[y] / (u y)`, for the dot `y`. The class of the dot is killed by `u`, and it
  is zero if and only if `u` is a unit. The module `L` is finite over `S` if and only if `u` is a
  unit. If `u` is not a zero divisor, `L` is flat over `S` if and only if `u` is a unit.

So over the polynomial ring `k[u]` the cup module has a finite projective resolution, but it is not
the free module of rank one that it is for unit parameters.

## Main statements

* `KLRW.SlOmega1.exists_projectiveResolution_oneStrand_iff`: the first point, for all coefficients.
* `KLRW.SlOmega1.dotClass_eq_zero_iff`, `KLRW.SlOmega1.finite_cupModule_iff`,
  `KLRW.SlOmega1.flat_cupModule_iff`: the second point.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial CategoryTheory
open scoped nonZeroDivisors

/-! ## The complex -/

section Complex

variable {S : Type*} [CommRing S] {θ : KLRWParams S (SimpleGraph.pathGraph (0 + 1))}
variable {c : Fin (0 + 2) → S} {hc : ∑ e, C (c e) * edgePoly θ e = 0}

/-- With one black strand, both edge polynomials are `u y`. -/
lemma edgePoly_oneStrand (θ : KLRWParams S (SimpleGraph.pathGraph (0 + 1))) (e : Fin (0 + 2)) :
    edgePoly θ e = C (θ.u 0) * X 0 := by
  fin_cases e
  exacts [edgePoly_zero θ, edgePoly_last θ]

/-- If the parameter `u` is not a zero divisor, neither is the edge polynomial `u y`. -/
lemma eq_zero_of_edgePoly_oneStrand_mul (hu : θ.u 0 ∈ S⁰) {p : MvPolynomial (Fin (0 + 1)) S}
    (h : edgePoly θ 0 * p = 0) : p = 0 := by
  rw [edgePoly_zero, mul_right_comm] at h
  have h' : C (θ.u 0) * p = 0 := isRegular_X.right (h.trans (zero_mul _).symm)
  refine MvPolynomial.ext _ _ fun d => ((mem_nonZeroDivisors_iff.1 hu).1 _ ?_).trans rfl
  rw [← coeff_C_mul, h']
  rfl

/-- The differential of the model at the cup object, at a single edge. -/
lemma diff_apply_singleton_cupObject
    (w : ∀ a : CupIndex 0, KLRWCat.of θ (cupObject 0) ⟶ summandObj θ a) (e : Fin (0 + 2)) :
    Model.diff (lowerPoly θ (cupObject 0)) (raisePoly θ (cupObject 0)) (fun e => C (c e))
      (polyFamily θ (cupObject 0) w) ({e}, 0) = C (c e) * polyFamily θ (cupObject 0) w (∅, 1) := by
  rw [Model.diff_apply_singleton _ _ _ (isTruncated_polyFamily θ _ w), raisePoly,
    reversedEdges_cupObject, ite_eq_right (Finset.notMem_empty e), mul_one]

/-- If `u s = 0`, the function of the model with the value `s` at the first edge, and zero
elsewhere, is a cycle. -/
lemma diff_single_eq_zero {s : S} (hs : θ.u 0 * s = 0) :
    Model.diff (lowerPoly θ (cupObject 0)) (raisePoly θ (cupObject 0)) (fun e => C (c e))
      (Pi.single ({0}, 0) (C s)) = 0 := by
  funext p
  rw [Model.diff_apply, Finset.sum_eq_zero fun e _ => ?_, Finset.sum_eq_zero fun e _ => ?_,
    add_zero, Pi.zero_apply]
  · rw [Pi.single_eq_of_ne fun h => Nat.succ_ne_zero _ (congrArg Prod.snd h), mul_zero, smul_zero]
  · by_cases h : (insert e p.1, p.2) = (({0} : Finset (Fin (0 + 2))), 0)
    · rw [h, Pi.single_eq_same, lowerPoly_cupObject, edgePoly_oneStrand, mul_right_comm, ← C_mul,
        hs, C_0, zero_mul, smul_zero]
    · rw [Pi.single_eq_of_ne h, mul_zero, smul_zero]

/-- The family of morphisms given by a function that is zero except at the first edge has
degree `1`. -/
lemma familyOfPoly_single_apply (s : S) (a : CupIndex 0) (ha : (cupComplex θ c hc).deg a ≠ 1) :
    familyOfPoly θ (cupObject 0) (Pi.single ({0}, 0) (C s)) a = 0 := by
  rw [familyOfPoly_apply, Pi.single_eq_of_ne, map_zero]
  exact fun h => ha (by rw [cupComplex_deg, h]; rfl)

/-- If the complex of the morphisms from the cup object is exact in degree `1` and the coefficient
of the second edge is a unit, then the parameter `u` is not a zero divisor. -/
theorem mem_nonZeroDivisors_of_isExactInDegree_one (hc₁ : IsUnit (c 1))
    (h : (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ (cupObject 0)) 1) :
    θ.u 0 ∈ S⁰ := by
  refine mem_nonZeroDivisors_iff_left.2 fun s hs => ?_
  have ht : Model.IsTruncated (0 + 1) (Pi.single (({0} : Finset (Fin (0 + 2))), 0)
      (C s : MvPolynomial (Fin (0 + 1)) S)) :=
    fun p hp => Pi.single_eq_of_ne (by rintro rfl; simp at hp) _
  obtain ⟨w, -, -, hw⟩ := h (familyOfPoly θ (cupObject 0) (Pi.single ({0}, 0) (C s)))
    (familyOfPoly_single_apply s)
    (homIdem_cupComplex θ _ c hc _)
    (polyFamily_injective θ _ ((polyFamily_homD θ _ c hc _).trans (by
      rw [polyFamily_familyOfPoly θ _ ht, diff_single_eq_zero hs]
      exact (map_zero (polyFamily θ _)).symm)))
  have hw' := (polyFamily_homD θ _ c hc w).symm.trans
    ((congrArg (polyFamily θ (cupObject 0)) hw).trans (polyFamily_familyOfPoly θ _ ht))
  have h₁ := (diff_apply_singleton_cupObject w 1).symm.trans (congrFun hw' ({1}, 0))
  have h₀ := (diff_apply_singleton_cupObject w 0).symm.trans (congrFun hw' ({0}, 0))
  rw [Pi.single_eq_of_ne (by simp), (hc₁.map C).mul_right_eq_zero] at h₁
  rw [h₁, mul_zero, Pi.single_eq_same] at h₀
  exact C_injective _ _ (h₀.symm.trans C_0.symm)

/-- A reduced function of positive degree on the subsets of two edges that is a cycle is zero, if
the parameter `u` is not a zero divisor. -/
lemma eq_zero_of_isReduced_oneStrand (hu : θ.u 0 ∈ S⁰) {k : ℕ}
    {x : Finset (Fin (0 + 2)) × ℕ → MvPolynomial (Fin (0 + 1)) S}
    (hr : Model.IsReduced (Fin.last (0 + 1)) x) (hk : Model.IsConcentrated (k + 1) x)
    (hd : Model.diff (lowerPoly θ (cupObject 0)) (raisePoly θ (cupObject 0))
      (fun e => C (c e)) x = 0) : x = 0 := by
  have h₁ : x ({1}, 0) = 0 := hr _ (by simp)
  have h₀ := congrFun hd (∅, 0)
  simp only [Model.diff_apply_of_isReduced _ _ _ hr, Finset.compl_empty, insert_empty_eq] at h₀
  rw [Fin.sum_univ_two, h₁, mul_zero, smul_zero, add_zero, Finset.koszulSign_eq_one (by simp),
    one_smul, lowerPoly_cupObject] at h₀
  funext p
  by_contra hp
  obtain ⟨hp₂, hp₁⟩ := not_imp_comm.1 (hr p) hp
  have hc := not_imp_comm.1 (hk p) hp
  have hp₀ : p.1 = {0} := by
    refine Finset.Nonempty.subset_singleton_iff (Finset.card_pos.1 (by omega)) |>.1 fun e he => ?_
    fin_cases e
    exacts [Finset.mem_singleton_self _, absurd he hp₁]
  exact hp ((congrArg x (Prod.ext hp₀ hp₂)).trans (eq_zero_of_edgePoly_oneStrand_mul hu h₀))

/-- **Exactness in positive degrees for one black strand.** If the coefficients are units and the
parameter `u` is not a zero divisor, the complex of the morphisms from any object is exact in
positive degrees. -/
theorem isExactInDegree_succ_cupComplex_oneStrand (hcu : ∀ e, IsUnit (c e)) (hu : θ.u 0 ∈ S⁰)
    (k : ℕ) (Y : KLRWObject (structureA 0)) :
    (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ Y) (k + 1) := by
  obtain rfl | hY := eq_or_ne Y (cupObject 0)
  swap
  · exact (hasContractingHomotopy_cupComplex θ c hc hcu hY).isExactInDegree (k + 1)
  intro z hn _ hD
  have hcl := hcu (Fin.last (0 + 1))
  have hf : Fin.last (0 + 1) ∉ reversedEdges (cupObject 0) := by simp [reversedEdges_cupObject]
  have hk := isConcentrated_polyFamily_homRestrict θ (cupObject 0) c hc (k + 1) z
  rw [IdempotentSumComplex.homRestrict_eq_self (R := S) hn] at hk
  have hd := (polyFamily_homD θ _ c hc z).symm.trans ((congrArg _ hD).trans (map_zero _))
  have hP := eq_zero_of_isReduced_oneStrand hu
    (Model.isReduced_projection (C_mul_raisePoly_mul_C_inv θ hcl hf) (polyFamily θ _ z))
    (Model.isConcentrated_projection _ _ _ _ (C ↑hcl.unit⁻¹) hk)
    (by rw [← Model.projection_diff (sum_C_mul_lowerPoly_mul_raisePoly hc _), hd, map_zero])
  refine IdempotentSumComplex.exists_homD_eq_of_homD_eq
    (v := cupHomotopy θ (cupObject 0) ↑hcl.unit⁻¹ z) hn (polyFamily_injective θ _ ?_)
  refine ((polyFamily_homD θ _ c hc _).trans
    (congrArg _ (polyFamily_cupHomotopy θ _ _ z))).trans ?_
  have h := Model.diff_homotopy_add (lowerPoly θ (cupObject 0)) (raisePoly θ (cupObject 0))
    (fun e => C (c e)) (Fin.last (0 + 1)) (C ↑hcl.unit⁻¹) (polyFamily θ (cupObject 0) z)
  rwa [hP, hd, map_zero, add_zero, add_zero] at h

end Complex

/-! ## The resolution -/

section Resolution

universe u

variable {S : Type u} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (0 + 1)))
variable (c : Fin (0 + 2) → S) (hc : ∑ e, C (c e) * edgePoly θ e = 0)

/-- **The projective resolution of the cup module of `sl₂`** if the parameter `u` is not a zero
divisor. -/
noncomputable def cupResolutionOneStrand (hcu : ∀ e, IsUnit (c e)) (hu : θ.u 0 ∈ S⁰) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ (structureA 0))
      (Submodule.span (KLRWAlg θ (structureA 0))
        {(Submodule.Quotient.mk (idemMorph θ (cupObject 0)) :
          KLRWAlg θ (structureA 0) ⧸
            (TwoSidedIdeal.span {violatedIdem θ (structureA 0)}).asIdeal)})) :=
  (leftProjectiveResolutionOfViolated (T := cupComplex θ c hc)
    (fun a b ha _ => cupDiff_val_mem_span_violatedIdem θ c a b ha)
    (fun _ hZ => isExactInDegree_zero_cupComplex θ c hc fun h => not_isViolated_cupObject (h ▸ hZ))
    (isExactInDegree_succ_cupComplex_oneStrand hcu hu) cupIndex_deg_eq_zero_iff rfl).ofIso
    (LinearEquiv.ofEq _ _ (by rw [← repState_empty]; rfl)).toModuleIso

/-- **When the complex for `sl₂` is a resolution.** The complex of projective left modules of
`cupComplex θ c hc` is the complex of a projective resolution of the cup module if and only if the
coefficients `c` are units and the parameter `u` is not a zero divisor. -/
theorem exists_projectiveResolution_oneStrand_iff :
    (∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ (structureA 0))
      (Submodule.span (KLRWAlg θ (structureA 0))
        {(Submodule.Quotient.mk (idemMorph θ (cupObject 0)) :
          KLRWAlg θ (structureA 0) ⧸
            (TwoSidedIdeal.span {violatedIdem θ (structureA 0)}).asIdeal)})),
      R.complex = leftChainComplex (cupComplex θ c hc)) ↔ (∀ e, IsUnit (c e)) ∧ θ.u 0 ∈ S⁰ := by
  refine ⟨fun ⟨R, hR⟩ => ?_, fun h => ⟨cupResolutionOneStrand θ c hc h.1 h.2, rfl⟩⟩
  have hcu := isUnit_of_projectiveResolution R hR
  exact ⟨hcu, mem_nonZeroDivisors_of_isExactInDegree_one (hcu 1)
    (isExactInDegree_succ_of_projectiveResolution R hR 0 _)⟩

/-- For one black strand the coefficients `1`, `-1`, which are units, satisfy the linear relation
between the edge polynomials for all parameters. -/
lemma sum_one_neg_one_mul_edgePoly :
    ∑ e, C ((![1, -1] : Fin (0 + 2) → S) e) * edgePoly θ e = 0 := by
  simp only [edgePoly_oneStrand]
  rw [← Finset.sum_mul, Fin.sum_univ_two]
  simp

end Resolution

/-! ## The cup module -/

section CupModule

variable {S : Type*} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (0 + 1)))

/-- The cup module `L = A e_X / A f A e_X`: the left ideal generated by `e_X` in `A / A f A`. -/
local notation "𝕃" => Submodule.span (KLRWAlg θ (structureA 0))
  {(Submodule.Quotient.mk (idemMorph θ (cupObject 0)) :
    KLRWAlg θ (structureA 0) ⧸
      TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {violatedIdem θ (structureA 0)}))}

/-- The class of the dot on the black strand in the cup module of `sl₂`. -/
noncomputable def dotClass : 𝕃 := polyToCupModule θ (X 0)

/-- The coefficients of the polynomials in the ideal generated by `u y` are multiples of `u`. -/
lemma dvd_coeff_of_mem_edgeIdeal {p : MvPolynomial (Fin (0 + 1)) S} (hp : p ∈ edgeIdeal θ)
    (d : Fin (0 + 1) →₀ ℕ) : θ.u 0 ∣ p.coeff d := by
  have h : edgeIdeal θ ≤ Ideal.span {C (θ.u 0)} := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    exact Ideal.mem_span_singleton.2 (edgePoly_oneStrand θ e ▸ dvd_mul_right _ _)
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 (h hp)
  exact ⟨_, coeff_C_mul _ _ _⟩

/-- **The class of the dot is killed by the parameter `u`.** -/
theorem smul_dotClass : θ.u 0 • dotClass θ = 0 := by
  rw [dotClass, ← map_smul, polyToCupModule_eq_zero_iff, smul_eq_C_mul, ← edgePoly_zero]
  exact edgePoly_mem_edgeIdeal θ 0

/-- **The class of the dot in the cup module is zero if and only if the parameter `u` is a
unit.** -/
theorem dotClass_eq_zero_iff : dotClass θ = 0 ↔ IsUnit (θ.u 0) := by
  refine ⟨fun h => ?_, fun h => (h.smul_eq_zero).1 (smul_dotClass θ)⟩
  rw [dotClass, polyToCupModule_eq_zero_iff] at h
  exact isUnit_of_dvd_one (by simpa using dvd_coeff_of_mem_edgeIdeal θ h (Finsupp.single 0 1))

/-- The multiples of the class of `e_X` over the ring of coefficients. -/
lemma smul_cupClass_one (s : S) : s • cupClass θ 1 = cupScalarHom θ s := by
  rw [cupScalarHom_apply, ← algebraMap_smul (KLRWAlg θ (structureA 0)) s, smul_cupClass, mul_one]

/-- If the parameter `u` is a unit, the cup module is free of rank one over the ring of
coefficients, generated by the class of `e_X`. -/
lemma bijective_toSpanSingleton_cupClass_one (hu : IsUnit (θ.u 0)) :
    Function.Bijective (LinearMap.toSpanSingleton S 𝕃 (cupClass θ 1)) := by
  refine ⟨fun s s' hs => cupScalarHom_injective (θ := θ) ?_, fun l => ?_⟩
  · rwa [← smul_cupClass_one, ← smul_cupClass_one]
  · obtain ⟨s, hs⟩ := exists_cupScalarHom_eq (fun d => (d.adj.ne (Fin.ext (by omega))).elim)
      (fun i => Fin.fin_one_eq_zero i ▸ hu) l (idemMorph_cupObject_smul θ l)
    exact ⟨s, (smul_cupClass_one θ s).trans hs⟩

/-- If the polynomial `p` in the dot is monic, one of its coefficients is `1`. -/
lemma coeff_aeval_X_of_monic {p : Polynomial S} (hp : p.Monic) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin (0 + 1)) S) p).coeff
      (Finsupp.single 0 p.natDegree) = 1 := by
  rw [Polynomial.aeval_eq_sum_range, coeff_sum, Finset.sum_eq_single_of_mem p.natDegree (by simp)]
  · simp [coeff_X_pow, hp.coeff_natDegree]
  · exact fun i _ hi => by simp [coeff_X_pow, hi]

/-- **The cup module of `sl₂` is finite over the ring of coefficients if and only if the parameter
`u` is a unit.** -/
theorem finite_cupModule_iff : Module.Finite S 𝕃 ↔ IsUnit (θ.u 0) := by
  refine ⟨fun _ => ?_, fun h =>
    Module.Finite.of_surjective _ (bijective_toSpanSingleton_cupClass_one θ h).2⟩
  have := Module.Finite.equiv (cupModuleEquiv θ).symm
  obtain ⟨p, hp, h⟩ := IsIntegral.of_finite S (Ideal.Quotient.mk (edgeIdeal θ) (X 0))
  have h' : Ideal.Quotient.mk (edgeIdeal θ) (Polynomial.aeval (X 0) p) = 0 := by
    rw [← h, ← Polynomial.aeval_def]
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ S (edgeIdeal θ)) _ p).symm
  exact isUnit_of_dvd_one (coeff_aeval_X_of_monic hp ▸
    dvd_coeff_of_mem_edgeIdeal θ (Ideal.Quotient.eq_zero_iff_mem.1 h') _)

/-- **If the parameter `u` is not a zero divisor, the cup module of `sl₂` is flat over the ring of
coefficients if and only if `u` is a unit.** -/
theorem flat_cupModule_iff (hu : θ.u 0 ∈ S⁰) : Module.Flat S 𝕃 ↔ IsUnit (θ.u 0) := by
  refine ⟨fun _ => ?_, fun h => Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective _ (bijective_toSpanSingleton_cupClass_one θ h)).symm⟩
  refine (dotClass_eq_zero_iff θ).1 (Module.Flat.isSMulRegular_of_nonZeroDivisors hu ?_)
  exact (smul_dotClass θ).trans (smul_zero _).symm

end CupModule

end KLRW.SlOmega1
