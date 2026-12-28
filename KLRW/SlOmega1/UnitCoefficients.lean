/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ExactAtIff
public import KLRW.SlOmega1.Model.Unit
public import KLRW.SlOmega1.Resolution

/-! # The complex for `sl_{n+2}` and `ω₁` is a resolution only for unit coefficients

`KLRW/SlOmega1/Complex.lean` defines the complex `cupComplex θ c hc` for all parameters `θ` and all
coefficients `c` with `∑ e, c e * edgePoly θ e = 0`. If the coefficients and the parameters `t` and
`u` are units, it resolves the cup module (`KLRW/SlOmega1/Resolution.lean`). This file proves a
converse: if the complex is exact in degree `n + 1`, then all coefficients `c e` are units.

The linear relation then says that the two coefficients `edgeHead θ i` and `edgeTail θ i` of the
variable `X_i` in the two edge polynomials at the black strand `i` differ by a unit. For the first
strand these are `u_0` and `t_{0,1}`, if there are at least two black strands. In the ring of
polynomials in the parameters they are different variables. So over the polynomial ring, with the
universal parameters `univParams k Γ`, no choice of the coefficients makes the complex a projective
resolution, although the differential is defined there and squares to zero.

For one black strand (`sl₂`) the coefficients `1`, `-1` are units and satisfy the relation for all
parameters; see `KLRW/SlOmega1/OneStrand.lean`.

## Main statements

* `KLRW.SlOmega1.isUnit_of_isExactInDegree`: exactness in degree `n + 1` at an object at which only
  the edge `e` is not reversed implies that `c e` is a unit.
* `KLRW.SlOmega1.isUnit_of_projectiveResolution`: if the complex of left modules of `cupComplex` is
  the complex of a projective resolution of some module, all coefficients are units.
* `KLRW.SlOmega1.associated_edgeHead_edgeTail`: then `edgeHead θ i` and `edgeTail θ i` are
  associated.
* `KLRW.SlOmega1.complex_ne_leftChainComplex_univParams`: over the ring of polynomials in the
  parameters, and for `n ≥ 1`, the complex is not the complex of a projective resolution.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial CategoryTheory

section Exactness

variable {n : ℕ} {S : Type*} [CommRing S] {θ : KLRWParams S (SimpleGraph.pathGraph (n + 1))}
variable {c : Fin (n + 2) → S} {hc : ∑ e, C (c e) * edgePoly θ e = 0}

/-- The differential of the indicator function of the model at `Y`, as a family of morphisms from
`Y` into the summands of the complex, has degree `n + 1`. -/
lemma familyOfPoly_diff_topIndicator_apply (Y : KLRWObject (structureA n)) (a : CupIndex n)
    (ha : (cupComplex θ c hc).deg a ≠ n + 1) :
    familyOfPoly θ Y (Model.diff (lowerPoly θ Y) (raisePoly θ Y) (fun e => C (c e))
      (Model.topIndicator _ _)) a = 0 := by
  rw [familyOfPoly_apply, Model.diff_apply_eq_zero_of_isConcentrated _ _ _
    Model.isConcentrated_topIndicator, map_zero]
  rw [Fintype.card_fin]
  exact fun h => ha (Nat.succ_injective h)

/-- If the complex of the morphisms from `Y` is exact in degree `n + 1` and some edge is reversed in
`Y`, then the coefficients of the model that add an edge generate the unit ideal. -/
lemma span_range_C_mul_raisePoly_eq_top {Y : KLRWObject (structureA n)} {g : Fin (n + 2)}
    (hg : g ∈ reversedEdges Y)
    (h : (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ Y) (n + 1)) :
    Ideal.span (Set.range fun e => C (c e) * raisePoly θ Y e) = ⊤ := by
  have ht := Model.isTruncated_diff_topIndicator (lowerPoly θ Y) (raisePoly θ Y)
    (fun e => C (c e)) (Fintype.card_fin (n + 2))
  obtain ⟨w, -, -, hw⟩ := h _ (familyOfPoly_diff_topIndicator_apply Y)
    (homIdem_cupComplex θ Y c hc _)
    (polyFamily_injective θ Y ((polyFamily_homD θ Y c hc _).trans (by
      rw [polyFamily_familyOfPoly θ Y ht,
        Model.diff_diff (sum_C_mul_lowerPoly_mul_raisePoly hc Y)]
      exact (map_zero (polyFamily θ Y)).symm)))
  refine Model.span_range_mul_eq_top (a := lowerPoly θ Y) (ite_eq_left hg)
    (Fintype.card_fin (n + 2)) (isTruncated_polyFamily θ Y w) ?_
  rw [← polyFamily_homD θ Y c hc, hw, polyFamily_familyOfPoly θ Y ht]

/-- **Exactness forces a unit.** Let `Y` be an object at which `e` is the only edge that is not
reversed. If the complex of the morphisms from `Y` is exact in degree `n + 1`, then `c e` is a
unit. -/
theorem isUnit_of_isExactInDegree {Y : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (hY : reversedEdges Y = Finset.univ.erase e)
    (h : (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ Y) (n + 1)) : IsUnit (c e) := by
  obtain ⟨g, hg⟩ := exists_ne e
  have htop := span_range_C_mul_raisePoly_eq_top (g := g) (by simp [hY, hg]) h
  rw [← Ideal.span_singleton_eq_top, ← top_le_iff, ← Ideal.map_top constantCoeff, ← htop,
    Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨e', rfl⟩, rfl⟩
  rw [SetLike.mem_coe, map_mul, constantCoeff_C, Ideal.mem_span_singleton]
  obtain rfl | he := eq_or_ne e' e
  · exact dvd_mul_right _ _
  · rw [raisePoly, ite_eq_left (by simp [hY, he]), constantCoeff_edgePoly, mul_zero]
    exact dvd_zero _

/-- If the complexes of morphisms from all objects are exact in degree `n + 1`, all coefficients of
the differential are units. -/
theorem isUnit_of_forall_isExactInDegree
    (h : ∀ Y, (cupComplex θ c hc).IsExactInDegree S (KLRWCat.of θ Y) (n + 1)) (e : Fin (n + 2)) :
    IsUnit (c e) :=
  isUnit_of_isExactInDegree
    (reversedEdges_repState fun h => Finset.notMem_erase e _ (h ▸ Finset.mem_univ e)) (h _)

/-! ## The linear relation -/

/-- A linear combination of the edge polynomials, in terms of the variables. -/
lemma sum_C_mul_edgePoly (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1))) (c : Fin (n + 2) → S) :
    ∑ e, C (c e) * edgePoly θ e =
      ∑ i, C (c i.castSucc * edgeHead θ i + c i.succ * edgeTail θ i) * X i := by
  simp only [edgePoly_eq_add, mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := n + 1)]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
    zero_add, add_zero, ← Finset.sum_add_distrib, C_add, C_mul, add_mul, mul_assoc]
  exact Finset.sum_congr rfl fun i _ => add_comm _ _

/-- The linear relation between the edge polynomials, one variable at a time. -/
theorem sum_C_mul_edgePoly_eq_zero_iff :
    ∑ e, C (c e) * edgePoly θ e = 0 ↔
      ∀ i : Fin (n + 1), c i.castSucc * edgeHead θ i + c i.succ * edgeTail θ i = 0 := by
  rw [sum_C_mul_edgePoly]
  refine ⟨fun h i => ?_, fun h => Finset.sum_eq_zero fun i _ => by rw [h, C_0, zero_mul]⟩
  simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) h

/-- If the coefficients of the linear relation between the edge polynomials are units, then the
coefficients of the variable of a black strand in the polynomials of its two edges are
associated. -/
theorem associated_edgeHead_edgeTail (hc : ∑ e, C (c e) * edgePoly θ e = 0)
    (hcu : ∀ e, IsUnit (c e)) (i : Fin (n + 1)) : Associated (edgeHead θ i) (edgeTail θ i) := by
  have h := eq_neg_of_add_eq_zero_left (sum_C_mul_edgePoly_eq_zero_iff.1 hc i)
  refine (associated_unit_mul_left _ _ (hcu i.castSucc)).symm.trans ?_
  rw [h, ← neg_mul]
  exact associated_unit_mul_left _ _ (hcu i.succ).neg

end Exactness

/-! ## Resolutions -/

section Resolution

universe u

variable {n : ℕ} {S : Type u} [CommRing S] {θ : KLRWParams S (SimpleGraph.pathGraph (n + 1))}
variable {c : Fin (n + 2) → S} {hc : ∑ e, C (c e) * edgePoly θ e = 0}

/-- **A resolution needs unit coefficients.** If the complex of projective left modules of
`cupComplex θ c hc` is the complex of a projective resolution, of any module over the KLRW algebra,
then all coefficients `c e` are units. -/
theorem isUnit_of_projectiveResolution {M : ModuleCat.{u} (KLRWAlg θ (structureA n))}
    (R : ProjectiveResolution M) (hR : R.complex = leftChainComplex (cupComplex θ c hc))
    (e : Fin (n + 2)) : IsUnit (c e) :=
  isUnit_of_forall_isExactInDegree
    (fun Y => isExactInDegree_succ_of_projectiveResolution R hR n Y) e

/-- In the ring of polynomials in the parameters, the parameters `u_0` and `t_{0,1}` are not
associated. -/
lemma not_associated_edgeHead_edgeTail_univParams (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ Associated (edgeHead (univParams k (SimpleGraph.pathGraph (n + 2))) 0)
      (edgeTail (univParams k (SimpleGraph.pathGraph (n + 2))) 0) := by
  classical
  intro h
  rw [edgeHead_zero, ← Fin.castSucc_zero, edgeTail_castSucc] at h
  have h1 := map_dvd (eval₂Hom (RingHom.id k) (Pi.single (ParamIndex.u 0) 1)) h.symm.dvd
  simp [univParams] at h1

/-- **Over the ring of polynomials in the parameters the complex is not a resolution.** Let there be
at least two black strands, and let `θ` be the universal parameters over `k`, whose values are
variables. For all coefficients `c` with `∑ e, c e * edgePoly θ e = 0`, the complex of projective
left modules of `cupComplex θ c hc` is not the complex of a projective resolution. This includes the
coefficients `edgeCoeff θ`. -/
theorem complex_ne_leftChainComplex_univParams {k : Type u} [CommRing k] [Nontrivial k]
    {c : Fin (n + 3) → MvPolynomial (ParamIndex (SimpleGraph.pathGraph (n + 2))) k}
    (hc : ∑ e, C (c e) * edgePoly (univParams k (SimpleGraph.pathGraph (n + 2))) e = 0)
    {M : ModuleCat.{u} (KLRWAlgUniv k (structureA (n + 1)))} (R : ProjectiveResolution M) :
    R.complex ≠ leftChainComplex (cupComplex (univParams k _) c hc) := fun hR =>
  not_associated_edgeHead_edgeTail_univParams k
    (associated_edgeHead_edgeTail hc (isUnit_of_projectiveResolution R hR) 0)

end Resolution

end KLRW.SlOmega1
