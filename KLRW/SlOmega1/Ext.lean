/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.HomLeftModule
public import KLRW.SlOmega1.Minimal
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

/-! # The extensions of the cup module by itself, for `sl_{n+2}` and `ω₁`

Let `L = A e_X / A f A e_X` be the cup module of `KLRW/SlOmega1/Resolution.lean`, over a
commutative ring `S` and for parameters that are units. This file computes `Ext^k_A(L, L)` for
all `n` and all `k`: it is isomorphic to `S` for the even numbers `k ≤ 2 (n + 1)`, and zero
otherwise. These are the ranks of the cohomology of the projective space of dimension `n + 1`.

By minimality (`KLRW/SlOmega1/Minimal.lean`), `Ext^k_A(L, L)` is `Hom_A(P_k, L)`. A map from
the summand `A e_M` of `P_k` to `L` is an element of `e_M L`. This is zero unless `M` is the cup
object, and `e_X L` is free of rank one over `S`: modulo `A f A`, every endomorphism of `X` is
a multiple of the identity, and the identity is not zero. The summands of degree `k` at the cup
object are the pairs `(∅, j)` with `2 j = k` and `j ≤ n + 1`.

## Main statements

* `KLRW.SlOmega1.cupCharacter_eq_zero_of_mem`: the character `cupCharacter θ` of `A` at the cup
  object is zero on `A f A`, so the class of `e_X` in `L` is not a torsion element
  (`KLRW.SlOmega1.cupScalarHom_injective`).
* `KLRW.SlOmega1.exists_sub_mul_idemMorph_mem`: modulo `A f A` every endomorphism of the cup
  object is a multiple of the identity.
* `KLRW.SlOmega1.idemMorph_smul_eq_zero`: `e_M L = 0` for the other objects `M`.
* `KLRW.SlOmega1.nonempty_leftModuleHom_addEquiv`, `KLRW.SlOmega1.subsingleton_leftModuleHom`:
  the computation of `Hom_A(P_k, L)`.
* `KLRW.SlOmega1.nonempty_ext_addEquiv`: `Ext^{2j}_A(L, L) ≃+ S` for `j ≤ n + 1`.
* `KLRW.SlOmega1.subsingleton_ext`: `Ext^k_A(L, L) = 0` for all other `k`.
-/

@[expose] public section

universe u

namespace KLRW.SlOmega1

open MvPolynomial CategoryTheory

variable {n : ℕ} {S : Type u} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1)))

local notation "𝕀" => TwoSidedIdeal.span {violatedIdem θ (structureA n)}

local notation "𝕃" => Submodule.span (KLRWAlg θ (structureA n))
  {(Submodule.Quotient.mk (idemMorph θ (cupObject n)) :
    KLRWAlg θ (structureA n) ⧸
      TwoSidedIdeal.asIdeal (TwoSidedIdeal.span {violatedIdem θ (structureA n)}))}

/-! ## The character of the cup object

The matrix entry at `(X, X)` of the representation `sourceRep` for the order of the cup object
`X`, followed by the constant coefficient, is a character of the algebra: the entries at `(X, Z)`
for `Z ≠ X` are multiples of an edge polynomial. It is zero on `A f A` and `1` at `e_X`. -/

/-- The edge polynomials have no constant term. -/
lemma constantCoeff_edgePoly (e : Fin (n + 2)) : constantCoeff (edgePoly θ e) = 0 := by
  cases e using Fin.cases with
  | zero => simp [edgePoly_zero_eq]
  | succ e =>
    cases e using Fin.lastCases with
    | last => simp [edgePoly_last_eq, Fin.succ_last]
    | cast i => rw [Fin.succ_castSucc, edgePoly_succ_castSucc_eq]; simp

/-- The transition polynomial from the cup object to itself through another object has no
constant term: it is the product of the polynomials of the reversed edges. -/
lemma constantCoeff_transitionPoly_cupObject {Z : KLRWObject (structureA n)}
    (hZ : Z ≠ cupObject n) :
    constantCoeff (transitionPoly θ (cupObject n) Z (cupObject n)) = 0 := by
  obtain ⟨e, -, he, -⟩ := exists_mem_reversedEdges_and_notMem hZ
  rw [transitionPoly_eq_prod, map_prod]
  exact Finset.prod_eq_zero (i := e) (by simp [Finset.mem_symmDiff, he])
    (constantCoeff_edgePoly θ e)

/-- The representation of the algebra for the order of the strands of the cup object. -/
local notation "ρ" => sourceRep θ (blackStrands_structureA_le_one n) (cupObject n)

/-- The idempotent of an object acts by the diagonal matrix unit. -/
lemma sourceRep_cupObject_idemMorph (Z : KLRWObject (structureA n)) :
    ρ (idemMorph θ Z) = Matrix.single Z Z 1 := by
  ext M N : 2
  rw [← wordMorph_nil, sourceRep, orientedRep_wordMorph, wordWeight_nil]
  rfl

/-- The entries at `(X, Z)` for `Z ≠ X`, where `X` is the cup object, have no constant term. -/
lemma constantCoeff_sourceRep_cupObject {Z : KLRWObject (structureA n)} (hZ : Z ≠ cupObject n)
    (a : KLRWAlg θ (structureA n)) : constantCoeff (ρ a (cupObject n) Z) = 0 := by
  have h := sourceRep_apply_eq_transitionPoly_mul θ (blackStrands_structureA n) (Y := cupObject n)
    ⟨_, idemMorph_mul_mul_idemMorph_mem_klrwHom Z (cupObject n) a⟩
  rw [map_mul, map_mul, sourceRep_cupObject_idemMorph, sourceRep_cupObject_idemMorph,
    Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, one_mul, mul_one] at h
  rw [h, map_mul, constantCoeff_transitionPoly_cupObject θ hZ, zero_mul]

/-- The character of the algebra at the cup object `X`: the constant coefficient of the matrix
entry at `(X, X)`. -/
noncomputable def cupCharacter : KLRWAlg θ (structureA n) →+* S where
  toFun a := constantCoeff (ρ a (cupObject n) (cupObject n))
  map_one' := by rw [map_one, Matrix.one_apply_eq, map_one]
  map_mul' a b := by
    rw [map_mul, Matrix.mul_apply, map_sum, Finset.sum_eq_single_of_mem _ (Finset.mem_univ _),
      map_mul]
    exact fun Z _ hZ => by rw [map_mul, constantCoeff_sourceRep_cupObject θ hZ, zero_mul]
  map_zero' := by rw [map_zero, Matrix.zero_apply, map_zero]
  map_add' a b := by rw [map_add, Matrix.add_apply, map_add]

lemma cupCharacter_apply (a : KLRWAlg θ (structureA n)) :
    cupCharacter θ a = constantCoeff (ρ a (cupObject n) (cupObject n)) := rfl

/-- The character takes the scalar `s` to `s`. -/
lemma cupCharacter_algebraMap (s : S) : cupCharacter θ (algebraMap S _ s) = s := by
  rw [cupCharacter_apply, AlgHom.commutes, Matrix.algebraMap_matrix_apply, ite_eq_left rfl,
    algebraMap_eq, constantCoeff_C]

lemma cupCharacter_idemMorph_cupObject : cupCharacter θ (idemMorph θ (cupObject n)) = 1 := by
  rw [cupCharacter_apply, sourceRep_cupObject_idemMorph, Matrix.single_apply_same, map_one]

lemma cupCharacter_idemMorph_of_ne {Z : KLRWObject (structureA n)} (hZ : Z ≠ cupObject n) :
    cupCharacter θ (idemMorph θ Z) = 0 := by
  rw [cupCharacter_apply, sourceRep_cupObject_idemMorph,
    Matrix.single_apply_of_ne _ _ _ _ _ fun h => hZ h.1, map_zero]

/-- **The character is zero on the two-sided ideal `A f A`** of the violated idempotent. -/
theorem cupCharacter_eq_zero_of_mem {a : KLRWAlg θ (structureA n)} (ha : a ∈ 𝕀) :
    cupCharacter θ a = 0 := by
  refine (TwoSidedIdeal.mem_ker (cupCharacter θ)).1 (TwoSidedIdeal.span_le.2 ?_ ha)
  rw [Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker, violatedIdem, map_sum]
  refine Finset.sum_eq_zero fun Z hZ => cupCharacter_idemMorph_of_ne θ ?_
  rintro rfl
  exact not_isViolated_cupObject (Finset.mem_filter.1 hZ).2

/-! ## The endomorphisms of the cup object modulo `A f A` -/

/-- The endomorphism of the cup object given by a product of polynomials is the product of the
endomorphisms. -/
lemma sourceEquiv_symm_cupObject_mul (p q : MvPolynomial (Fin (n + 1)) S) :
    ((sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)).symm (p * q)).val =
      ((sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)).symm p).val *
        ((sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)).symm q).val := by
  have h := sourceEquiv_mul θ (blackStrands_structureA n)
    ((sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)).symm q)
    ((sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)).symm p)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, transitionPoly,
    orderGauge_before_self, one_mul, ← LinearEquiv.eq_symm_apply] at h
  exact congrArg Subtype.val h.symm

/-- The polynomials whose endomorphism of the cup object lies in the two-sided ideal `A f A` form
an ideal of the polynomial ring. -/
noncomputable def cupPolyIdeal : Ideal (MvPolynomial (Fin (n + 1)) S) where
  carrier := {p | ((sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)).symm
    p).val ∈ 𝕀}
  add_mem' hp hq := by
    rw [Set.mem_ofPred_eq, map_add]
    exact add_mem hp hq
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact zero_mem _
  smul_mem' p q hq := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, sourceEquiv_symm_cupObject_mul]
    exact TwoSidedIdeal.mul_mem_left _ _ _ hq

lemma mem_cupPolyIdeal_iff {p : MvPolynomial (Fin (n + 1)) S} :
    p ∈ cupPolyIdeal θ ↔
      ((sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)).symm p).val ∈ 𝕀 :=
  Iff.rfl

/-- The edge polynomials are endomorphisms of the cup object that lie in `A f A`: they factor
through an object with one reversed edge. -/
lemma edgePoly_mem_cupPolyIdeal (e : Fin (n + 2)) : edgePoly θ e ∈ cupPolyIdeal θ := by
  have hR : reversedEdges (repState {e}) = {e} := reversedEdges_repState_of_card (by simp)
  have h := sourceEquiv_strandMorph_mul_strandMorph θ (blackStrands_structureA n)
    (Y := cupObject n) (M := repState {e}) (N := cupObject n)
  rw [transitionPoly_of_erase θ (e := e) _ (by simp [hR]) (by simp [hR]), reversedEdges_cupObject,
    ite_eq_right (Finset.notMem_empty e)] at h
  rw [mem_cupPolyIdeal_iff, ← h, LinearEquiv.symm_apply_apply]
  dsimp only
  rw [← idemMorph_mul_of_mem _ (strandMorph θ _ (cupObject n) (repState {e})).2]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_right _ _ _
    (idemMorph_mem_span_violatedIdem_of_card_eq_one (by simp [hR])))

variable {θ}

/-- The dots are endomorphisms of the cup object that lie in `A f A`. -/
lemma X_mem_cupPolyIdeal (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (k : Fin (n + 1)) : X k ∈ cupPolyIdeal θ := by
  refine (Ideal.unit_mul_mem_iff_mem _ ((isUnit_edgeHead ht hu k).map C)).1 ?_
  induction k using Fin.induction with
  | zero => exact edgePoly_zero_eq θ ▸ edgePoly_mem_cupPolyIdeal θ 0
  | succ i ih =>
    refine (Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ (C (edgeTail θ i.castSucc))
      ((Ideal.unit_mul_mem_iff_mem _ ((isUnit_edgeHead ht hu _).map C)).1 ih))).1 ?_
    exact edgePoly_succ_castSucc_eq θ i ▸ edgePoly_mem_cupPolyIdeal θ _

/-- Modulo the ideal `cupPolyIdeal` every polynomial is its constant coefficient. -/
lemma sub_C_constantCoeff_mem_cupPolyIdeal (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (p : MvPolynomial (Fin (n + 1)) S) : p - C (constantCoeff p) ∈ cupPolyIdeal θ := by
  induction p using MvPolynomial.induction_on with
  | C s => simp
  | add p q hp hq =>
    rw [map_add, C_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p k _ =>
    rw [map_mul, constantCoeff_X, mul_zero, C_0, sub_zero]
    exact Ideal.mul_mem_left _ _ (X_mem_cupPolyIdeal ht hu k)

/-- **Modulo `A f A` every endomorphism of the cup object is a multiple of the identity.** -/
theorem exists_sub_mul_idemMorph_mem (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    {z : KLRWAlg θ (structureA n)} (hz : z ∈ klrwHom θ (cupObject n) (cupObject n)) :
    ∃ s : S, z - algebraMap S (KLRWAlg θ (structureA n)) s * idemMorph θ (cupObject n) ∈ 𝕀 := by
  let φ := sourceEquiv θ (blackStrands_structureA n) (cupObject n) (cupObject n)
  have h := sub_C_constantCoeff_mem_cupPolyIdeal ht hu (φ ⟨z, hz⟩)
  have h1 : φ.symm 1 = ⟨idemMorph θ (cupObject n), idemMorph_mem_klrwHom⟩ :=
    φ.symm_apply_eq.2 (sourceEquiv_idemMorph θ _ _).symm
  rw [mem_cupPolyIdeal_iff, map_sub, LinearEquiv.symm_apply_apply, C_eq_smul_one, map_smul,
    h1] at h
  refine ⟨constantCoeff (φ ⟨z, hz⟩), ?_⟩
  rw [← Algebra.smul_def]
  exact h

/-! ## The cup module at the objects -/

variable (θ) in
/-- The class of `a * e_X`, for the cup object `X`, as an element of the cup module `L`. -/
noncomputable def cupClass (a : KLRWAlg θ (structureA n)) : 𝕃 :=
  a • ⟨_, Submodule.mem_span_singleton_self _⟩

lemma exists_cupClass_eq (l : 𝕃) : ∃ a, cupClass θ a = l := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 l.2
  exact ⟨a, Subtype.ext ha⟩

lemma smul_cupClass (b a : KLRWAlg θ (structureA n)) : b • cupClass θ a = cupClass θ (b * a) :=
  (mul_smul b a _).symm

/-- Two elements have the same class in the cup module exactly if their difference,
multiplied by `e_X`, lies in `A f A`. -/
lemma cupClass_eq_iff {a b : KLRWAlg θ (structureA n)} :
    cupClass θ a = cupClass θ b ↔ (a - b) * idemMorph θ (cupObject n) ∈ 𝕀 := by
  rw [Subtype.ext_iff, sub_mul, ← TwoSidedIdeal.mem_asIdeal, ← Submodule.Quotient.eq]
  rfl

/-- Multiplication by `e_X` on the right does not change the class in the cup module. -/
lemma cupClass_mul_idemMorph (a : KLRWAlg θ (structureA n)) :
    cupClass θ (a * idemMorph θ (cupObject n)) = cupClass θ a := by
  rw [cupClass_eq_iff, sub_mul, mul_assoc, (isIdempotentElem_idemMorph _).eq, sub_self]
  exact zero_mem _

/-- Every morphism from an object other than the cup object to the cup object lies in
`A f A`. -/
lemma idemMorph_mul_mul_idemMorph_mem_of_ne (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) {M : KLRWObject (structureA n)} (hM : M ≠ cupObject n)
    (a : KLRWAlg θ (structureA n)) :
    idemMorph θ M * a * idemMorph θ (repState (∅ : Finset (Fin (n + 2)))) ∈ 𝕀 :=
  idemMorph_mul_mul_idemMorph_mem_of_isExactInDegree_zero
    (T := cupComplex θ (edgeCoeff θ) (sum_edgeCoeff_mul_edgePoly θ)) (a₀ := ⟨(∅, 0), Nat.zero_le _⟩)
    (fun a b ha _ => cupDiff_val_mem_span_violatedIdem θ _ a b ha)
    (isExactInDegree_zero_cupComplex_of_ne θ _ _ (isUnit_edgeCoeff ht hu) hM) rfl rfl a

/-- **The idempotents of the objects other than the cup object act by zero on the cup
module.** -/
theorem idemMorph_smul_eq_zero (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    {M : KLRWObject (structureA n)} (hM : M ≠ cupObject n) (l : 𝕃) : idemMorph θ M • l = 0 := by
  obtain ⟨a, rfl⟩ := exists_cupClass_eq l
  rw [smul_cupClass, ← zero_smul (KLRWAlg θ (structureA n)) (cupClass θ 1), smul_cupClass,
    zero_mul, cupClass_eq_iff, sub_zero, ← repState_empty]
  exact idemMorph_mul_mul_idemMorph_mem_of_ne ht hu hM a

variable (θ) in
/-- The additive map from `S` to the cup module that takes `s` to `s` times the class of
`e_X`. -/
noncomputable def cupScalarHom : S →+ 𝕃 where
  toFun s := cupClass θ (algebraMap S _ s)
  map_zero' := by rw [map_zero]; exact zero_smul _ _
  map_add' s s' := by rw [map_add]; exact add_smul _ _ _

lemma cupScalarHom_apply (s : S) : cupScalarHom θ s = cupClass θ (algebraMap S _ s) := rfl

/-- **The class of `e_X` is not a torsion element**: `s • e_X ∈ A f A` implies `s = 0`. -/
theorem cupScalarHom_injective : Function.Injective (cupScalarHom θ) := fun s s' h => by
  have h0 := cupCharacter_eq_zero_of_mem θ (cupClass_eq_iff.1 h)
  rwa [map_mul, map_sub, cupCharacter_idemMorph_cupObject, mul_one, cupCharacter_algebraMap,
    cupCharacter_algebraMap, sub_eq_zero] at h0

/-- The multiples of the class of `e_X` are fixed by `e_X`. -/
lemma idemMorph_smul_cupScalarHom (s : S) :
    idemMorph θ (cupObject n) • cupScalarHom θ s = cupScalarHom θ s := by
  rw [cupScalarHom_apply, smul_cupClass, ← Algebra.commutes, cupClass_mul_idemMorph]

/-- Every element of the cup module that is fixed by `e_X` is a multiple of the class of
`e_X`. -/
lemma exists_cupScalarHom_eq (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (l : 𝕃)
    (hl : idemMorph θ (cupObject n) • l = l) : ∃ s, cupScalarHom θ s = l := by
  obtain ⟨a, rfl⟩ := exists_cupClass_eq l
  obtain ⟨s, hs⟩ := exists_sub_mul_idemMorph_mem ht hu
    (idemMorph_mul_mul_idemMorph_mem_klrwHom (cupObject n) (cupObject n) a)
  refine ⟨s, Eq.symm ?_⟩
  rwa [← hl, smul_cupClass, cupScalarHom_apply, cupClass_eq_iff, sub_mul]

/-! ## The maps from the projective modules to the cup module -/

/-- The idempotent of a summand is the idempotent of its object. -/
lemma leftIdem_cupComplex {c : Fin (n + 2) → S} {hc : ∑ e, C (c e) * edgePoly θ e = 0}
    (a : CupIndex n) : leftIdem (cupComplex θ c hc) a = idemMorph θ (repState a.1.1) :=
  leftIdem_eq_idemMorph (T := cupComplex θ c hc) rfl

/-- The idempotent of a summand other than those at the cup object acts by zero on the cup
module. -/
lemma leftIdem_cupComplex_smul_eq_zero (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    {c : Fin (n + 2) → S} {hc : ∑ e, C (c e) * edgePoly θ e = 0} {a : CupIndex n}
    (ha : a.1.1 ≠ ∅) (l : 𝕃) : leftIdem (cupComplex θ c hc) a • l = 0 :=
  (congrArg (· • l) (leftIdem_cupComplex a)).trans
    (idemMorph_smul_eq_zero ht hu (mt (repState_eq_cupObject_iff a).1 ha) l)

/-- The idempotent of a summand `(∅, j)` is the idempotent of the cup object. -/
lemma leftIdem_cupComplex_empty {c : Fin (n + 2) → S} {hc : ∑ e, C (c e) * edgePoly θ e = 0}
    {j : ℕ} (hj : (∅ : Finset (Fin (n + 2))).card + j ≤ n + 1) :
    leftIdem (cupComplex θ c hc) ⟨(∅, j), hj⟩ = idemMorph θ (cupObject n) :=
  (leftIdem_cupComplex _).trans (congrArg _ repState_empty)

/-- **`Hom_A(P_{2j}, L)` is `S`** for `j ≤ n + 1`. -/
theorem nonempty_leftModuleHom_addEquiv (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    {c : Fin (n + 2) → S} (hc : ∑ e, C (c e) * edgePoly θ e = 0) {j : ℕ} (hj : j ≤ n + 1) :
    Nonempty ((leftModule (cupComplex θ c hc) (2 * j) →ₗ[KLRWAlg θ (structureA n)] 𝕃) ≃+ S) := by
  have hj' : (∅ : Finset (Fin (n + 2))).card + j ≤ n + 1 := by simpa using hj
  let a₀ : CupIndex n := ⟨(∅, j), hj'⟩
  have hdeg₀ : a₀.1.1.card + 2 * a₀.1.2 = 2 * j := by simp [a₀]
  refine ⟨(AddEquiv.ofBijective _ (leftModuleHomOf_comp_bijective
    (T := cupComplex θ c hc) (a₀ := a₀) hdeg₀
    (fun a hdeg hne => leftIdem_cupComplex_smul_eq_zero ht hu fun ha => hne ?_)
    (cupScalarHom_injective (θ := θ)) (fun s => ?_) fun l hl => ?_)).symm⟩
  · change a.1.1.card + 2 * a.1.2 = 2 * j at hdeg
    rw [ha, Finset.card_empty] at hdeg
    exact Subtype.ext (Prod.ext ha (show a.1.2 = j by omega))
  · exact (congrArg (· • _) (leftIdem_cupComplex_empty hj')).trans (idemMorph_smul_cupScalarHom s)
  · exact exists_cupScalarHom_eq ht hu l
      ((congrArg (· • l) (leftIdem_cupComplex_empty hj')).symm.trans hl)

/-- **`Hom_A(P_k, L)` is zero** unless `k` is even and at most `2 (n + 1)`. -/
theorem subsingleton_leftModuleHom (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    {c : Fin (n + 2) → S} (hc : ∑ e, C (c e) * edgePoly θ e = 0) {k : ℕ}
    (hk : ¬ (Even k ∧ k ≤ 2 * (n + 1))) :
    Subsingleton (leftModule (cupComplex θ c hc) k →ₗ[KLRWAlg θ (structureA n)] 𝕃) := by
  refine subsingleton_of_forall_eq 0 (leftModuleHom_eq_zero fun a hdeg =>
    leftIdem_cupComplex_smul_eq_zero ht hu fun ha => hk ?_)
  have ha' := a.2
  change a.1.1.card + 2 * a.1.2 = k at hdeg
  rw [ha, Finset.card_empty] at hdeg
  exact ⟨⟨a.1.2, by omega⟩, by omega⟩

/-! ## The extensions -/

variable (θ)

/-- The additive equivalence of `Hom_A(P_k, L)` and `Ext^k_A(L, L)`, for the modules `P_k` of the
projective resolution of the cup module `L`: a map is sent to its class. -/
noncomputable def leftModuleHomEquivExt (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (k : ℕ) :
    (leftModule (cupComplex θ (edgeCoeff θ) (sum_edgeCoeff_mul_edgePoly θ)) k
        →ₗ[KLRWAlg θ (structureA n)] 𝕃) ≃+
      Abelian.Ext.{u} (ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃)
        (ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃) k :=
  ModuleCat.homAddEquiv.symm.trans
    (AddEquiv.ofBijective (AddMonoidHom.mk' (fun f => (projectiveResolution θ ht hu).extMk f
        (k + 1) rfl (projectiveResolution_d_comp_eq_zero θ ht hu _ _ f)) fun _ _ =>
          (ProjectiveResolution.add_extMk _ _ _ _ rfl _ _).symm)
      (projectiveResolution_extMk_bijective θ ht hu k))

/-- **`Ext^{2j}_A(L, L)` is `S`** for `j ≤ n + 1`: the extensions of the cup module of
`sl_{n+2}` and `ω₁` by itself, in the even degrees up to `2 (n + 1)`. -/
theorem nonempty_ext_addEquiv (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) {j : ℕ}
    (hj : j ≤ n + 1) :
    Nonempty (Abelian.Ext.{u} (ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃)
      (ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃) (2 * j) ≃+ S) :=
  (nonempty_leftModuleHom_addEquiv ht hu _ hj).map
    (leftModuleHomEquivExt θ ht hu (2 * j)).symm.trans

/-- **`Ext^k_A(L, L)` is zero** unless `k` is even and at most `2 (n + 1)`. -/
theorem subsingleton_ext (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) {k : ℕ}
    (hk : ¬ (Even k ∧ k ≤ 2 * (n + 1))) :
    Subsingleton (Abelian.Ext.{u} (ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃)
      (ModuleCat.of (KLRWAlg θ (structureA n)) 𝕃) k) :=
  have := subsingleton_leftModuleHom ht hu (sum_edgeCoeff_mul_edgePoly θ) hk
  (leftModuleHomEquivExt θ ht hu k).symm.subsingleton

end KLRW.SlOmega1
