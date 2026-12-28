/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.HomFrom
public import KLRW.SlOmega1.EdgePoly
public import KLRW.SlOmega1.Model

/-! # The complex that resolves the cup module for `sl_{n+2}` and `ω₁`

For the KLRW structure `structureA n` of `KLRW/SlOmega1/Structure.lean` this file defines a
complex `cupComplex θ c hc` of projective modules over the KLRW algebra, for all `n` at once. Its
summands are the pairs `(R, j)` of a set `R` of edges of the path of strands and a number `j`
with `|R| + j ≤ n + 1`. The summand `(R, j)` has homological degree `|R| + 2 j` and is the
projective module of an object `repState R` whose set of reversed edges is `R`. The differential
has the components

* `(R, j) ⟶ (R ∖ {e}, j)` for `e ∈ R`, and
* `(R, j) ⟶ (R ∪ {e}, j - 1)` for `e ∉ R` and `0 < j`, with the coefficient `c e`,

each given, up to a Koszul sign, by the diagram between the two objects without double
crossings (`KLRW.strandMorph`). It squares to zero if `∑ e, c e * edgePoly θ e = 0`.

The morphisms from an object `Y` into a summand are the polynomials in the dots
(`KLRW.sourceEquiv`), and composition with a component of the differential multiplies by a
product of edge polynomials (`KLRW.SlOmega1.transitionPoly_of_erase`). So the complex of the
morphisms from `Y` into `cupComplex` is the commutative model of `KLRW/SlOmega1/Model.lean`, for
the families `lowerPoly θ Y` and `raisePoly θ Y` of polynomials
(`KLRW.SlOmega1.polyFamily_homD`).

## Main definitions

* `KLRW.SlOmega1.CupIndex n`: the summands.
* `KLRW.SlOmega1.cupDiff θ c a b`: the components of the differential.
* `KLRW.SlOmega1.polyFamily θ Y`, `KLRW.SlOmega1.familyOfPoly θ Y`: the passage between the
  families of morphisms from `Y` into the summands and the functions of the model.
* `KLRW.SlOmega1.onFamilies θ Y F`: the operator on these families for an operator of the model.
* `KLRW.SlOmega1.lowerPoly θ Y`, `KLRW.SlOmega1.raisePoly θ Y`: the coefficients of the model
  at `Y`.
* `KLRW.SlOmega1.cupComplex θ c hc`: the complex.

## Main statements

* `KLRW.SlOmega1.polyFamily_sum_comp_cupDiff`, `KLRW.SlOmega1.polyFamily_homD`: the differential
  on the morphisms from `Y` is the differential of the model.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial CategoryTheory

variable {n : ℕ} {S : Type*} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1)))

/-! ## The summands -/

/-- The summands of the complex: the pairs `(R, j)` of a set `R` of edges of the path of strands
and a number `j` with `|R| + j ≤ n + 1`. -/
abbrev CupIndex (n : ℕ) : Type :=
  {p : Finset (Fin (n + 2)) × ℕ // p.1.card + p.2 ≤ n + 1}

instance (n : ℕ) : Fintype (CupIndex n) :=
  Fintype.subtype ((Finset.univ ×ˢ Finset.range (n + 2)).filter fun p => p.1.card + p.2 ≤ n + 1)
    fun p => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
        true_and, and_iff_right_iff_imp]
      omega

/-- The object of a summand: an object whose set of reversed edges is the set of the summand. -/
noncomputable abbrev summandObj (a : CupIndex n) : KLRWCat θ (structureA n) :=
  KLRWCat.of θ (repState a.1.1)

/-- The set of reversed edges of the object of the summand `(R, j)` is `R`. -/
lemma reversedEdges_repState_cupIndex (a : CupIndex n) :
    reversedEdges (repState a.1.1) = a.1.1 :=
  reversedEdges_repState_of_card (le_of_add_le_left a.2)

/-- The only summand of degree zero is the pair of the empty set and the number zero. -/
lemma cupIndex_deg_eq_zero_iff (a : CupIndex n) :
    a.1.1.card + 2 * a.1.2 = 0 ↔ a = ⟨(∅, 0), Nat.zero_le _⟩ := by
  simp [Subtype.ext_iff, Prod.ext_iff]

/-! ## The differential -/

/-- The scalar of the component of the differential from the pair `p` to the pair `q`: a Koszul
sign if `q` is `p` with an edge removed from the set, the coefficient `c e` times a Koszul sign
if `q` is `p` with the edge `e` added and the number lowered by one, and `0` otherwise. -/
noncomputable def cupScalar (c : Fin (n + 2) → S) (p q : Finset (Fin (n + 2)) × ℕ) : S :=
  ∑ e, ((if e ∈ p.1 ∧ q = (p.1.erase e, p.2) then ((Finset.koszulSign e q.1 : ℤ) : S) else 0) +
    if e ∉ p.1 ∧ q.1 = insert e p.1 ∧ q.2 + 1 = p.2 then c e * ((Finset.koszulSign e p.1 : ℤ) : S)
    else 0)

/-- A component of the differential with a scalar other than `0` removes a reversed edge, or adds
one and lowers the number by one. -/
lemma exists_edge_of_cupScalar_ne_zero {c : Fin (n + 2) → S} {p q : Finset (Fin (n + 2)) × ℕ}
    (h : cupScalar c p q ≠ 0) :
    ∃ e, e ∈ p.1 ∧ q = (p.1.erase e, p.2) ∨ e ∉ p.1 ∧ q.1 = insert e p.1 ∧ q.2 + 1 = p.2 := by
  contrapose! h
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [ite_eq_right fun h' => (h e).1 h'.1 h'.2,
    ite_eq_right fun h' => (h e).2 h'.1 h'.2.1 h'.2.2, add_zero]

/-- The scalar of a component vanishes unless the component lowers the degree by one. -/
lemma cupScalar_eq_zero (c : Fin (n + 2) → S) {p q : Finset (Fin (n + 2)) × ℕ}
    (h : p.1.card + 2 * p.2 ≠ q.1.card + 2 * q.2 + 1) : cupScalar c p q = 0 := by
  by_contra h0
  obtain ⟨e, ⟨he, rfl⟩ | ⟨he, hq, hj⟩⟩ := exists_edge_of_cupScalar_ne_zero h0
  · have := Finset.card_erase_add_one he
    dsimp only at h
    omega
  · rw [hq, Finset.card_insert_of_notMem he] at h
    omega

/-- The component of the differential from the summand `a` to the summand `b`: its scalar times
the diagram between the two objects without double crossings. -/
noncomputable def cupDiff (c : Fin (n + 2) → S) (a b : CupIndex n) :
    summandObj θ a ⟶ summandObj θ b :=
  cupScalar c a.1 b.1 •
    (strandMorph θ (blackStrands_structureA n) (repState a.1.1) (repState b.1.1) :
      summandObj θ a ⟶ summandObj θ b)

/-! ## Families of morphisms and the model -/

variable (Y : KLRWObject (structureA n))

/-- The morphisms of the KLRW category from `Y` to `M` as polynomials: `KLRW.sourceEquiv` with the
morphisms of the category as its domain. -/
noncomputable def homPoly (M : KLRWObject (structureA n)) :
    (KLRWCat.of θ Y ⟶ KLRWCat.of θ M) ≃ₗ[S] MvPolynomial (Fin (n + 1)) S :=
  sourceEquiv θ (blackStrands_structureA n) Y M

/-- Composition with a diagram without double crossings multiplies the polynomial of a morphism
by the transition polynomial. -/
lemma homPoly_comp_strandMorph {M N : KLRWObject (structureA n)}
    (x : KLRWCat.of θ Y ⟶ KLRWCat.of θ M) :
    homPoly θ Y N (x ≫ (strandMorph θ (blackStrands_structureA n) M N :
      KLRWCat.of θ M ⟶ KLRWCat.of θ N)) = transitionPoly θ Y M N * homPoly θ Y M x :=
  sourceEquiv_strandMorph_mul θ (blackStrands_structureA n) x

/-- The polynomials of a family of morphisms from `Y` into the summands, as a function on all
pairs `(R, j)`: zero at the pairs that are not summands. -/
noncomputable def polyFamily :
    (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) →ₗ[S]
      (Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S) where
  toFun z p :=
    if h : p.1.card + p.2 ≤ n + 1 then
      homPoly θ Y (repState p.1) (z ⟨p, h⟩)
    else 0
  map_add' z w := by
    funext p
    by_cases h : p.1.card + p.2 ≤ n + 1
    · simp only [Pi.add_apply, dite_eq_left h, map_add]
    · simp only [Pi.add_apply, dite_eq_right h, add_zero]
  map_smul' r z := by
    funext p
    by_cases h : p.1.card + p.2 ≤ n + 1
    · simp only [Pi.smul_apply, dite_eq_left h, map_smul, RingHom.id_apply]
    · simp only [Pi.smul_apply, dite_eq_right h, smul_zero]

lemma polyFamily_apply (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) (a : CupIndex n) :
    polyFamily θ Y z a.1 = homPoly θ Y (repState a.1.1) (z a) :=
  dite_eq_left a.2

lemma isTruncated_polyFamily (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    Model.IsTruncated (n + 1) (polyFamily θ Y z) :=
  fun _ hp => dite_eq_right (not_le.2 hp)

/-- The family of morphisms from `Y` into the summands with given polynomials. -/
noncomputable def familyOfPoly :
    (Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S) →ₗ[S]
      (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) where
  toFun x a := (homPoly θ Y (repState a.1.1)).symm (x a.1)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r _ := funext fun a => map_smul (homPoly θ Y (repState a.1.1)).symm r _

lemma familyOfPoly_apply (x : Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S)
    (a : CupIndex n) : familyOfPoly θ Y x a = (homPoly θ Y (repState a.1.1)).symm (x a.1) :=
  rfl

@[simp] lemma familyOfPoly_polyFamily (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    familyOfPoly θ Y (polyFamily θ Y z) = z := by
  funext a
  rw [familyOfPoly_apply, polyFamily_apply, LinearEquiv.symm_apply_apply]

lemma polyFamily_familyOfPoly {x : Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S}
    (hx : Model.IsTruncated (n + 1) x) : polyFamily θ Y (familyOfPoly θ Y x) = x := by
  funext p
  by_cases h : p.1.card + p.2 ≤ n + 1
  · rw [polyFamily_apply θ Y _ ⟨p, h⟩, familyOfPoly_apply, LinearEquiv.apply_symm_apply]
  · rw [isTruncated_polyFamily θ Y _ p (not_le.1 h), hx p (not_le.1 h)]

lemma polyFamily_injective : Function.Injective (polyFamily θ Y) :=
  Function.LeftInverse.injective (familyOfPoly_polyFamily θ Y)

/-- The operator on the families of morphisms from `Y` into the summands that corresponds to the
operator `F` on the functions of the model. -/
noncomputable def onFamilies
    (F : (Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S) →ₗ[MvPolynomial (Fin (n + 1)) S]
      (Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S)) :
    (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) →ₗ[S]
      (∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :=
  familyOfPoly θ Y ∘ₗ F.restrictScalars S ∘ₗ polyFamily θ Y

/-- An operator on the functions of the model that preserves the truncated functions describes the
corresponding operator on the families of morphisms. -/
lemma polyFamily_onFamilies
    {F : (Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S) →ₗ[MvPolynomial (Fin (n + 1)) S]
      (Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S)}
    (hF : ∀ x, Model.IsTruncated (n + 1) x → Model.IsTruncated (n + 1) (F x))
    (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    polyFamily θ Y (onFamilies θ Y F z) = F (polyFamily θ Y z) :=
  polyFamily_familyOfPoly θ Y (hF _ (isTruncated_polyFamily θ Y z))

open Classical in
/-- The coefficient at `Y` of the components of the differential that remove the edge `e`: the
edge polynomial, or `1` if `e` is reversed in `Y`. -/
noncomputable def lowerPoly (e : Fin (n + 2)) : MvPolynomial (Fin (n + 1)) S :=
  if e ∈ reversedEdges Y then 1 else edgePoly θ e

open Classical in
/-- The coefficient at `Y` of the components of the differential that add the edge `e`: the
edge polynomial if `e` is reversed in `Y`, and `1` otherwise. -/
noncomputable def raisePoly (e : Fin (n + 2)) : MvPolynomial (Fin (n + 1)) S :=
  if e ∈ reversedEdges Y then edgePoly θ e else 1

lemma lowerPoly_mul_raisePoly (e : Fin (n + 2)) :
    lowerPoly θ Y e * raisePoly θ Y e = edgePoly θ e := by
  unfold lowerPoly raisePoly
  split_ifs <;> simp

/-- The polynomial of the composite of a family with the differential, as a sum over the
summands. -/
lemma polyFamily_sum_comp_cupDiff_apply (c : Fin (n + 2) → S)
    (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) (b : CupIndex n) :
    polyFamily θ Y (fun b => ∑ a, z a ≫ cupDiff θ c a b) b.1 =
      ∑ a : CupIndex n, C (cupScalar c a.1 b.1) *
        (transitionPoly θ Y (repState a.1.1) (repState b.1.1) * polyFamily θ Y z a.1) := by
  rw [polyFamily_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cupDiff, Linear.comp_smul, map_smul, homPoly_comp_strandMorph, smul_eq_C_mul,
    polyFamily_apply]

/-- A sum over the summands with at most one term, at the pair `p`. The value `v` has to vanish
if `p` is not a summand. -/
lemma sum_cupIndex_ite_eq {A : Type*} [AddCommMonoid A] {p : Finset (Fin (n + 2)) × ℕ}
    {F : CupIndex n → A} {v : A} (h : ∀ a : CupIndex n, a.1 = p → F a = v)
    (h₀ : n + 1 < p.1.card + p.2 → v = 0) : ∑ a, (if a.1 = p then F a else 0) = v := by
  by_cases hp : p.1.card + p.2 ≤ n + 1
  · rw [Finset.sum_eq_single_of_mem ⟨p, hp⟩ (Finset.mem_univ _) fun a _ ha =>
      ite_eq_right fun h' => ha (Subtype.ext h'), ite_eq_left rfl, h _ rfl]
  · rw [h₀ (not_le.1 hp)]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h' => hp (by simpa only [h'] using a.2)

/-- The terms of the differential that remove the edge `e`. -/
lemma sum_lower_eq {x : Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S}
    (hx : Model.IsTruncated (n + 1) x) (b : CupIndex n) (e : Fin (n + 2)) :
    ∑ a : CupIndex n, (if e ∈ a.1.1 ∧ b.1 = (a.1.1.erase e, a.1.2) then
        Finset.koszulSign e b.1.1 • (transitionPoly θ Y (repState a.1.1) (repState b.1.1) * x a.1)
        else 0) =
      if e ∈ b.1.1ᶜ then
        Finset.koszulSign e b.1.1 • (lowerPoly θ Y e * x (insert e b.1.1, b.1.2)) else 0 := by
  by_cases he : e ∈ b.1.1
  · rw [ite_eq_right (by simpa using he)]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => by simp [h.2] at he
  have key (a : CupIndex n) : (e ∈ a.1.1 ∧ b.1 = (a.1.1.erase e, a.1.2)) ↔
      a.1 = (insert e b.1.1, b.1.2) :=
    ⟨fun h => by simp [h.2, Finset.insert_erase h.1], fun h => by simp [h, he]⟩
  simp only [key, Finset.mem_compl, he, not_false_eq_true, ite_true]
  refine sum_cupIndex_ite_eq (fun a ha => ?_) fun h => by rw [hx _ h, mul_zero, smul_zero]
  have hR := reversedEdges_repState_cupIndex a
  rw [transitionPoly_of_erase θ (e := e) Y, ha, lowerPoly]
  · rw [hR, ha]
    simp
  · rw [reversedEdges_repState_cupIndex, hR, ha, Finset.erase_insert he]

/-- For `e ∈ q.1`: the pair `q` is the pair `p` with the edge `e` added and the number lowered by
one if and only if `p` is `q` with `e` removed and the number raised by one. -/
lemma notMem_and_eq_insert_iff {p q : Finset (Fin (n + 2)) × ℕ} {e : Fin (n + 2)}
    (he : e ∈ q.1) :
    (e ∉ p.1 ∧ q.1 = insert e p.1 ∧ q.2 + 1 = p.2) ↔ p = (q.1.erase e, q.2 + 1) :=
  ⟨fun h => by simp [h.2.1, h.2.2, Finset.erase_insert h.1],
    fun h => by simp [h, Finset.insert_erase he]⟩

/-- The terms of the differential that add the edge `e`. -/
lemma sum_raise_eq (x : Finset (Fin (n + 2)) × ℕ → MvPolynomial (Fin (n + 1)) S)
    (r : MvPolynomial (Fin (n + 1)) S) (b : CupIndex n) (e : Fin (n + 2)) :
    ∑ a : CupIndex n, (if e ∉ a.1.1 ∧ b.1.1 = insert e a.1.1 ∧ b.1.2 + 1 = a.1.2 then
        Finset.koszulSign e a.1.1 •
          (r * (transitionPoly θ Y (repState a.1.1) (repState b.1.1) * x a.1)) else 0) =
      if e ∈ b.1.1 then Finset.koszulSign e (b.1.1.erase e) •
        (r * raisePoly θ Y e * x (b.1.1.erase e, b.1.2 + 1)) else 0 := by
  by_cases he : e ∈ b.1.1
  swap
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => by simp [h.2.1] at he
  simp only [notMem_and_eq_insert_iff he, he, ite_true]
  have hc := Finset.card_erase_add_one he
  refine sum_cupIndex_ite_eq (fun a ha => ?_) fun h => absurd b.2 (by dsimp only at h; omega)
  have hR := reversedEdges_repState_cupIndex a
  rw [transitionPoly_of_insert θ (e := e) Y, ha, raisePoly, mul_assoc]
  · rw [hR, ha]
    simp
  · rw [reversedEdges_repState_cupIndex, hR, ha, Finset.insert_erase he]

/-- The scalar of a component acts on a polynomial as the sum over the edges of its two terms. -/
lemma C_cupScalar_mul (c : Fin (n + 2) → S) (p q : Finset (Fin (n + 2)) × ℕ)
    (f : MvPolynomial (Fin (n + 1)) S) :
    C (cupScalar c p q) * f =
      ∑ e, ((if e ∈ p.1 ∧ q = (p.1.erase e, p.2) then Finset.koszulSign e q.1 • f else 0) +
        if e ∉ p.1 ∧ q.1 = insert e p.1 ∧ q.2 + 1 = p.2 then
          Finset.koszulSign e p.1 • (C (c e) * f) else 0) := by
  rw [cupScalar, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [map_add, add_mul, apply_ite C, map_zero, ite_mul, zero_mul, map_mul, map_intCast,
    zsmul_eq_mul, mul_left_comm, mul_assoc]

/-- **The differential on the morphisms from `Y` is the differential of the model.** -/
theorem polyFamily_sum_comp_cupDiff (c : Fin (n + 2) → S)
    (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    polyFamily θ Y (fun b => ∑ a, z a ≫ cupDiff θ c a b) =
      Model.diff (lowerPoly θ Y) (raisePoly θ Y) (fun e => C (c e)) (polyFamily θ Y z) := by
  have hx := isTruncated_polyFamily θ Y z
  funext p
  by_cases h : p.1.card + p.2 ≤ n + 1
  · rw [polyFamily_sum_comp_cupDiff_apply θ Y c z ⟨p, h⟩, Model.diff_apply]
    simp only [C_cupScalar_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, sum_lower_eq θ Y hx ⟨p, h⟩, sum_raise_eq θ Y _ _ ⟨p, h⟩,
      Finset.sum_ite_mem, Finset.univ_inter]
  · rw [isTruncated_polyFamily θ Y _ p (not_le.1 h), Model.isTruncated_diff _ _ _ hx p (not_le.1 h)]

/-- The composite of a family of morphisms from `Y` with the differential twice is zero. -/
lemma sum_comp_cupDiff_sum_comp_cupDiff {c : Fin (n + 2) → S}
    (hc : ∑ e, C (c e) * edgePoly θ e = 0) (z : ∀ a : CupIndex n, KLRWCat.of θ Y ⟶ summandObj θ a) :
    (fun b => ∑ a', (∑ a, z a ≫ cupDiff θ c a a') ≫ cupDiff θ c a' b) = 0 := by
  refine polyFamily_injective θ Y ?_
  rw [polyFamily_sum_comp_cupDiff θ Y c fun a' => ∑ a, z a ≫ cupDiff θ c a a',
    polyFamily_sum_comp_cupDiff, map_zero, Model.diff_diff]
  simpa only [lowerPoly_mul_raisePoly] using hc

/-- Composing the family that is the identity at the summand `a` with the differential gives
the components of the differential from `a`. -/
lemma sum_single_id_comp_cupDiff (c : Fin (n + 2) → S) (a a' : CupIndex n) :
    ∑ d, (Pi.single a (𝟙 (summandObj θ a)) : ∀ d : CupIndex n, summandObj θ a ⟶ summandObj θ d) d ≫
      cupDiff θ c d a' = cupDiff θ c a a' := by
  rw [Fintype.sum_eq_single a fun d hd => by rw [Pi.single_eq_of_ne hd, Limits.zero_comp],
    Pi.single_eq_same, Category.id_comp]

/-- The matrix of the components of the differential squares to zero. -/
lemma sum_cupDiff_comp_cupDiff {c : Fin (n + 2) → S} (hc : ∑ e, C (c e) * edgePoly θ e = 0)
    (a b : CupIndex n) : ∑ a', cupDiff θ c a a' ≫ cupDiff θ c a' b = 0 := by
  have h := congrFun (sum_comp_cupDiff_sum_comp_cupDiff θ (repState a.1.1) hc
    (Pi.single a (𝟙 (summandObj θ a)))) b
  simp only [sum_single_id_comp_cupDiff] at h
  exact h

/-! ## The complex -/

/-- **The complex that resolves the cup module for `sl_{n+2}` and `ω₁`**, for coefficients `c`
with `∑ e, c e * edgePoly θ e = 0`. -/
noncomputable def cupComplex (c : Fin (n + 2) → S) (hc : ∑ e, C (c e) * edgePoly θ e = 0) :
    IdempotentSumComplex (KLRWCat θ (structureA n)) where
  ι := CupIndex n
  deg a := a.1.1.card + 2 * a.1.2
  obj := summandObj θ
  idem a := 𝟙 _
  idem_idem a := Category.id_comp _
  d := cupDiff θ c
  d_eq_zero a b h := by rw [cupDiff, cupScalar_eq_zero c h, zero_smul]
  idem_comp_d a b := Category.id_comp _
  d_comp_idem a b := Category.comp_id _
  sum_d_comp_d := sum_cupDiff_comp_cupDiff θ hc

variable (c : Fin (n + 2) → S) (hc : ∑ e, C (c e) * edgePoly θ e = 0)

@[simp] lemma cupComplex_deg (a : CupIndex n) :
    (cupComplex θ c hc).deg a = a.1.1.card + 2 * a.1.2 :=
  rfl

@[simp] lemma cupComplex_d (a b : CupIndex n) : (cupComplex θ c hc).d a b = cupDiff θ c a b :=
  rfl

/-- The differential of the complex of morphisms from `Y` is the differential of the model. -/
theorem polyFamily_homD (z : (cupComplex θ c hc).HomFrom (KLRWCat.of θ Y)) :
    polyFamily θ Y ((cupComplex θ c hc).homD S (KLRWCat.of θ Y) z) =
      Model.diff (lowerPoly θ Y) (raisePoly θ Y) (fun e => C (c e)) (polyFamily θ Y z) :=
  polyFamily_sum_comp_cupDiff θ Y c z

/-- The idempotents of the complex are identities. -/
@[simp] lemma homIdem_cupComplex (z : (cupComplex θ c hc).HomFrom (KLRWCat.of θ Y)) :
    (cupComplex θ c hc).homIdem S (KLRWCat.of θ Y) z = z :=
  funext fun a => Category.comp_id (z a)

/-- The polynomials of a family of morphisms of degree `k` are concentrated in degree `k`. -/
lemma isConcentrated_polyFamily_homRestrict (k : ℕ)
    (z : (cupComplex θ c hc).HomFrom (KLRWCat.of θ Y)) :
    Model.IsConcentrated k
      (polyFamily θ Y ((cupComplex θ c hc).homRestrict S (KLRWCat.of θ Y) k z)) := by
  intro p hp
  by_cases h : p.1.card + p.2 ≤ n + 1
  · refine (polyFamily_apply θ Y _ ⟨p, h⟩).trans ?_
    rw [IdempotentSumComplex.homRestrict_apply_of_ne z (a := ⟨p, h⟩) hp]
    exact map_zero (homPoly θ Y (repState p.1))
  · exact isTruncated_polyFamily θ Y _ p (not_le.1 h)

end KLRW.SlOmega1
