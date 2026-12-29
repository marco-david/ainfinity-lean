/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Marco David
-/
module

public import KLRW.ForMathlib.TruncatedPolynomial
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! # The Yoneda algebra of an object

For an object `X` of an abelian category, the groups `Ext X X n` form a graded ring under the Yoneda
product, so that `⨁ n, Ext X X n` is a ring. It is an algebra over `R` if the category is linear
over a commutative ring `R`. This file defines these structures, and gives a criterion for the
Yoneda algebra to be a truncated polynomial ring in one class. It does not mention anything specific
to KLRW algebras and is a candidate for Mathlib.

**The order of the product** is the order of the composition in diagrams, as for `Ext.comp`: `x * y`
is `x.comp y`, first `x`, then `y`. In degree zero this is the opposite of the ring `End X`, whose
product is the composition of functions.

## Main definitions

* `CategoryTheory.Abelian.Ext.gRing`: the graded ring `Ext X X n`.
* `CategoryTheory.Abelian.Ext.gAlgebra`: the graded algebra `Ext X X n` over `R`, in an `R`-linear
  category.
* `CategoryTheory.Abelian.Ext.truncatedPolynomialAlgEquiv`: the isomorphism of the truncated
  polynomial ring `R[X] / (X ^ (N + 1))` and the Yoneda algebra, for a class `x` whose powers are
  bases of the groups that are not zero.

## Main statements

* `CategoryTheory.Abelian.Ext.of_mul_of`: the product of two homogeneous elements is their Yoneda
  product.

## Provenance

The graded ring is adapted from the library Tau Ceti, https://github.com/TauCetiProject/TauCeti,
commit `871ed0a8330af01ee25c1d395588105c57898a03` (Apache 2.0):

* `gradedMonoid_mk_comp`, `gRing`, `gRing_mul` and `gRing_one` from `gradedMonoid_mk_comp_eq`,
  `gRing`, `gRing_gMul` and `gRing_gOne` in `TauCeti/Algebra/Homology/Ext/Total.lean`;
* the fields `natCast` and `intCast` of `gRing` from `gRingOfMul` in
  `TauCeti/Algebra/DirectSum/Ring.lean`.

Changes: the product and the unit are instances of their own and the other fields are given
directly, instead of through the constructor `gRingOfMul`, and the type `TotalExt X Y` is not used.
The structure of an algebra over `R` and the criterion are not in Tau Ceti.

The file `Total.lean` of Tau Ceti credits in turn `grh-lean`, https://github.com/lsernau/grh-lean,
file `src/Lib/Cohomology/Hodge/CupProduct.lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), and
C. Weibel, *An Introduction to Homological Algebra*, Section 3.4.
-/

@[expose] public section

universe w

open DirectSum

namespace CategoryTheory.Abelian.Ext

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {X Y Z : C} {a b c : ℕ}

/-- The Yoneda product of two classes, as an element of the disjoint union of the groups
`Ext X Z n`, does not depend on the way in which its degree is written. -/
lemma gradedMonoid_mk_comp (x : Ext X Y a) (y : Ext Y Z b) (h : a + b = c) :
    GradedMonoid.mk (A := fun n : ℕ => Ext X Z n) (a + b) (x.comp y rfl) = .mk c (x.comp y h) := by
  subst h
  rfl

/-- The product of the Yoneda ring in the homogeneous components: the product of `x` and `y` is the
Yoneda product `x.comp y`, in the order of the composition in diagrams (first `x`, then `y`). -/
noncomputable instance gMul : GradedMonoid.GMul fun n : ℕ => Ext X X n :=
  ⟨fun x y => x.comp y rfl⟩

/-- The unit of the Yoneda ring is the class of the identity. -/
noncomputable instance gOne : GradedMonoid.GOne fun n : ℕ => Ext X X n :=
  ⟨mk₀ (𝟙 X)⟩

/-- **The Yoneda ring of an object `X`**: the groups `Ext X X n` form a graded ring. The product of
`x` and `y` is the Yoneda product `x.comp y`, in the order of the composition in diagrams (first
`x`, then `y`), and the unit is the class of the identity of `X`. -/
noncomputable instance gRing : GRing fun n : ℕ => Ext X X n where
  mul_zero x := comp_zero x _ _ _ _
  zero_mul y := zero_comp _ _ y _ _
  mul_add x y z := comp_add x y z _
  add_mul x y z := add_comp x y z _
  one_mul x := (gradedMonoid_mk_comp _ x.2 (zero_add x.1)).trans
    (congrArg (GradedMonoid.mk x.1) (mk₀_id_comp x.2))
  mul_one x := congrArg (GradedMonoid.mk x.1) (comp_mk₀_id x.2)
  mul_assoc x y z := (gradedMonoid_mk_comp _ z.2 (add_assoc x.1 y.1 z.1)).trans
    (congrArg (GradedMonoid.mk _) (comp_assoc x.2 y.2 z.2 rfl rfl (add_assoc _ _ _)))
  natCast n := n • mk₀ (𝟙 X)
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • mk₀ (𝟙 X)
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- The product of the graded ring is the Yoneda product, in diagram order. -/
lemma gRing_mul (x : Ext X X a) (y : Ext X X b) :
    GradedMonoid.GMul.mul (A := fun n : ℕ => Ext X X n) x y = x.comp y rfl :=
  rfl

/-- The unit of the graded ring is the class of the identity. -/
lemma gRing_one : GradedMonoid.GOne.one (A := fun n : ℕ => Ext X X n) = mk₀ (𝟙 X) :=
  rfl

/-- **The product of two homogeneous elements** of the Yoneda ring is their Yoneda product, in
diagram order. -/
lemma of_mul_of (x : Ext X X a) (y : Ext X X b) (h : a + b = c) :
    of (fun n : ℕ => Ext X X n) a x * of (fun n : ℕ => Ext X X n) b y =
      of (fun n : ℕ => Ext X X n) c (x.comp y h) := by
  subst h
  exact DirectSum.of_mul_of x y

/-- **Powers in the Yoneda ring.** Let `x` be a class of degree `e` and `y i`, for `i ≤ N`, classes
of degree `e * i`, such that `y 0` is the class of the identity and the product of `x` and `y i` is
`y (i + 1)`. Then `x ^ i = y i`. -/
lemma of_pow {e N : ℕ} {x : Ext X X e} {y : ∀ i ≤ N, Ext X X (e * i)}
    (h0 : y 0 (Nat.zero_le N) = mk₀ (𝟙 X))
    (hy : ∀ i (hi : i + 1 ≤ N), x.comp (y i (Nat.le_of_succ_le hi)) (by ring) = y (i + 1) hi)
    (i : ℕ) (hi : i ≤ N) : of (fun n : ℕ => Ext X X n) e x ^ i = of _ (e * i) (y i hi) := by
  induction i with
  | zero => exact (pow_zero _).trans (congrArg (of (fun n : ℕ => Ext X X n) 0) h0.symm)
  | succ i ih =>
    rw [pow_succ', ih (Nat.le_of_succ_le hi),
      of_mul_of _ _ (show e + e * i = e * (i + 1) by ring), hy i hi]

/-- **The Yoneda algebra of an object `X`** of a linear category over a commutative ring `R`: the
scalar `r` acts as the product with the class of the multiplication by `r` on `X`. -/
noncomputable instance gAlgebra (R : Type*) [CommRing R] [Linear R C] :
    GAlgebra R fun n : ℕ => Ext X X n where
  toFun := AddMonoidHom.mk' (fun r => mk₀ (r • 𝟙 X)) fun r s => by rw [add_smul, mk₀_add]
  map_one := congrArg mk₀ (one_smul R _)
  map_mul r s := congrArg (GradedMonoid.mk 0) (by simp [gRing_mul, mul_smul, smul_comm r s])
  commutes r x := (gradedMonoid_mk_comp (mk₀ (r • 𝟙 X)) x.2 (zero_add x.1)).trans
    (congrArg (GradedMonoid.mk x.1) (show _ = x.2.comp (mk₀ (r • 𝟙 X)) (add_zero x.1) by
      simp [mk₀_smul]))
  smul_def r x := ((gradedMonoid_mk_comp (mk₀ (r • 𝟙 X)) x.2 (zero_add x.1)).trans
    (congrArg (GradedMonoid.mk x.1) (by simp [mk₀_smul]))).symm

variable {R : Type*} [CommRing R] [Linear R C] {e N : ℕ} {x : Ext X X e}
variable {y : ∀ i ≤ N, Ext X X (e * i)}

/-- **A criterion for the Yoneda algebra to be a truncated polynomial ring.** Let `x` be a class of
degree `e > 0` in the Yoneda algebra of `X` over `R`, and `y i`, for `i ≤ N`, classes of degree
`e * i` such that `y 0` is the class of the identity and the product of `x` and `y i` is
`y (i + 1)`. If `y i` is a basis of `Ext X X (e * i)` over `R` for `i ≤ N`, and the groups
`Ext X X k` for the other `k` are zero, then the evaluation of polynomials at `x` is an isomorphism
of `R[X] / (X ^ (N + 1))` and the Yoneda algebra of `X`. -/
noncomputable def truncatedPolynomialAlgEquiv (he : 0 < e) (h0 : y 0 (Nat.zero_le N) = mk₀ (𝟙 X))
    (hy : ∀ i (hi : i + 1 ≤ N), x.comp (y i (Nat.le_of_succ_le hi)) (by ring) = y (i + 1) hi)
    (hbij : ∀ i hi, Function.Bijective fun r : R => r • y i hi)
    (hzero : ∀ k, (∀ i ≤ N, k ≠ e * i) → Subsingleton (Ext X X k)) :
    (Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ (N + 1)}) ≃ₐ[R]
      ⨁ k : ℕ, Ext X X k :=
  DirectSum.truncatedPolynomialAlgEquiv (a := x) he
    (fun i hi => by
      simpa only [of_pow h0 hy i (Nat.le_of_lt_succ hi), of_eq_same] using hbij i _)
    fun k hk => hzero k fun i hi => hk i (Nat.lt_succ_of_le hi)

/-- The isomorphism `truncatedPolynomialAlgEquiv` evaluates a polynomial at `x`. -/
@[simp]
lemma truncatedPolynomialAlgEquiv_mk (he : 0 < e) (h0 : y 0 (Nat.zero_le N) = mk₀ (𝟙 X))
    (hy : ∀ i (hi : i + 1 ≤ N), x.comp (y i (Nat.le_of_succ_le hi)) (by ring) = y (i + 1) hi)
    (hbij : ∀ i hi, Function.Bijective fun r : R => r • y i hi)
    (hzero : ∀ k, (∀ i ≤ N, k ≠ e * i) → Subsingleton (Ext X X k)) (p : Polynomial R) :
    truncatedPolynomialAlgEquiv he h0 hy hbij hzero (Ideal.Quotient.mk _ p) =
      Polynomial.aeval (of (fun n : ℕ => Ext X X n) e x) p :=
  DirectSum.truncatedPolynomialAlgEquiv_mk he _ _ p

end CategoryTheory.Abelian.Ext
