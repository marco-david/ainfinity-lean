/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Deformation.GradedEnd
public import KLRW.Placement.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # The product of two complexes in two windows

Let `β` be a placement of `P₁` and `P₂` in two disjoint windows of `P'`
(`KLRW/Placement/BiPlacement.lean`), and let `M₁` and `M₂` be complexes of formal direct summands of
`P₁` and `P₂`. Their product `β.prod M₁ M₂` is a complex of formal direct summands of `P'`. Its
summands are the pairs `(a₁, a₂)` of summands, in degree `|a₁| + |a₂|`, with the idempotent
`g₁ ⊗ g₂`. Its differential is `d ⊗ 1 + (-1) ^ |a₁| (1 ⊗ d)`: the sign is given by the degree in the
first (left) complex. Here `x ⊗ y` is the product `β.tmul θ x y` of diagrams in the two windows
(`KLRW/Placement/TensorProduct.lean`).

The differential squares to zero because the product of diagrams is multiplicative without signs and
the differential of `M₁` changes the sign `(-1) ^ |a₁|`. In the proof the components of the
differentials are matrices (`KLRW.dMatrix`), and the matrix of the product is a sum of two Kronecker
products.

## Main definitions

* `KLRW.BiPlacement.prod`: the product of two complexes.

## Main statements

* `KLRW.BiPlacement.leftIdem_prod`, `KLRW.BiPlacement.leftComponent_prod`: the matrices of the
  complex of projective left modules of the product.
* `KLRW.BiPlacement.leftD_prod_tmul`: the differential of a product of two tuples (the Leibniz
  rule).
* `KLRW.BiPlacement.prod_map_functor_right`, `KLRW.BiPlacement.prod_map_functor_left`,
  `KLRW.BiPlacement.map_functor_prod`: products and windows inside windows.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n₁ n₂ n₃ n' n'' : ℕ}
variable {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂} {P₃ : KLRWStructure Γ n₃}
variable {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## The matrices of the differential and of the idempotents -/

section Matrix

variable (T : IdempotentSumComplex (KLRWCat θ P₁)) [DecidableEq T.ι]

/-- The diagonal matrix of the idempotents, with a sign (or another integer) for every summand. -/
noncomputable def idemMatrix (ε : T.ι → ℤ) : Matrix T.ι T.ι (KLRWAlg θ P₁) :=
  .diagonal fun a => ε a • (T.idem a).val

lemma dMatrix_mul_idemMatrix_apply (ε : T.ι → ℤ) (b a : T.ι) :
    (dMatrix T * idemMatrix T ε) b a = ε a • (T.d a b).val := by
  rw [idemMatrix, Matrix.mul_diagonal, mul_smul_comm]
  exact congrArg _ (congrArg (·.val) (T.idem_comp_d a b))

lemma idemMatrix_mul_dMatrix_apply (ε : T.ι → ℤ) (b a : T.ι) :
    (idemMatrix T ε * dMatrix T) b a = ε b • (T.d a b).val := by
  rw [idemMatrix, Matrix.diagonal_mul, smul_mul_assoc]
  exact congrArg _ (congrArg (·.val) (T.d_comp_idem a b))

/-- The differential commutes with the idempotents. -/
lemma dMatrix_mul_idemMatrix_one : dMatrix T * idemMatrix T 1 = idemMatrix T 1 * dMatrix T := by
  ext b a
  rw [dMatrix_mul_idemMatrix_apply, idemMatrix_mul_dMatrix_apply, Pi.one_apply, Pi.one_apply]

/-- The differential anticommutes with the signs of the degree. -/
lemma dMatrix_mul_idemMatrix_deg :
    dMatrix T * idemMatrix T (fun a => (-1) ^ T.deg a) =
      -(idemMatrix T (fun a => (-1) ^ T.deg a) * dMatrix T) := by
  ext b a
  rw [Matrix.neg_apply, dMatrix_mul_idemMatrix_apply, idemMatrix_mul_dMatrix_apply]
  by_cases h : T.deg a = T.deg b + 1
  · rw [h, pow_succ, mul_neg_one, neg_smul]
  · rw [T.d_eq_zero a b h, KLRWCat.zero_val, smul_zero, smul_zero, neg_zero]

end Matrix

namespace BiPlacement

variable (β : BiPlacement P₁ P₂ P') (M₁ : IdempotentSumComplex (KLRWCat θ P₁))
  (M₂ : IdempotentSumComplex (KLRWCat θ P₂))

/-- The product of two Kronecker products of matrices with entries in the two algebras. -/
lemma kronecker_tmul_mul {I₁ I₂ I₂' I₂'' : Type*} [Fintype I₁] [Fintype I₂']
    (A B : Matrix I₁ I₁ (KLRWAlg θ P₁)) (A' : Matrix I₂ I₂' (KLRWAlg θ P₂))
    (B' : Matrix I₂' I₂'' (KLRWAlg θ P₂)) :
    Matrix.kroneckerMapBilinear (β.tmul θ) A A' * Matrix.kroneckerMapBilinear (β.tmul θ) B B' =
      Matrix.kroneckerMapBilinear (β.tmul θ) (A * B) (A' * B') :=
  (Matrix.kroneckerMapBilinear_mul_mul (β.tmul θ)
    (fun x x' y y' => (β.tmul_mul_tmul θ x x' y y').symm) A B A' B').symm

/-! ## The components of the differential of the product -/

section Components

variable [DecidableEq M₁.ι] [DecidableEq M₂.ι]

/-- The component of the differential of the product from the pair `a` to the pair `b`, as an
element of the algebra: `d ⊗ 1 + (-1) ^ |a₁| (1 ⊗ d)`. -/
noncomputable def prodD (a b : M₁.ι × M₂.ι) : KLRWAlg θ P' :=
  (if a.2 = b.2 then β.tmul θ (M₁.d a.1 b.1).val (M₂.idem a.2).val else 0) +
    if a.1 = b.1 then (-1 : ℤ) ^ M₁.deg a.1 • β.tmul θ (M₁.idem a.1).val (M₂.d a.2 b.2).val else 0

/-- The differential of the product is a sum of two Kronecker products. -/
lemma of_prodD : Matrix.of (fun b a => β.prodD M₁ M₂ a b) =
    Matrix.kroneckerMapBilinear (β.tmul θ) (dMatrix M₁) (idemMatrix M₂ 1) +
      Matrix.kroneckerMapBilinear (β.tmul θ) (idemMatrix M₁ fun a => (-1) ^ M₁.deg a)
        (dMatrix M₂) := by
  ext ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.kroneckerMapBilinear_apply_apply,
    Matrix.kroneckerMap_apply, prodD, idemMatrix, dMatrix]
  congr 1
  · by_cases h : a₂ = b₂
    · subst h; simp
    · simp [h, Ne.symm h]
  · by_cases h : a₁ = b₁
    · subst h
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, map_zsmul, LinearMap.smul_apply]
    · simp [h, Ne.symm h]

lemma sum_prodD_mul_prodD (a c : M₁.ι × M₂.ι) :
    ∑ b, β.prodD M₁ M₂ b c * β.prodD M₁ M₂ a b = 0 := by
  refine (congrFun₂ (?_ : Matrix.of (fun b a => β.prodD M₁ M₂ a b) *
    Matrix.of (fun b a => β.prodD M₁ M₂ a b) = 0) c a :)
  simp only [of_prodD, add_mul, mul_add, kronecker_tmul_mul, dMatrix_mul_dMatrix,
    dMatrix_mul_idemMatrix_deg, dMatrix_mul_idemMatrix_one]
  simp

lemma prodD_mem_klrwHom (a b : M₁.ι × M₂.ι) :
    β.prodD M₁ M₂ a b ∈ klrwHom θ (β.obj (M₁.obj a.1).toKLRWObject (M₂.obj a.2).toKLRWObject)
      (β.obj (M₁.obj b.1).toKLRWObject (M₂.obj b.2).toKLRWObject) := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := a, b
  refine add_mem ?_ ?_ <;> split_ifs with h <;> try exact zero_mem _
  · obtain rfl : a₂ = b₂ := h
    exact β.tmul_mem_klrwHom (M₁.d a₁ b₁).property (M₂.idem a₂).property
  · obtain rfl : a₁ = b₁ := h
    exact zsmul_mem (β.tmul_mem_klrwHom (M₁.idem a₁).property (M₂.d a₂ b₂).property) _

lemma prodD_eq_zero {a b : M₁.ι × M₂.ι}
    (h : M₁.deg a.1 + M₂.deg a.2 ≠ M₁.deg b.1 + M₂.deg b.2 + 1) : β.prodD M₁ M₂ a b = 0 := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := a, b
  rw [prodD, ite_eq_right_iff.2, ite_eq_right_iff.2, add_zero]
  · rintro (rfl : a₁ = b₁)
    rw [M₂.d_eq_zero a₂ b₂ (by grind), KLRWCat.zero_val, map_zero, smul_zero]
  · rintro (rfl : a₂ = b₂)
    rw [M₁.d_eq_zero a₁ b₁ (by grind), KLRWCat.zero_val, map_zero, LinearMap.zero_apply]

lemma prodD_mul_tmul_idem (a b : M₁.ι × M₂.ι) :
    β.prodD M₁ M₂ a b * β.tmul θ (M₁.idem a.1).val (M₂.idem a.2).val = β.prodD M₁ M₂ a b := by
  simp only [prodD, add_mul, ite_mul, zero_mul, smul_mul_assoc, tmul_mul_tmul, ← KLRWCat.comp_val,
    IdempotentSumComplex.idem_idem, IdempotentSumComplex.idem_comp_d]

lemma tmul_idem_mul_prodD (a b : M₁.ι × M₂.ι) :
    β.tmul θ (M₁.idem b.1).val (M₂.idem b.2).val * β.prodD M₁ M₂ a b = β.prodD M₁ M₂ a b := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := a, b
  simp only [prodD, mul_add]
  congr 1 <;> split_ifs with h <;> try exact mul_zero _
  · subst h
    simp only [tmul_mul_tmul, ← KLRWCat.comp_val, IdempotentSumComplex.idem_idem,
      IdempotentSumComplex.d_comp_idem]
  · subst h
    simp only [mul_smul_comm, tmul_mul_tmul, ← KLRWCat.comp_val, IdempotentSumComplex.idem_idem,
      IdempotentSumComplex.d_comp_idem]

end Components

/-! ## The product -/

open Classical in
/-- **The product of two complexes** in two windows. The summands are the pairs of summands, the
degrees are added, and the differential is `d ⊗ 1 + (-1) ^ |a₁| (1 ⊗ d)`, with the degree `|a₁|` of
the summand of the first (left) complex. -/
@[reducible]
noncomputable def prod : IdempotentSumComplex (KLRWCat θ P') where
  ι := M₁.ι × M₂.ι
  deg a := M₁.deg a.1 + M₂.deg a.2
  obj a := KLRWCat.of θ (β.obj (M₁.obj a.1).toKLRWObject (M₂.obj a.2).toKLRWObject)
  idem a := ⟨β.tmul θ (M₁.idem a.1).val (M₂.idem a.2).val,
    β.tmul_mem_klrwHom (M₁.idem a.1).property (M₂.idem a.2).property⟩
  idem_idem a := KLRWCat.hom_ext <| by
    rw [KLRWCat.comp_val, tmul_mul_tmul, ← KLRWCat.comp_val, ← KLRWCat.comp_val,
      M₁.idem_idem, M₂.idem_idem]
  d a b := ⟨β.prodD M₁ M₂ a b, β.prodD_mem_klrwHom M₁ M₂ a b⟩
  d_eq_zero a b h := KLRWCat.hom_ext (β.prodD_eq_zero M₁ M₂ h)
  idem_comp_d a b := KLRWCat.hom_ext (β.prodD_mul_tmul_idem M₁ M₂ a b)
  d_comp_idem a b := KLRWCat.hom_ext (β.tmul_idem_mul_prodD M₁ M₂ a b)
  sum_d_comp_d a c := KLRWCat.hom_ext <| (KLRWCat.sum_val _ _).trans
    (β.sum_prodD_mul_prodD M₁ M₂ a c)

@[simp] lemma prod_deg (a : M₁.ι × M₂.ι) :
    (β.prod M₁ M₂).deg a = M₁.deg a.1 + M₂.deg a.2 := rfl

@[simp] lemma prod_obj (a : M₁.ι × M₂.ι) : ((β.prod M₁ M₂).obj a).toKLRWObject =
    β.obj (M₁.obj a.1).toKLRWObject (M₂.obj a.2).toKLRWObject := rfl

@[simp] lemma prod_idem_val (a : M₁.ι × M₂.ι) :
    ((β.prod M₁ M₂).idem a).val = β.tmul θ (M₁.idem a.1).val (M₂.idem a.2).val := rfl

lemma prod_d_val [DecidableEq M₁.ι] [DecidableEq M₂.ι] (a b : M₁.ι × M₂.ι) :
    ((β.prod M₁ M₂).d a b).val = β.prodD M₁ M₂ a b := by
  dsimp only [prod]
  congr!

/-! ## The complex of projective left modules of the product -/

/-- The idempotents of the product. -/
lemma leftIdem_prod (a : M₁.ι × M₂.ι) :
    leftIdem (β.prod M₁ M₂) a = β.tmul θ (leftIdem M₁ a.1) (leftIdem M₂ a.2) :=
  β.unop_flip_tmul _ _

/-- The components of the product. -/
lemma leftComponent_prod [DecidableEq M₁.ι] [DecidableEq M₂.ι] (a b : M₁.ι × M₂.ι) :
    leftComponent (β.prod M₁ M₂) a b =
      (if a.2 = b.2 then β.tmul θ (leftComponent M₁ a.1 b.1) (leftIdem M₂ a.2) else 0) +
        if a.1 = b.1 then
          (-1 : ℤ) ^ M₁.deg a.1 • β.tmul θ (leftIdem M₁ a.1) (leftComponent M₂ a.2 b.2)
        else 0 := by
  rw [leftComponent, prod_d_val, prodD, map_add, MulOpposite.unop_add]
  congr 1 <;> split_ifs <;> simp only [map_zero, MulOpposite.unop_zero, map_zsmul,
    MulOpposite.unop_smul, unop_flip_tmul, leftIdem, leftComponent]

variable {M₁ M₂}

/-- The product of two tuples of degrees `m₁` and `m₂` has degree `m₁ + m₂`. -/
lemma tmul_mem_leftModule {m₁ m₂ : ℕ} {x₁ : M₁.ι → KLRWAlg θ P₁} {x₂ : M₂.ι → KLRWAlg θ P₂}
    (hx₁ : x₁ ∈ leftModule M₁ m₁) (hx₂ : x₂ ∈ leftModule M₂ m₂) :
    (fun a => β.tmul θ (x₁ a.1) (x₂ a.2)) ∈ leftModule (β.prod M₁ M₂) (m₁ + m₂) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [leftIdem_prod, tmul_mul_tmul, mul_leftIdem_of_mem_leftModule hx₁,
      mul_leftIdem_of_mem_leftModule hx₂]
  · dsimp only
    by_cases h : M₁.deg a.1 = m₁
    · have h' : M₂.deg a.2 ≠ m₂ := fun h' => ha (congrArg₂ _ h h')
      rw [eq_zero_of_mem_leftModule hx₂ h', map_zero]
    · rw [eq_zero_of_mem_leftModule hx₁ h, map_zero, LinearMap.zero_apply]

/-- **The Leibniz rule**: the differential of a product of two tuples. -/
theorem leftD_prod_tmul {x₁ : M₁.ι → KLRWAlg θ P₁} {x₂ : M₂.ι → KLRWAlg θ P₂}
    (hx₁ : ∀ a, x₁ a * leftIdem M₁ a = x₁ a) (hx₂ : ∀ a, x₂ a * leftIdem M₂ a = x₂ a)
    (b : M₁.ι × M₂.ι) :
    leftD (β.prod M₁ M₂) (fun a => β.tmul θ (x₁ a.1) (x₂ a.2)) b =
      β.tmul θ (leftD M₁ x₁ b.1) (x₂ b.2) +
        (-1 : ℤ) ^ M₁.deg b.1 • β.tmul θ (x₁ b.1) (leftD M₂ x₂ b.2) := by
  classical
  change ∑ a : M₁.ι × M₂.ι, _ = _
  simp only [leftComponent_prod, mul_add, mul_ite, mul_zero, mul_smul_comm, tmul_mul_tmul, hx₁,
    hx₂, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [leftD_apply, map_sum, LinearMap.sum_apply, Finset.smul_sum]

/-! ## Windows inside windows -/

/-- Two complexes of formal direct summands with the same summands, degrees and objects are equal if
they have the same idempotents and the same components. -/
lemma _root_.CategoryTheory.IdempotentSumComplex.mk_congr {C : Type*} [Category* C] [Preadditive C]
    {ι : Type} [Fintype ι] {deg : ι → ℕ} {obj : ι → C} {g g' : ∀ a, obj a ⟶ obj a}
    {d d' : ∀ a b, obj a ⟶ obj b} (hg : g = g') (hd : d = d') {h₁ h₂ h₃ h₄ h₅ h₁' h₂' h₃' h₄' h₅'} :
    IdempotentSumComplex.mk ι deg obj g h₁ d h₂ h₃ h₄ h₅ =
      .mk ι deg obj g' h₁' d' h₂' h₃' h₄' h₅' := by
  subst hg hd
  rfl

variable (M₁ M₂)

/-- The product with a complex that is placed in a smaller window inside the second window. -/
theorem prod_map_functor_right (β : BiPlacement P₁ P₃ P') (κ : Placement P₂ P₃) :
    β.prod M₁ (M₂.map (κ.functor θ)) = (β.compSnd κ).prod M₁ M₂ :=
  IdempotentSumComplex.mk_congr
    (funext fun a => KLRWCat.hom_ext (β.tmul_hom_right θ κ _ _))
    (funext₂ fun a b => KLRWCat.hom_ext (by
      simp only [prodD, Placement.functor_map_val, tmul_hom_right]))

/-- The product with a complex that is placed in a smaller window inside the first window. -/
theorem prod_map_functor_left (β : BiPlacement P₃ P₂ P') (κ : Placement P₁ P₃) :
    β.prod (M₁.map (κ.functor θ)) M₂ = (β.compFst κ).prod M₁ M₂ :=
  IdempotentSumComplex.mk_congr
    (funext fun a => KLRWCat.hom_ext (β.tmul_hom_left θ κ _ _))
    (funext₂ fun a b => KLRWCat.hom_ext (by
      simp only [prodD, Placement.functor_map_val, tmul_hom_left]))

/-- A placed product is the product in the two windows inside the window. -/
theorem map_functor_prod (κ : Placement P' P'') :
    (β.prod M₁ M₂).map (κ.functor θ) = (κ.compBi β).prod M₁ M₂ :=
  IdempotentSumComplex.mk_congr
    (funext fun a => KLRWCat.hom_ext (κ.hom_tmul θ β _ _))
    (funext₂ fun a b => KLRWCat.hom_ext (by
      simp only [prodD, Placement.functor_map_val, map_add, apply_ite (κ.hom θ), map_zero,
        map_zsmul, Placement.hom_tmul]))

end BiPlacement

end KLRW
