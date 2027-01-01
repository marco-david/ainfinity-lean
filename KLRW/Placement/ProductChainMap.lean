/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftMappingCone
public import KLRW.Placement.ProductComplex

/-! # The product of a complex with a chain map

Let `M₁` be a complex of formal direct summands in the first of two windows, and `φ : L → R` a chain
map between two complexes in the second window. The product `1 ⊗ φ` is a chain map from `M₁ ⊗ L` to
`M₁ ⊗ R`. Products of chain maps with composition `1` have composition `1`, and the product of `M₁`
with the cone of `φ` is the cone of `1 ⊗ φ`, up to the names of the summands.

## Main definitions

* `KLRW.BiPlacement.prodMap`: the chain map `1 ⊗ φ`.

## Main statements

* `KLRW.BiPlacement.sum_leftApp_prodMap_mul_self`,
  `KLRW.BiPlacement.sum_leftApp_prodMap_mul_of_ne`: the product of a retract is a retract.
* `KLRW.BiPlacement.leftComponent_prod_cone`: the components of the product with a cone are those of
  the cone of the product.
-/

@[expose] public section

namespace KLRW

open CategoryTheory IdempotentSumComplex

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n₁ n₂ n' : ℕ}
variable {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂} {P' : KLRWStructure Γ n'}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

namespace BiPlacement

variable (β : BiPlacement P₁ P₂ P') (M₁ : IdempotentSumComplex (KLRWCat θ P₁))
variable {L R T : IdempotentSumComplex (KLRWCat θ P₂)}

section ProdMap

variable (φ : ChainMap L R)

/-- The matrix of the values of a chain map. The row index is the target, since the value of a
composition is the product of the values in the other order. -/
def appMatrix : Matrix R.ι L.ι (KLRWAlg θ P₂) := .of fun b c => (φ.app c b).val

/-- The component of `1 ⊗ φ` from the pair `a` to the pair `b`, as an element of the algebra. -/
noncomputable def prodApp [DecidableEq M₁.ι] (a : M₁.ι × L.ι) (b : M₁.ι × R.ι) : KLRWAlg θ P' :=
  if a.1 = b.1 then β.tmul θ (M₁.idem a.1).val (φ.app a.2 b.2).val else 0

variable [DecidableEq M₁.ι]

/-- The matrix of `1 ⊗ φ` is a Kronecker product. -/
lemma of_prodApp : Matrix.of (fun b a => β.prodApp M₁ φ a b) =
    Matrix.kroneckerMapBilinear (β.tmul θ) (idemMatrix M₁ 1) (appMatrix φ) := by
  ext ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
  simp only [Matrix.of_apply, Matrix.kroneckerMapBilinear_apply_apply, Matrix.kroneckerMap_apply,
    prodApp, idemMatrix, appMatrix]
  by_cases h : a₁ = b₁
  · subst h; simp
  · simp [h, Ne.symm h]

lemma idemMatrix_mul_appMatrix [DecidableEq R.ι] :
    idemMatrix R 1 * appMatrix φ = appMatrix φ := by
  ext b c
  rw [idemMatrix, Matrix.diagonal_mul, Pi.one_apply, one_smul]
  exact congrArg (·.val) (φ.app_comp_idem c b)

lemma appMatrix_mul_idemMatrix [DecidableEq L.ι] :
    appMatrix φ * idemMatrix L 1 = appMatrix φ := by
  ext b c
  rw [idemMatrix, Matrix.mul_diagonal, Pi.one_apply, one_smul]
  exact congrArg (·.val) (φ.idem_comp_app c b)

lemma dMatrix_mul_appMatrix : dMatrix R * appMatrix φ = appMatrix φ * dMatrix L := by
  ext b c
  have h := congrArg (·.val) (φ.sum_app_comp_d c b)
  rw [KLRWCat.sum_val, KLRWCat.sum_val] at h
  exact h

/-- The matrix of `1 ⊗ φ` commutes with the differentials of the products. -/
lemma sum_prodD_mul_prodApp [DecidableEq L.ι] [DecidableEq R.ι] (a : M₁.ι × L.ι)
    (c : M₁.ι × R.ι) : ∑ b, β.prodD M₁ R b c * β.prodApp M₁ φ a b =
      ∑ b, β.prodApp M₁ φ b c * β.prodD M₁ L a b := by
  refine (congrFun₂ (?_ : Matrix.of (fun b a => β.prodD M₁ R a b) *
    Matrix.of (fun b a => β.prodApp M₁ φ a b) = Matrix.of (fun b a => β.prodApp M₁ φ a b) *
      Matrix.of (fun b a => β.prodD M₁ L a b)) c a :)
  have h : Commute (idemMatrix M₁ fun a => (-1) ^ M₁.deg a) (idemMatrix M₁ 1) := by
    simp only [Commute, SemiconjBy, idemMatrix, Matrix.diagonal_mul_diagonal, smul_mul_assoc,
      mul_smul_comm, Pi.one_apply, one_smul]
  simp only [of_prodD, of_prodApp, Matrix.add_mul, Matrix.mul_add, kronecker_tmul_mul, h.eq,
    idemMatrix_mul_appMatrix, appMatrix_mul_idemMatrix, dMatrix_mul_idemMatrix_one,
    dMatrix_mul_appMatrix]

lemma prodApp_mem_klrwHom (a : M₁.ι × L.ι) (b : M₁.ι × R.ι) : β.prodApp M₁ φ a b ∈
    klrwHom θ (β.obj (M₁.obj a.1).toKLRWObject (L.obj a.2).toKLRWObject)
      (β.obj (M₁.obj b.1).toKLRWObject (R.obj b.2).toKLRWObject) := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := a, b
  simp only [prodApp]
  split_ifs with h
  · subst h
    exact β.tmul_mem_klrwHom (M₁.idem a₁).property (φ.app a₂ b₂).property
  · exact zero_mem _

lemma prodApp_eq_zero {a : M₁.ι × L.ι} {b : M₁.ι × R.ι}
    (h : M₁.deg a.1 + L.deg a.2 ≠ M₁.deg b.1 + R.deg b.2) : β.prodApp M₁ φ a b = 0 := by
  refine ite_eq_right_iff.2 fun h₁ => ?_
  rw [φ.app_eq_zero a.2 b.2 fun h₂ => h (by rw [h₁, h₂]), KLRWCat.zero_val, map_zero]

lemma prodApp_mul_tmul_idem (a : M₁.ι × L.ι) (b : M₁.ι × R.ι) :
    β.prodApp M₁ φ a b * β.tmul θ (M₁.idem a.1).val (L.idem a.2).val = β.prodApp M₁ φ a b := by
  simp only [prodApp, ite_mul, zero_mul, tmul_mul_tmul, ← KLRWCat.comp_val,
    IdempotentSumComplex.idem_idem, φ.idem_comp_app]

lemma tmul_idem_mul_prodApp (a : M₁.ι × L.ι) (b : M₁.ι × R.ι) :
    β.tmul θ (M₁.idem b.1).val (R.idem b.2).val * β.prodApp M₁ φ a b = β.prodApp M₁ φ a b := by
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := a, b
  simp only [prodApp]
  split_ifs with h
  · subst h
    simp only [tmul_mul_tmul, ← KLRWCat.comp_val, IdempotentSumComplex.idem_idem, φ.app_comp_idem]
  · exact mul_zero _

end ProdMap

open Classical in
/-- **The product of a complex with a chain map**: the chain map `1 ⊗ φ` from `M₁ ⊗ L` to
`M₁ ⊗ R`. -/
noncomputable def prodMap (φ : ChainMap L R) : ChainMap (β.prod M₁ L) (β.prod M₁ R) where
  app a b := ⟨β.prodApp M₁ φ a b, β.prodApp_mem_klrwHom M₁ φ a b⟩
  app_eq_zero a b h := KLRWCat.hom_ext (β.prodApp_eq_zero M₁ φ h)
  idem_comp_app a b := KLRWCat.hom_ext (β.prodApp_mul_tmul_idem M₁ φ a b)
  app_comp_idem a b := KLRWCat.hom_ext (β.tmul_idem_mul_prodApp M₁ φ a b)
  sum_app_comp_d a c := KLRWCat.hom_ext <| by
    rw [KLRWCat.sum_val, KLRWCat.sum_val]
    exact β.sum_prodD_mul_prodApp M₁ φ a c

lemma prodMap_app_val [DecidableEq M₁.ι] (φ : ChainMap L R) (a : M₁.ι × L.ι) (b : M₁.ι × R.ι) :
    ((β.prodMap M₁ φ).app a b).val = β.prodApp M₁ φ a b := by
  dsimp only [prodMap]
  congr!

/-- The matrix of `1 ⊗ φ`. -/
lemma leftApp_prodMap [DecidableEq M₁.ι] (φ : ChainMap L R) (a : M₁.ι × L.ι) (b : M₁.ι × R.ι) :
    leftApp (β.prodMap M₁ φ) a b =
      if a.1 = b.1 then β.tmul θ (leftIdem M₁ a.1) (leftApp φ a.2 b.2) else 0 := by
  rw [leftApp, prodMap_app_val, prodApp]
  split_ifs
  · exact β.unop_flip_tmul _ _
  · rw [map_zero, MulOpposite.unop_zero]

/-- A sum over the pairs of summands in which only the pairs with first component `i` count. -/
lemma sum_prod_ite_eq {A I₁ I₂ : Type*} [AddCommMonoid A] [DecidableEq I₁] [Fintype I₁] [Fintype I₂]
    (i : I₁) (x : I₁ × I₂ → A) :
    ∑ b, (if i = b.1 then x b else 0) = ∑ b₂, x (i, b₂) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single i fun b hb => by simp [hb.symm]]
  simp

/-- The same sum with the equation in the other order. -/
lemma sum_prod_ite_eq' {A I₁ I₂ : Type*} [AddCommMonoid A] [DecidableEq I₁] [Fintype I₁]
    [Fintype I₂] (i : I₁) (x : I₁ × I₂ → A) :
    ∑ b, (if b.1 = i then x b else 0) = ∑ b₂, x (i, b₂) := by
  simp only [eq_comm (b := i), sum_prod_ite_eq]

section Retract

variable {M : IdempotentSumComplex (KLRWCat θ P₂)} {f : ChainMap M T} {g : ChainMap T M}

/-- The diagonal entries of the composition of `1 ⊗ f` and `1 ⊗ g`. -/
lemma sum_leftApp_prodMap_mul_self (h : ∀ a, ∑ b, leftApp f a b * leftApp g b a = leftIdem M a)
    (a : M₁.ι × M.ι) :
    ∑ b, leftApp (β.prodMap M₁ f) a b * leftApp (β.prodMap M₁ g) b a =
      leftIdem (β.prod M₁ M) a := by
  classical
  simp only [leftApp_prodMap, ite_mul, zero_mul]
  rw [sum_prod_ite_eq]
  simp only [↓reduceIte, tmul_mul_tmul, leftIdem_mul_leftIdem, ← map_sum, h, leftIdem_prod]

/-- The other entries of the composition of `1 ⊗ f` and `1 ⊗ g`. -/
lemma sum_leftApp_prodMap_mul_of_ne
    (h : ∀ a c, a ≠ c → ∑ b, leftApp f a b * leftApp g b c = 0) (a c : M₁.ι × M.ι) (hac : a ≠ c) :
    ∑ b, leftApp (β.prodMap M₁ f) a b * leftApp (β.prodMap M₁ g) b c = 0 := by
  classical
  simp only [leftApp_prodMap, ite_mul, zero_mul]
  rw [sum_prod_ite_eq]
  by_cases h₁ : a.1 = c.1
  · simp only [h₁, ↓reduceIte, tmul_mul_tmul, ← map_sum]
    rw [h _ _ fun h₂ => hac (Prod.ext h₁ h₂), map_zero]
  · simp only [h₁, ↓reduceIte, mul_zero, Finset.sum_const_zero]

end Retract

/-! ## The product with a cone -/

/-- The summands of the cone of `1 ⊗ φ` are those of the product with the cone of `φ`. -/
def prodConeEquiv (φ : ChainMap L R) :
    (β.prodMap M₁ φ).cone.ι ≃ (β.prod M₁ φ.cone).ι :=
  (Equiv.prodSumDistrib M₁.ι R.ι L.ι).symm

variable (φ : ChainMap L R)

@[simp] lemma prodConeEquiv_inl (a : M₁.ι × R.ι) :
    β.prodConeEquiv M₁ φ (.inl a) = (a.1, .inl a.2) := rfl

@[simp] lemma prodConeEquiv_inr (a : M₁.ι × L.ι) :
    β.prodConeEquiv M₁ φ (.inr a) = (a.1, .inr a.2) := rfl

lemma deg_prod_cone (a : (β.prodMap M₁ φ).cone.ι) :
    (β.prod M₁ φ.cone).deg (β.prodConeEquiv M₁ φ a) = (β.prodMap M₁ φ).cone.deg a := by
  cases a <;> rfl

lemma leftIdem_prod_cone (a : (β.prodMap M₁ φ).cone.ι) :
    leftIdem (β.prod M₁ φ.cone) (β.prodConeEquiv M₁ φ a) = leftIdem (β.prodMap M₁ φ).cone a := by
  cases a <;> rfl

/-- **The product with a cone is the cone of the product**: the components of the differentials
agree. -/
lemma leftComponent_prod_cone (a b : (β.prodMap M₁ φ).cone.ι) :
    leftComponent (β.prod M₁ φ.cone) (β.prodConeEquiv M₁ φ a) (β.prodConeEquiv M₁ φ b) =
      leftComponent (β.prodMap M₁ φ).cone a b := by
  classical
  rcases a with a | a <;> rcases b with b | b
  · refine (β.leftComponent_prod M₁ φ.cone (a.1, .inl a.2) (b.1, .inl b.2)).trans
      (Eq.trans ?_ (β.leftComponent_prod M₁ R a b).symm)
    exact congrArg₂ (· + ·) (ite_congr (propext Sum.inl_injective.eq_iff) (fun _ => rfl)
      fun _ => rfl) rfl
  · refine (β.leftComponent_prod M₁ φ.cone (a.1, .inl a.2) (b.1, .inr b.2)).trans
      (Eq.trans ?_ (leftComponent_cone_inl_inr _ a b).symm)
    simp
  · refine (β.leftComponent_prod M₁ φ.cone (a.1, .inr a.2) (b.1, .inl b.2)).trans
      (Eq.trans ?_ (leftComponent_cone_inr_inl _ a b).symm)
    rw [leftApp_prodMap]
    simp only [reduceCtorEq, ↓reduceIte, zero_add, leftComponent_cone_inr_inl, map_zsmul, smul_smul,
      pow_add, smul_ite, smul_zero]
  · refine (β.leftComponent_prod M₁ φ.cone (a.1, .inr a.2) (b.1, .inr b.2)).trans
      (Eq.trans ?_ (β.leftComponent_prod M₁ L a b).symm)
    exact congrArg₂ (· + ·) (ite_congr (propext Sum.inr_injective.eq_iff) (fun _ => rfl)
      fun _ => rfl) rfl

end BiPlacement

end KLRW
