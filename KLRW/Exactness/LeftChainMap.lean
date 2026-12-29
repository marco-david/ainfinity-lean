/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ModuleComplex
public import KLRW.ForMathlib.ProjectiveResolutionRetract

/-! # Chain maps of complexes of projective left modules given by matrices

Let `M` and `T` be two `IdempotentSumComplex`es in the KLRW category `KLRWCat θ P`, with KLRW
algebra `A = KLRWAlg θ P`. A matrix `f a b ∈ A`, for summands `a` of `M` and `b` of `T`, acts on
tuples by right multiplication, `x ↦ (∑ a, x a * f a b)_b`; this is the linear map
`Fintype.linearCombination A f` from `M.ι → A` to `T.ι → A`. If the entries are compatible with the
idempotents of `T`, preserve the degrees and commute with the differentials (`IsLeftChainMap`), the
matrix defines a chain map between the complexes of projective left modules (`leftChainMap`).

If `f` and `g` are such matrices in the two directions, the product `f * g` is the matrix of
idempotents of `M`, and the product `g * f` is that of `T` in degree `0`, then the complex of `M` is
a retract of that of `T`, compatibly with every augmentation. Hence if the complex of `T` is a
projective resolution of a module, so is the complex of `M` (`leftRetractResolution`).

## Main definitions

* `KLRW.IsLeftChainMap`: the matrix `f` defines a chain map.
* `KLRW.leftChainMap`: the chain map.
* `KLRW.leftRetract`: the complex of `M` as a retract of that of `T`.
* `KLRW.leftRetractResolution`: the projective resolution given by a retract.

## Main statements

* `KLRW.leftChainMap_comp_leftChainMap_f_eq_id`: a composition of two chain maps is the identity in
  degree `n` if the product of the matrices is the matrix of idempotents in degree `n`.
* `KLRW.leftChainMap_comp_leftChainMap_eq_id`, `KLRW.leftChainMap_comp_leftChainMap_f_zero`: the
  cases of all degrees and of degree `0`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (M T : IdempotentSumComplex (KLRWCat θ P))

/-- A matrix `f a b ∈ A`, for summands `a` of `M` and `b` of `T`, that defines a chain map from the
complex of left modules of `M` to that of `T` by right multiplication: the entries are compatible
with the idempotents of `T`, are zero between summands of different degrees, and the matrix commutes
with the differentials. Compatibility with the idempotents of `M` is not needed, because the tuples
in `leftModule M n` already absorb them. -/
structure IsLeftChainMap (f : M.ι → T.ι → KLRWAlg θ P) : Prop where
  /-- The entries absorb the idempotents of the target on the right. -/
  mul_leftIdem : ∀ a b, f a b * leftIdem T b = f a b
  /-- The entries between summands of different degrees are zero. -/
  eq_zero : ∀ a b, M.deg a ≠ T.deg b → f a b = 0
  /-- The matrix commutes with the differentials. -/
  comm : ∀ a c, ∑ b, f a b * leftComponent T b c = ∑ b, leftComponent M a b * f b c

variable {M T} {f : M.ι → T.ι → KLRWAlg θ P} {g : T.ι → M.ι → KLRWAlg θ P} {n : ℕ}
variable {x : M.ι → KLRWAlg θ P}

/-! ### The action of a matrix on tuples -/

/-- The entries of the image of a tuple under the right multiplication by a rectangular matrix. -/
lemma linearCombination_matrix_apply (f : M.ι → T.ι → KLRWAlg θ P) (x : M.ι → KLRWAlg θ P)
    (b : T.ι) : Fintype.linearCombination (KLRWAlg θ P) f x b = ∑ a, x a * f a b :=
  Fintype.linearCombination_pi_apply f x b

/-- The image of a tuple with a single entry under the right multiplication by a matrix. -/
lemma linearCombination_matrix_single [DecidableEq M.ι] (f : M.ι → T.ι → KLRWAlg θ P) (a : M.ι)
    (c : KLRWAlg θ P) (b : T.ι) :
    Fintype.linearCombination (KLRWAlg θ P) f (Pi.single a c) b = c * f a b := by
  rw [Fintype.linearCombination_apply_single, Pi.smul_apply, smul_eq_mul]

/-- The right multiplication by two matrices in turn is that by their product. -/
lemma linearCombination_linearCombination_apply (f : M.ι → T.ι → KLRWAlg θ P)
    (g : T.ι → M.ι → KLRWAlg θ P) (x : M.ι → KLRWAlg θ P) (c : M.ι) :
    Fintype.linearCombination (KLRWAlg θ P) g (Fintype.linearCombination (KLRWAlg θ P) f x) c =
      ∑ a, x a * ∑ b, f a b * g b c :=
  Fintype.linearCombination_linearCombination_apply f g x c

namespace IsLeftChainMap

/-- The matrix of a chain map maps the module `P_n` of `M` to that of `T`. -/
lemma linearCombination_mem_leftModule (hf : IsLeftChainMap M T f) (hx : x ∈ leftModule M n) :
    Fintype.linearCombination (KLRWAlg θ P) f x ∈ leftModule T n := by
  refine ⟨fun b => ?_, fun b hb => ?_⟩ <;> rw [linearCombination_matrix_apply]
  · simp only [Finset.sum_mul, mul_assoc, hf.mul_leftIdem]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : M.deg a = n
    · rw [hf.eq_zero a b (ha ▸ hb.symm), mul_zero]
    · rw [eq_zero_of_mem_leftModule hx ha, zero_mul]

/-- The matrix of a chain map commutes with the differentials, on all tuples. -/
lemma leftD_linearCombination (hf : IsLeftChainMap M T f) (x : M.ι → KLRWAlg θ P) :
    leftD T (Fintype.linearCombination (KLRWAlg θ P) f x) =
      Fintype.linearCombination (KLRWAlg θ P) f (leftD M x) := by
  ext c
  simp only [leftD_apply, linearCombination_matrix_apply, Finset.sum_mul, mul_assoc]
  refine Finset.sum_comm.trans (Eq.trans ?_ Finset.sum_comm)
  simp only [← Finset.mul_sum, hf.comm]

end IsLeftChainMap

/-! ### The chain map -/

/-- The chain map between the complexes of projective left modules given by the right
multiplication by the matrix `f`. -/
noncomputable def leftChainMap (hf : IsLeftChainMap M T f) :
    leftChainComplex M ⟶ leftChainComplex T where
  f n := ModuleCat.ofHom ((Fintype.linearCombination (KLRWAlg θ P) f).restrict
    fun _ hx => hf.linearCombination_mem_leftModule (n := n) hx)
  comm' i j := by
    rintro rfl
    rw [leftChainComplex_d, leftChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (hf.leftD_linearCombination x.1))

/-- The chain map of `f` maps the tuple `x` to `(∑ a, x a * f a b)_b`. -/
lemma coe_leftChainMap_f (hf : IsLeftChainMap M T f) (n : ℕ) (x : leftModule M n) :
    (((leftChainMap hf).f n).hom x : leftModule T n).1 = fun b => ∑ a, x.1 a * f a b :=
  funext (linearCombination_matrix_apply f x.1)

/-- **Composition in one degree.** If the product of the matrices `f` and `g` is the matrix of
idempotents of `M` on the summands of degree `n`, then the composition of their chain maps is the
identity in degree `n`. -/
theorem leftChainMap_comp_leftChainMap_f_eq_id [DecidableEq M.ι] (hf : IsLeftChainMap M T f)
    (hg : IsLeftChainMap T M g) (h : ∀ a c, M.deg a = n → M.deg c = n →
      ∑ b, f a b * g b c = if a = c then leftIdem M a else 0) :
    (leftChainMap hf ≫ leftChainMap hg).f n = 𝟙 ((leftChainComplex M).X n) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (funext fun c => ?_))
  have hgf := hg.linearCombination_mem_leftModule (hf.linearCombination_mem_leftModule x.2)
  by_cases hc : M.deg c = n
  · refine (linearCombination_linearCombination_apply f g x.1 c).trans ?_
    rw [Finset.sum_eq_single c (fun a _ ha => ?_) (by simp), h c c hc hc, ite_eq_left rfl]
    · exact x.2.1 c
    · by_cases hn : M.deg a = n
      · rw [h a c hn hc, ite_eq_right ha, mul_zero]
      · rw [eq_zero_of_mem_leftModule x.2 hn, zero_mul]
  · exact (hgf.2 c hc).trans (x.2.2 c hc).symm

/-- **Composition.** If the product of the matrices `f` and `g` is the matrix of idempotents of `M`,
then the composition of their chain maps is the identity. -/
theorem leftChainMap_comp_leftChainMap_eq_id [DecidableEq M.ι] (hf : IsLeftChainMap M T f)
    (hg : IsLeftChainMap T M g)
    (h : ∀ a c, ∑ b, f a b * g b c = if a = c then leftIdem M a else 0) :
    leftChainMap hf ≫ leftChainMap hg = 𝟙 (leftChainComplex M) :=
  HomologicalComplex.hom_ext _ _ fun _ =>
    leftChainMap_comp_leftChainMap_f_eq_id hf hg fun a c _ _ => h a c

/-- **Composition in degree `0`.** If the product of the matrices `g` and `f` is the matrix of
idempotents of `T` on the summands of degree `0`, then the composition of their chain maps is the
identity in degree `0`. -/
theorem leftChainMap_comp_leftChainMap_f_zero [DecidableEq T.ι] (hf : IsLeftChainMap M T f)
    (hg : IsLeftChainMap T M g) (h : ∀ a c, T.deg a = 0 → T.deg c = 0 →
      ∑ b, g a b * f b c = if a = c then leftIdem T a else 0) :
    (leftChainMap hg ≫ leftChainMap hf).f 0 = 𝟙 ((leftChainComplex T).X 0) :=
  leftChainMap_comp_leftChainMap_f_eq_id hg hf h

/-! ### Retracts of resolutions -/

/-- If the product of the matrices `f` and `g` is the matrix of idempotents of `M`, then the
complex of projective left modules of `M` is a retract of every complex `K` equal to that of `T`. -/
noncomputable def leftRetract [DecidableEq M.ι] {K : ChainComplex (ModuleCat (KLRWAlg θ P)) ℕ}
    (hK : K = leftChainComplex T) (hf : IsLeftChainMap M T f) (hg : IsLeftChainMap T M g)
    (h : ∀ a c, ∑ b, f a b * g b c = if a = c then leftIdem M a else 0) :
    Retract (leftChainComplex M) K where
  i := leftChainMap hf ≫ eqToHom hK.symm
  r := eqToHom hK ≫ leftChainMap hg
  retract := by simp [leftChainMap_comp_leftChainMap_eq_id hf hg h]

/-- If the product of the matrices `g` and `f` is the matrix of idempotents of `T` in degree `0`,
then the retraction of `leftRetract` followed by the inclusion is compatible with every map from the
complex to a module in degree `0`. -/
lemma leftRetract_r_i_comp [DecidableEq M.ι] [DecidableEq T.ι] {Z : ModuleCat (KLRWAlg θ P)}
    {K : ChainComplex (ModuleCat (KLRWAlg θ P)) ℕ} (hK : K = leftChainComplex T)
    (π : K ⟶ (ChainComplex.single₀ _).obj Z)
    (hf : IsLeftChainMap M T f) (hg : IsLeftChainMap T M g)
    (h : ∀ a c, ∑ b, f a b * g b c = if a = c then leftIdem M a else 0)
    (h₀ : ∀ a c, T.deg a = 0 → T.deg c = 0 →
      ∑ b, g a b * f b c = if a = c then leftIdem T a else 0) :
    (leftRetract hK hf hg h).r ≫ (leftRetract hK hf hg h).i ≫ π = π := by
  subst hK
  refine HomologicalComplex.to_single_hom_ext ?_
  have h₁ := leftChainMap_comp_leftChainMap_f_zero hf hg h₀
  simp only [leftRetract, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, HomologicalComplex.comp_f, h₁, Category.id_comp]

/-- **A retract of a resolution.** Let `R` be a projective resolution of `Z` whose complex is the
complex of projective left modules of `T`. Let `f` and `g` be matrices of chain maps from `M` to `T`
and from `T` to `M`, such that `f * g` is the matrix of idempotents of `M`, and `g * f` is that of
`T` on the summands of degree `0`. Then the complex of projective left modules of `M`, augmented by
the chain map of `f` followed by the augmentation of `R`, is a projective resolution of `Z`. -/
noncomputable def leftRetractResolution [DecidableEq M.ι] [DecidableEq T.ι]
    {Z : ModuleCat (KLRWAlg θ P)} (R : ProjectiveResolution Z)
    (hR : R.complex = leftChainComplex T) (hf : IsLeftChainMap M T f) (hg : IsLeftChainMap T M g)
    (h : ∀ a c, ∑ b, f a b * g b c = if a = c then leftIdem M a else 0)
    (h₀ : ∀ a c, T.deg a = 0 → T.deg c = 0 →
      ∑ b, g a b * f b c = if a = c then leftIdem T a else 0) :
    ProjectiveResolution Z :=
  R.ofRetract (leftRetract hR hf hg h) (leftRetract_r_i_comp hR R.π hf hg h h₀)

/-- The complex of `leftRetractResolution` is the complex of projective left modules of `M`. -/
@[simp]
lemma leftRetractResolution_complex [DecidableEq M.ι] [DecidableEq T.ι]
    {Z : ModuleCat (KLRWAlg θ P)} (R : ProjectiveResolution Z)
    (hR : R.complex = leftChainComplex T) (hf : IsLeftChainMap M T f) (hg : IsLeftChainMap T M g)
    (h : ∀ a c, ∑ b, f a b * g b c = if a = c then leftIdem M a else 0)
    (h₀ : ∀ a c, T.deg a = 0 → T.deg c = 0 →
      ∑ b, g a b * f b c = if a = c then leftIdem T a else 0) :
    (leftRetractResolution R hR hf hg h h₀).complex = leftChainComplex M :=
  rfl

/-- The augmentation of `leftRetractResolution` is the chain map of `f` followed by the
augmentation of `R`. -/
lemma leftRetractResolution_π [DecidableEq M.ι] [DecidableEq T.ι]
    {Z : ModuleCat (KLRWAlg θ P)} (R : ProjectiveResolution Z)
    (hR : R.complex = leftChainComplex T) (hf : IsLeftChainMap M T f) (hg : IsLeftChainMap T M g)
    (h : ∀ a c, ∑ b, f a b * g b c = if a = c then leftIdem M a else 0)
    (h₀ : ∀ a c, T.deg a = 0 → T.deg c = 0 →
      ∑ b, g a b * f b c = if a = c then leftIdem T a else 0) :
    (leftRetractResolution R hR hf hg h h₀).π = (leftChainMap hf ≫ eqToHom hR.symm) ≫ R.π :=
  rfl

end KLRW
