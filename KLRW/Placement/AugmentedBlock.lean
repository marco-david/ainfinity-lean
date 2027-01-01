/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.BlockEmbedding
public import KLRW.FreeStrand.AugmentedBlock
public import KLRW.Placement.GluedCrossings
public import KLRW.Placement.ProductComplex

/-! # Augmented blocks next to other strands, and their products

An augmented block (`KLRW/FreeStrand/AugmentedBlock.lean`) is a complex of projective left modules
with an augmentation to the module of a state with glued crossings. This file places an augmented
block next to fixed strands, and forms the product of two augmented blocks in two windows. The
complexes are those of `KLRW/Placement/Functor.lean` and `KLRW/Placement/ProductComplex.lean`, and
the augmentations and the lifts are placed, or multiplied, entry by entry.

Two properties of an augmented block describe it next to other strands. `D.IsUniversalResolution`
says that `D` is a resolution next to all fixed strands, and `D₁.ResolvesBeside D₂` says that the
product is a resolution, for all pairs of windows. The second property is the hypothesis of the
induction by which the block `D₂` is built one strand at a time (`docs/strand-variant.md`). This
file has the base of the induction, and the case that `D₁` has no strands.

## Main definitions

* `KLRW.AugmentedBlock.place`: an augmented block next to fixed strands.
* `KLRW.AugmentedBlock.prod`: the product of two augmented blocks.
* `KLRW.AugmentedBlock.single`: the augmented block with one summand `A e_Y` and no glued crossing.
* `KLRW.AugmentedBlock.IsUniversalResolution`, `KLRW.AugmentedBlock.ResolvesBeside`.

## Main statements

* `KLRW.AugmentedBlock.prod_place_right`, `KLRW.AugmentedBlock.prod_place_left`,
  `KLRW.AugmentedBlock.place_prod`, `KLRW.AugmentedBlock.place_place`: windows inside windows.
* `KLRW.AugmentedBlock.isUniversalResolution_single`: one summand is a resolution next to all fixed
  strands.
* `KLRW.AugmentedBlock.IsUniversalResolution.resolvesBeside_single`: the base of the induction.
* `KLRW.AugmentedBlock.ResolvesBeside.isUniversalResolution`: the case that `D₁` has no strands.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n n₁ n₂ n' n'' : ℕ}
variable {P : KLRWStructure Γ n} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'} {P'' : KLRWStructure Γ n''}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

namespace AugmentedBlock

/-! ## Blocks next to fixed strands -/

/-- **An augmented block next to fixed strands.** -/
@[reducible, simps complex state glued augmentation lift]
noncomputable def place (D : AugmentedBlock θ P) (κ : Placement P P') : AugmentedBlock θ P' where
  complex := D.complex.map (κ.functor θ)
  state := κ.obj D.state
  glued := D.glued.image κ.crossing
  augmentation a := κ.hom θ (D.augmentation a)
  lift a := κ.hom θ (D.lift a)
  augmentation_mul_idemMorph a := by
    rw [← κ.hom_idemMorph, ← map_mul, D.augmentation_mul_idemMorph]
  augmentation_eq_zero a h := by rw [D.augmentation_eq_zero a h, map_zero]
  lift_mem := κ.hom_comp_mem_leftModule D.lift_mem

/-- **The product of two augmented blocks** in two windows. -/
@[reducible, simps complex state glued augmentation lift]
noncomputable def prod (D₁ : AugmentedBlock θ P₁) (D₂ : AugmentedBlock θ P₂)
    (β : BiPlacement P₁ P₂ P') : AugmentedBlock θ P' where
  complex := β.prod D₁.complex D₂.complex
  state := β.obj D₁.state D₂.state
  glued := D₁.glued.image (β.fst D₂.state).crossing ∪ D₂.glued.image (β.snd D₁.state).crossing
  augmentation a := β.tmul θ (D₁.augmentation a.1) (D₂.augmentation a.2)
  lift a := β.tmul θ (D₁.lift a.1) (D₂.lift a.2)
  augmentation_mul_idemMorph a := by
    rw [← β.tmul_idemMorph_idemMorph, β.tmul_mul_tmul, D₁.augmentation_mul_idemMorph,
      D₂.augmentation_mul_idemMorph]
  augmentation_eq_zero a h := by
    by_cases h₁ : D₁.complex.deg a.1 = 0
    · rw [D₂.augmentation_eq_zero a.2 fun h₂ => h (by simp [h₁, h₂]), map_zero]
    · rw [D₁.augmentation_eq_zero a.1 h₁, map_zero, LinearMap.zero_apply]
  lift_mem := β.tmul_mem_leftModule D₁.lift_mem D₂.lift_mem

/-- The augmented block with one summand `A e_Y` in degree zero and no glued crossings. It is used
for a block of one red strand, and for no strands at all. -/
@[simps state glued augmentation lift]
noncomputable def single (θ : KLRWParams S Γ) (Y : KLRWObject P) : AugmentedBlock θ P where
  complex :=
    { ι := Unit, deg := fun _ => 0, obj := fun _ => KLRWCat.of θ Y, idem := fun _ => 𝟙 _
      idem_idem := fun _ => Category.id_comp _, d := fun _ _ => 0, d_eq_zero := fun _ _ _ => rfl
      idem_comp_d := by simp, d_comp_idem := by simp, sum_d_comp_d := by simp }
  state := Y
  glued := ∅
  augmentation _ := idemMorph θ Y
  lift _ := idemMorph θ Y
  augmentation_mul_idemMorph _ := isIdempotentElem_idemMorph Y
  augmentation_eq_zero _ h := absurd rfl h
  lift_mem := ⟨fun _ => by rw [leftIdem_eq_idemMorph rfl]; exact isIdempotentElem_idemMorph Y,
    fun _ h => absurd rfl h⟩

/-! ## Equality of augmented blocks -/

/-- Two augmented blocks are equal if their data are equal. -/
lemma ext_of_heq {D D' : AugmentedBlock θ P} (h : D.complex = D'.complex)
    (hs : D.state = D'.state) (hg : D.glued = D'.glued)
    (ha : D.augmentation ≍ D'.augmentation) (hl : D.lift ≍ D'.lift) : D = D' := by
  cases D
  cases D'
  cases h
  cases hs
  cases hg
  cases ha
  cases hl
  rfl

/-- A product with an augmented block that is placed in a smaller window inside the second
window. -/
theorem prod_place_right (D₁ : AugmentedBlock θ P₁) (D : AugmentedBlock θ P)
    (β : BiPlacement P₁ P₂ P') (κ : Placement P P₂) :
    D₁.prod (D.place κ) β = D₁.prod D (β.compSnd κ) := by
  refine ext_of_heq (β.prod_map_functor_right D₁.complex D.complex κ) rfl ?_ ?_ ?_
  · rw [prod_glued, prod_glued, BiPlacement.snd_compSnd, Placement.image_comp_crossing]
    rfl
  · exact heq_of_eq (funext fun a => β.tmul_hom_right θ κ _ _)
  · exact heq_of_eq (funext fun a => β.tmul_hom_right θ κ _ _)

/-- A product with an augmented block that is placed in a smaller window inside the first
window. -/
theorem prod_place_left (D : AugmentedBlock θ P) (D₂ : AugmentedBlock θ P₂)
    (β : BiPlacement P₁ P₂ P') (κ : Placement P P₁) :
    (D.place κ).prod D₂ β = D.prod D₂ (β.compFst κ) := by
  refine ext_of_heq (β.prod_map_functor_left D.complex D₂.complex κ) rfl ?_ ?_ ?_
  · rw [prod_glued, prod_glued, BiPlacement.fst_compFst, Placement.image_comp_crossing]
    rfl
  · exact heq_of_eq (funext fun a => β.tmul_hom_left θ κ _ _)
  · exact heq_of_eq (funext fun a => β.tmul_hom_left θ κ _ _)

/-- A placed product is the product in the two windows inside the window. -/
theorem place_prod (D₁ : AugmentedBlock θ P₁) (D₂ : AugmentedBlock θ P₂)
    (β : BiPlacement P₁ P₂ P') (κ : Placement P' P'') :
    (D₁.prod D₂ β).place κ = D₁.prod D₂ (κ.compBi β) := by
  refine ext_of_heq (β.map_functor_prod D₁.complex D₂.complex κ) rfl ?_ ?_ ?_
  · rw [place_glued, prod_glued, prod_glued, Finset.image_union, Placement.fst_compBi,
      Placement.snd_compBi, Placement.image_comp_crossing, Placement.image_comp_crossing]
  · exact heq_of_eq (funext fun a => κ.hom_tmul θ β _ _)
  · exact heq_of_eq (funext fun a => κ.hom_tmul θ β _ _)

/-- A block in a window inside a window. -/
theorem place_place (D : AugmentedBlock θ P) (κ : Placement P P') (κ' : Placement P' P'') :
    (D.place κ).place κ' = D.place (κ'.comp κ) := by
  refine ext_of_heq ?_ rfl (κ.image_comp_crossing κ' _).symm ?_ ?_
  · exact IdempotentSumComplex.mk_congr
      (funext fun a => KLRWCat.hom_ext (Placement.comp_hom θ κ κ' _).symm)
      (funext₂ fun a b => KLRWCat.hom_ext (Placement.comp_hom θ κ κ' _).symm)
  · exact heq_of_eq (funext fun a => (Placement.comp_hom θ κ κ' _).symm)
  · exact heq_of_eq (funext fun a => (Placement.comp_hom θ κ κ' _).symm)

/-! ## Resolutions next to other strands -/

/-- The augmented block is a resolution of its module next to all fixed strands. -/
def IsUniversalResolution (D : AugmentedBlock θ P) : Prop :=
  ∀ ⦃n' : ℕ⦄ ⦃P' : KLRWStructure Γ n'⦄ (κ : Placement P P'), (D.place κ).IsResolution

/-- The product with the augmented block `D₂` is a resolution of its module, for all fixed strands
to the left of, between and to the right of the two windows. -/
def ResolvesBeside (D₁ : AugmentedBlock θ P₁) (D₂ : AugmentedBlock θ P₂) : Prop :=
  ∀ ⦃n' : ℕ⦄ ⦃P' : KLRWStructure Γ n'⦄ (β : BiPlacement P₁ P₂ P'), (D₁.prod D₂ β).IsResolution

/-- If `D₁` resolves beside `D₂`, their product is a resolution next to all fixed strands. -/
lemma ResolvesBeside.isUniversalResolution_prod {D₁ : AugmentedBlock θ P₁}
    {D₂ : AugmentedBlock θ P₂} (h : D₁.ResolvesBeside D₂) (β : BiPlacement P₁ P₂ P') :
    (D₁.prod D₂ β).IsUniversalResolution := fun _ _ κ => by
  rw [place_prod]
  exact h _

/-- An augmented block with all summands in degree zero is a resolution if the augmentation is
injective modulo the ideal and maps the lift to the class of the idempotent of the state. -/
lemma isResolution_of_deg_eq_zero {D : AugmentedBlock θ P} (hdeg : ∀ a, D.complex.deg a = 0)
    (hinj : ∀ x ∈ leftModule D.complex 0, ∑ a, x a * D.augmentation a ∈ D.ideal → x = 0)
    (hlift : ∑ a, D.lift a * D.augmentation a - idemMorph θ D.state ∈ D.ideal) :
    D.IsResolution where
  exists_leftD_eq m x hx _ := by
    have h0 : x = 0 := funext fun a => hx.2 a (by rw [hdeg a]; omega)
    exact ⟨0, zero_mem _, by rw [h0, map_zero]⟩
  exists_leftD_eq_iff x hx := by
    refine ⟨fun ⟨w, hw, he⟩ => ?_, fun h => ⟨0, zero_mem _, by rw [hinj x hx h, map_zero]⟩⟩
    have h0 : w = 0 := funext fun a => hw.2 a (by rw [hdeg a]; omega)
    simp [← he, h0]
  sum_sub_mem := hlift

instance (Y : KLRWObject P) : Unique (single θ Y).complex.ι := inferInstanceAs (Unique Unit)

/-- The idempotent of the summand of `single θ Y`. -/
lemma leftIdem_single (Y : KLRWObject P) (a : (single θ Y).complex.ι) :
    leftIdem (single θ Y).complex a = idemMorph θ Y := leftIdem_eq_idemMorph rfl

/-- The differential of `single θ Y` is zero. -/
lemma leftComponent_single (Y : KLRWObject P) (a b : (single θ Y).complex.ι) :
    leftComponent (single θ Y).complex a b = 0 := leftComponent_eq_zero _ (Nat.succ_ne_zero 0).symm

/-- **One summand is a resolution**, next to all fixed strands. -/
theorem isUniversalResolution_single (Y : KLRWObject P) :
    (single θ Y).IsUniversalResolution := fun n' P' κ => by
  have hI : ((single θ Y).place κ).ideal = ⊥ := by
    rw [ideal, place_glued, single_glued, Finset.image_empty, cyclotomicIdeal_gluedBlock_empty]
  have hsum (x : (single θ Y).complex.ι → KLRWAlg θ P') :
      ∑ a, x a * ((single θ Y).place κ).augmentation a = x default * κ.hom θ (idemMorph θ Y) :=
    Fintype.sum_unique _
  refine isResolution_of_deg_eq_zero (fun _ => rfl) (fun x hx h => funext fun a => ?_) ?_
  · rw [hI, hsum, Ideal.mem_bot] at h
    rw [← mul_leftIdem_of_mem_leftModule hx a, κ.leftIdem_map_functor, leftIdem_single]
    exact h
  · rw [hI, hsum, Ideal.mem_bot]
    change κ.hom θ (idemMorph θ Y) * κ.hom θ (idemMorph θ Y) - idemMorph θ (κ.obj Y) = 0
    rw [← map_mul, (isIdempotentElem_idemMorph Y).eq, κ.hom_idemMorph, sub_self]

/-! ## The product with one summand -/

/-- An augmented block is a resolution if it is one after a renaming of the summands that respects
all data. -/
theorem IsResolution.of_equiv {C D : AugmentedBlock θ P} (hC : C.IsResolution)
    (e : C.complex.ι ≃ D.complex.ι) (hdeg : ∀ a, D.complex.deg (e a) = C.complex.deg a)
    (hidem : ∀ a, leftIdem D.complex (e a) = leftIdem C.complex a)
    (hd : ∀ a b, leftComponent D.complex (e a) (e b) = leftComponent C.complex a b)
    (hstate : D.state = C.state) (hglued : D.glued = C.glued)
    (hu : D.augmentation ∘ e = C.augmentation) (hv : D.lift ∘ e = C.lift) : D.IsResolution := by
  have hI : D.ideal = C.ideal := by rw [ideal, ideal, hstate, hglued]
  have hsum (x : D.complex.ι → KLRWAlg θ P) :
      ∑ a, x a * D.augmentation a = ∑ a, (x ∘ e) a * C.augmentation a := by
    rw [← hu]
    exact (e.sum_comp fun a => x a * D.augmentation a).symm
  have hdeg' (a) : D.complex.deg (e a) = 0 + C.complex.deg a := (hdeg a).trans (zero_add _).symm
  refine isResolution_of_isResolutionOn (rank := 0) (hi := 1) (fun _ => one_pos)
    (isResolutionOn_of_embedding e.injective (by simp) hdeg' hidem hd hC.exists_leftD_eq
      fun x hx => ?_) ?_
  · rw [hC.exists_leftD_eq_iff _ (comp_embedding_mem_leftModule hdeg' hidem hx.1),
      Submodule.mem_comap, Fintype.linearCombination_apply, hI]
    exact iff_of_eq (congrArg (· ∈ _) (hsum x).symm)
  · rw [hsum, hv, hI, hstate]
    exact hC.sum_sub_mem

/-! The products of a complex with one summand are the placed complexes. -/

section ProdSingle

variable (M₁ : IdempotentSumComplex (KLRWCat θ P₁)) (M₂ : IdempotentSumComplex (KLRWCat θ P₂))
variable (Y₁ : KLRWObject P₁) (Y₂ : KLRWObject P₂) (β : BiPlacement P₁ P₂ P')

lemma leftIdem_prod_single (a : M₁.ι × (single θ Y₂).complex.ι) :
    leftIdem (β.prod M₁ (single θ Y₂).complex) a = (β.fst Y₂).hom θ (leftIdem M₁ a.1) := by
  rw [β.leftIdem_prod, leftIdem_single, β.tmul_idemMorph_right]

lemma leftIdem_single_prod (a : (single θ Y₁).complex.ι × M₂.ι) :
    leftIdem (β.prod (single θ Y₁).complex M₂) a = (β.snd Y₁).hom θ (leftIdem M₂ a.2) := by
  rw [β.leftIdem_prod, leftIdem_single, β.tmul_idemMorph_left]

lemma leftComponent_prod_single (a b : M₁.ι × (single θ Y₂).complex.ι) :
    leftComponent (β.prod M₁ (single θ Y₂).complex) a b =
      (β.fst Y₂).hom θ (leftComponent M₁ a.1 b.1) := by
  classical
  rw [β.leftComponent_prod, leftIdem_single, ite_eq_left (Subsingleton.elim _ _),
    leftComponent_single, map_zero, smul_zero, ite_self, add_zero, β.tmul_idemMorph_right]

lemma leftComponent_single_prod (a b : (single θ Y₁).complex.ι × M₂.ι) :
    leftComponent (β.prod (single θ Y₁).complex M₂) a b =
      (β.snd Y₁).hom θ (leftComponent M₂ a.2 b.2) := by
  classical
  rw [β.leftComponent_prod, leftIdem_single, leftComponent_single, map_zero, LinearMap.zero_apply,
    ite_self, zero_add, ite_eq_left (Subsingleton.elim _ _), β.tmul_idemMorph_left]
  exact one_zsmul _

end ProdSingle

/-- **The product with one summand.** If `D₁` is a resolution next to all fixed strands, so is its
product with one summand `A e_Y`. This is the base of the induction by which the second block is
built. -/
theorem IsUniversalResolution.resolvesBeside_single {D₁ : AugmentedBlock θ P₁}
    (hD₁ : D₁.IsUniversalResolution) (Y : KLRWObject P₂) : D₁.ResolvesBeside (single θ Y) :=
  fun n' P' β => by
  refine (hD₁ (β.fst Y)).of_equiv (Equiv.prodUnique D₁.complex.ι (single θ Y).complex.ι).symm
    (fun _ => rfl) (fun a => ?_) (fun a b => ?_) rfl ?_ (funext fun a => ?_) (funext fun a => ?_)
  · exact (leftIdem_prod_single _ Y β _).trans ((β.fst Y).leftIdem_map_functor _ _).symm
  · exact (leftComponent_prod_single _ Y β _ _).trans
      ((β.fst Y).leftComponent_map_functor _ _ _).symm
  · rw [prod_glued, single_glued, Finset.image_empty, Finset.union_empty]
    rfl
  · exact β.tmul_idemMorph_right θ _ Y
  · exact β.tmul_idemMorph_right θ _ Y

/-- **The product of one summand without strands.** If `P₁` has no strands and the product of the
augmented block `single θ Y` of `P₁` with `D` is a resolution in all pairs of windows, then `D` is a
resolution next to all fixed strands. -/
theorem ResolvesBeside.isUniversalResolution {Y : KLRWObject P₁} {D : AugmentedBlock θ P₂}
    (hD : (single θ Y).ResolvesBeside D) (h : P₁.numStrands = 0) : D.IsUniversalResolution :=
  fun n' P' κ => by
  refine (hD (κ.ofEmptyFst h)).of_equiv (Equiv.uniqueProd D.complex.ι (single θ Y).complex.ι)
    (fun a => (Nat.zero_add (D.complex.deg a.2)).symm) (fun a => ?_) (fun a b => ?_) rfl ?_
    (funext fun a => ?_) (funext fun a => ?_)
  · exact (κ.leftIdem_map_functor _ a.2).trans
      (leftIdem_single_prod D.complex Y (κ.ofEmptyFst h) a).symm
  · exact (κ.leftComponent_map_functor _ a.2 b.2).trans
      (leftComponent_single_prod D.complex Y (κ.ofEmptyFst h) a b).symm
  · rw [prod_glued, single_glued, Finset.image_empty, Finset.empty_union]
    rfl
  · exact ((κ.ofEmptyFst h).tmul_idemMorph_left θ Y _).symm
  · exact ((κ.ofEmptyFst h).tmul_idemMorph_left θ Y _).symm

end AugmentedBlock

end KLRW
