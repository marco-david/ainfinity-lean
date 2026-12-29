/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.AugmentedCone
public import KLRW.FreeStrand.CupModuleEquiv
public import KLRW.FreeStrand.NamedCone

/-! # The resolution of a cup module by an iterated cone with general augmentations

Let `P` have two red strands and weight zero, and let the parameters be units. An iterated cone `T`
of resolutions of the standard modules of *named* states `Y k`, one in every far class of states
whose blocks are minuscule words, resolves the cup module of the state `Y k₀`, if no other
named state has degree zero. In
`KLRW/FreeStrand/NamedCone.lean` the first summand of the block of `k` is `A e_{Y k}`; here the
augmentations of the blocks are arbitrary (`KLRW.IsAugmentedCone`). The first kind of cone is a
special case of the second (`KLRW.IsNamedCone.isAugmentedCone`).

The case of interest is a cone over *retracts* of cubes (`KLRW/FreeStrand/RetractCone.lean`).

## Main definitions

* `KLRW.IsNamedFamily Y`: the states `Y k` represent every far class of states whose blocks are
  minuscule words exactly once.
* `KLRW.namedCupAugmentation`: the augmentation to the cup module.
* `KLRW.IsAugmentedCone.projectiveResolution`: the projective resolution of the cup module.

## Main statements

* `KLRW.IsAugmentedCone.withFarReps`: from named states to the chosen states of the far classes.
* `KLRW.IsAugmentedCone.coe_namedCupAugmentation`,
  `KLRW.IsAugmentedCone.namedCupAugmentation_surjective`,
  `KLRW.IsAugmentedCone.ker_namedCupAugmentation`: the augmentation to the cup module.
* `KLRW.IsNamedCone.isAugmentedCone`: the cones of `KLRW/FreeStrand/NamedCone.lean` satisfy the
  conditions of this file.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2} {κ : Type*}

/-! ## Named states -/

/-- The states `Y k` represent every far class of states whose blocks are minuscule words exactly
once. -/
structure IsNamedFamily (Y : κ → KLRWObject P) : Prop where
  /-- The blocks of the named states are minuscule words. -/
  isBlockMinuscule : ∀ k, (Y k).IsBlockMinuscule
  /-- Different names belong to different far classes. -/
  eq_of_isFarReachable : ∀ k l, (Y k).IsFarReachable (Y l) → k = l
  /-- Every state whose blocks are minuscule words is in the far class of a named state. -/
  exists_isFarReachable : ∀ X : KLRWObject P, X.IsBlockMinuscule → ∃ k, X.IsFarReachable (Y k)

/-- A family of named states with other names. -/
lemma IsNamedFamily.comp_equiv {κ' : Type*} {Y : κ → KLRWObject P} (hY : IsNamedFamily Y)
    (e : κ' ≃ κ) : IsNamedFamily (Y ∘ e) where
  isBlockMinuscule k := hY.isBlockMinuscule (e k)
  eq_of_isFarReachable k l h := e.injective (hY.eq_of_isFarReachable (e k) (e l) h)
  exists_isFarReachable X hX :=
    let ⟨k, hk⟩ := hY.exists_isFarReachable X hX
    ⟨e.symm k, by rwa [Function.comp_apply, e.apply_symm_apply]⟩

/-- **The bijection between the names and the chosen states**: it sends `k` to the chosen state of
the far class of `Y k`. -/
noncomputable def IsNamedFamily.repEquiv {Y : κ → KLRWObject P} (hY : IsNamedFamily Y) :
    κ ≃ BlockRep P :=
  .ofBijective (fun k => ⟨(Y k).farRep, (Y k).farRep_farRep,
      (Y k).isFarReachable_farRep.isBlockMinuscule (hY.isBlockMinuscule k)⟩) <| by
    refine ⟨fun k l h => hY.eq_of_isFarReachable k l ?_, fun i => ?_⟩
    · have h' : (Y k).farRep = (Y l).farRep := congrArg Subtype.val h
      exact (Y k).isFarReachable_farRep.symm.trans (h' ▸ (Y l).isFarReachable_farRep)
    · obtain ⟨k, hk⟩ := hY.exists_isFarReachable i.1 i.2.2
      exact ⟨k, Subtype.ext (hk.farRep_eq.symm.trans i.2.1)⟩

/-- The state of `repEquiv k` is the chosen state of the far class of `Y k`. -/
lemma IsNamedFamily.coe_repEquiv {Y : κ → KLRWObject P} (hY : IsNamedFamily Y) (k : κ) :
    (hY.repEquiv k).1 = (Y k).farRep := rfl

/-- The state of `repEquiv k` is in the far class of `Y k`. -/
lemma IsNamedFamily.isFarReachable_repEquiv {Y : κ → KLRWObject P} (hY : IsNamedFamily Y) (k : κ) :
    (hY.repEquiv k).1.IsFarReachable (Y k) := (Y k).isFarReachable_farRep

/-! ## From named states to chosen states -/

/-- The elements `w k a`, followed by the far morphism to the chosen state of the far class of
`Y k`, as a family over the chosen states. -/
noncomputable def farRepColumns {ι : Type*} {Y : κ → KLRWObject P} (hY : IsNamedFamily Y)
    (w : κ → ι → KLRWAlg θ P) (i : BlockRep P) (a : ι) : KLRWAlg θ P :=
  w (hY.repEquiv.symm i) a * farMorph θ (Y (hY.repEquiv.symm i)) (Y (hY.repEquiv.symm i)).farRep

/-- The value of `farRepColumns` at the chosen state of the far class of `Y k`. -/
lemma farRepColumns_repEquiv {ι : Type*} {Y : κ → KLRWObject P} (hY : IsNamedFamily Y)
    (w : κ → ι → KLRWAlg θ P) (k : κ) :
    farRepColumns hY w (hY.repEquiv k) = fun a => w k a * farMorph θ (Y k) (Y k).farRep := by
  funext a
  rw [farRepColumns, Equiv.symm_apply_apply]

variable [LinearOrder V] {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {Y : κ → KLRWObject P} {lo hi : κ → ℕ}

section Augmentation

variable {w : κ → T.ι → KLRWAlg θ P} (hY : IsNamedFamily Y)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

variable (T w) in
/-- **The augmentation to the cup module of `Y k₀`**: a tuple `x` of degree zero is sent to the
class of `∑ a, x a * w k₀ a` in `A / A f A`, where `f` is the violated idempotent
(`KLRW.IsAugmentedCone.coe_namedCupAugmentation`). -/
noncomputable def namedCupAugmentation (k₀ : κ) :
    leftModule T 0 →ₗ[KLRWAlg θ P] Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ (Y k₀)) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} :=
  ((hY.isFarReachable_repEquiv k₀).cupModuleEquiv θ).toLinearMap ∘ₗ
    (LinearMap.proj (hY.repEquiv k₀) ∘ₗ totalAugmentation hr ht hu ∘ₗ
      augmentedClasses (farRepColumns hY w)) ∘ₗ
    (leftModule T 0).subtype

end Augmentation

namespace IsAugmentedCone

variable {w : κ → T.ι → KLRWAlg θ P} (hT : IsAugmentedCone T rank Y lo hi w)
include hT

omit [DecidableRel Γ.Adj] in
/-- The boundaries of a block do not change if the augmentation is followed by a far morphism. -/
lemma isResolutionOn_mul_farMorph (k : κ) :
    IsResolutionOn T rank (lo k) (hi k) (Y k).farRep.lastBlockLength
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P)
        fun a => w k a * farMorph θ (Y k) (Y k).farRep) (standardIdeal θ (Y k).farRep)) := by
  rw [lastBlockLength_farRep]
  refine (hT.isResolutionOn_block k).congr fun x _ => ?_
  have hx : (∑ a, x a * w k a) * idemMorph θ (Y k) = ∑ a, x a * w k a := by
    simp only [Finset.sum_mul, mul_assoc, hT.mul_idemMorph]
  have h := mul_farMorph_mem_standardIdeal_iff (Y k).isFarReachable_farRep.symm hx
  rw [Finset.sum_mul] at h
  simpa only [Submodule.mem_comap, Fintype.linearCombination_apply, smul_eq_mul, mul_assoc]
    using h.symm

omit [DecidableRel Γ.Adj] in
/-- The surjectivity of the augmentation is preserved by a far morphism. -/
lemma exists_sub_mem_farRep (k : κ) :
    ∃ x ∈ leftModuleOn T rank (lo k) (hi k) (Y k).farRep.lastBlockLength,
      ∑ a, x a * (w k a * farMorph θ (Y k) (Y k).farRep) - idemMorph θ (Y k).farRep ∈
        standardIdeal θ (Y k).farRep := by
  obtain ⟨x, hx, h⟩ := hT.exists_sub_mem k
  have hf := (Y k).isFarReachable_farRep
  refine ⟨farMorph θ (Y k).farRep (Y k) • x, Submodule.smul_mem _ _
    ((lastBlockLength_farRep (Y k)).symm ▸ hx), ?_⟩
  have h' := Ideal.mul_mem_left _ (farMorph θ (Y k).farRep (Y k))
    (mul_farMorph_mem_standardIdeal hf.symm h)
  rw [sub_mul, mul_sub, idemMorph_mul_of_mem _ (farMorph_mem_klrwHom θ _ _),
    farMorph_mul_farMorph_symm θ hf] at h'
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc] using h'

omit [DecidableRel Γ.Adj] in
/-- The leading components of the cone, followed by far morphisms. -/
lemma sum_sub_mem_farRep {k l : κ} (hkl : (Y k).lastBlockLength = (Y l).lastBlockLength + 1)
    {a : T.ι} (h₁ : lo k ≤ rank a) (h₂ : rank a < hi k) (hd : T.deg a = (Y k).lastBlockLength) :
    ∑ b, leftComponent T a b * (w l b * farMorph θ (Y l) (Y l).farRep) -
        w k a * farMorph θ (Y k) (Y k).farRep * moveElt θ (Y k).farRep (Y l).farRep ∈
      standardIdeal θ (Y l).farRep := by
  have h := mul_farMorph_mem_standardIdeal (Y l).isFarReachable_farRep.symm
    (hT.sum_sub_mem k l hkl a h₁ h₂ hd)
  rw [mul_assoc (w k a), farMorph_mul_moveElt θ (Y k).isFarReachable_farRep.symm,
    ← moveElt_mul_farMorph θ (Y k) (Y l).isFarReachable_farRep.symm]
  simpa only [sub_mul, Finset.sum_mul, mul_assoc] using h

/-- **The cone over the chosen states.** An iterated cone over named states is an iterated cone over
the chosen states, with the augmentations followed by the far morphisms. -/
theorem withFarReps (hY : IsNamedFamily Y) :
    IsAugmentedCone T rank (fun i : BlockRep P => i.1) (lo ∘ hY.repEquiv.symm)
      (hi ∘ hY.repEquiv.symm) (farRepColumns hY w) := by
  constructor
  case isTriangular => exact hT.isTriangular
  all_goals simp only [hY.repEquiv.surjective.forall, hY.repEquiv.surjective.exists,
    Function.comp_apply, Equiv.symm_apply_apply, hY.coe_repEquiv, farRepColumns_repEquiv, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  case isResolutionOn_block => exact hT.isResolutionOn_mul_farMorph
  case exists_sub_mem => exact hT.exists_sub_mem_farRep
  all_goals try simp only [lastBlockLength_farRep]
  · exact hT.exists_mem
  · exact hT.disjoint
  · exact hT.hi_le_lo
  · exact hT.leftComponent_eq_zero
  · exact fun k a => by rw [mul_assoc, mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ _ _)]
  · exact fun k a h => by rw [hT.eq_zero k a h, zero_mul]
  · exact fun k l hkl a => hT.sum_sub_mem_farRep hkl

/-! ## The projective resolution -/

variable (hY : IsNamedFamily Y) (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

omit hT in
/-- The augmentation of the complex of standard modules, after the classes of a tuple. -/
lemma coe_totalAugmentation_augmentedClasses {lo hi : BlockRep P → ℕ}
    {w : BlockRep P → T.ι → KLRWAlg θ P}
    (hT : IsAugmentedCone T rank (fun i : BlockRep P => i.1) lo hi w) (x : T.ι → KLRWAlg θ P)
    (i : BlockRep P) : (totalAugmentation hr ht hu (augmentedClasses w x) i :
      KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) =
        Submodule.Quotient.mk (∑ a, x a * w i a) :=
  coe_totalAugmentation hr ht hu (hT.coe_augmentedClasses x i)

/-- The augmentation sends `x` to the class of `∑ a, x a * w k₀ a`. -/
lemma coe_namedCupAugmentation (k₀ : κ) (x : leftModule T 0) :
    (namedCupAugmentation T w hY hr ht hu k₀ x :
      KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) =
        Submodule.Quotient.mk (∑ a, x.1 a * w k₀ a) := by
  have h := (hT.withFarReps hY).coe_totalAugmentation_augmentedClasses hr ht hu x.1
    (hY.repEquiv k₀)
  refine (coe_cupModuleEquiv (hY.isFarReachable_repEquiv k₀) h).trans
    (congrArg Submodule.Quotient.mk ?_)
  simp only [farRepColumns_repEquiv, hY.coe_repEquiv, Finset.sum_mul, mul_assoc,
    farMorph_mul_farMorph_symm θ (Y k₀).isFarReachable_farRep.symm, hT.mul_idemMorph]

/-- **The augmentation is surjective.** -/
theorem namedCupAugmentation_surjective (k₀ : κ) :
    Function.Surjective (namedCupAugmentation T w hY hr ht hu k₀) := fun z => by
  obtain ⟨z, rfl⟩ := ((hY.isFarReachable_repEquiv k₀).cupModuleEquiv θ).surjective z
  obtain ⟨z, rfl⟩ := Function.surjective_eval (β := fun i : BlockRep P => Submodule.span
    (KLRWAlg θ P) {(Submodule.Quotient.mk (idemMorph θ i.1) :
      KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}) (hY.repEquiv k₀) z
  obtain ⟨y, hy, rfl⟩ := (map_totalAugmentation_standardDegreePart_zero hr ht hu).ge
    (Submodule.mem_top (x := z))
  obtain ⟨x, hx, rfl⟩ := (hT.withFarReps hY).exists_augmentedClasses_eq hy
  exact ⟨⟨x, hx.1⟩, rfl⟩

include hw in
/-- **Exactness in degree zero.** If no named state other than `Y k₀` has degree zero, the kernel of
the augmentation is the image of the first differential. -/
theorem ker_namedCupAugmentation {k₀ : κ} (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    LinearMap.ker (namedCupAugmentation T w hY hr ht hu k₀) =
      LinearMap.range (leftDRestrict T 0) := by
  have hT' := hT.withFarReps hY
  ext x
  rw [mem_range_leftDRestrict_iff, hT'.exists_leftD_eq_iff hw hr ht hu x.2, LinearMap.mem_ker,
    namedCupAugmentation, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun h => funext fun i => ?_, fun h => congrFun h _⟩
  by_cases hi : i = hY.repEquiv k₀
  · exact hi ▸ h
  · refine Subtype.ext ((coe_totalAugmentation hr ht hu (a := 0) ?_).trans rfl)
    have h := hT'.augmentedClasses_mem x.2 i fun h => hi ?_
    · exact (congrArg Subtype.val h).trans rfl
    · obtain ⟨l, rfl⟩ := hY.repEquiv.surjective i
      exact congrArg _ (h₀ l ((Y l).lastBlockLength_farRep.symm.trans h))

/-- **The projective resolution of a cup module by an iterated cone with general augmentations.**
Let `P` have two red strands and weight zero, and let the parameters be units. Let `T` be an
iterated cone of resolutions of the standard modules of the named states `Y k`, and suppose that at
most the state `Y k₀` has degree zero. Then the complex of projective left modules of `T` is a
projective resolution of the cup module of `Y k₀`, the submodule of `A / A f A` generated by the
class of the idempotent of `Y k₀`. Here `f` is the violated idempotent. -/
noncomputable def projectiveResolution {k₀ : κ} (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ (Y k₀)) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  leftProjectiveResolutionOfSurjective T (namedCupAugmentation T w hY hr ht hu k₀)
    ((hT.withFarReps hY).exists_leftD_eq hw ht hu)
    (hT.namedCupAugmentation_surjective hY hr ht hu k₀)
    (hT.ker_namedCupAugmentation hY hw hr ht hu h₀)

/-- The complex of `projectiveResolution` is the complex of projective left modules of `T`. -/
@[simp] lemma projectiveResolution_complex {k₀ : κ}
    (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    (hT.projectiveResolution hY hw hr ht hu h₀).complex = leftChainComplex T := rfl

end IsAugmentedCone

/-! ## Cones with one summand of lowest degree in every block -/

namespace IsNamedCone

variable {v : κ → T.ι} (hT : IsNamedCone T rank Y lo hi v)
include hT

/-- The states of an iterated cone over named states are a named family. -/
theorem isNamedFamily : IsNamedFamily Y :=
  ⟨hT.isBlockMinuscule, hT.eq_of_isFarReachable, hT.exists_isFarReachable⟩

omit [DecidableRel Γ.Adj] [LinearOrder V] hT in
open Classical in
/-- The sum of the augmentation with a single entry. -/
lemma sum_mul_single (k : κ) (x : T.ι → KLRWAlg θ P) : ∑ a, x a *
    (Pi.single (v k) (idemMorph θ (Y k)) : T.ι → KLRWAlg θ P) a = x (v k) * idemMorph θ (Y k) := by
  rw [Finset.sum_eq_single (v k) (fun a _ ha => by rw [Pi.single_eq_of_ne ha, mul_zero])
    (by simp), Pi.single_eq_same]

/-- The summand `v k` is the module `A e_{Y k}`. -/
lemma leftIdem_eq (k : κ) : leftIdem T (v k) = idemMorph θ (Y k) := by
  rw [leftIdem_eq_idemMorph (hT.idem_eq k), hT.obj_eq]

open Classical in
/-- **An iterated cone over named states is an iterated cone with general augmentations**: the
augmentation of the block of `k` has the single entry `e_{Y k}` at the summand `v k`. -/
theorem isAugmentedCone :
    IsAugmentedCone T rank Y lo hi fun k => Pi.single (v k) (idemMorph θ (Y k)) := by
  refine ⟨hT.exists_mem, hT.disjoint, hT.hi_le_lo, hT.isTriangular, hT.leftComponent_eq_zero,
    fun k a => ?_, fun k a h => Pi.single_eq_of_ne ?_ _, fun k => ?_, fun k => ?_,
    fun k l hkl a h₁ h₂ hd => ?_⟩
  · by_cases ha : a = v k
    · rw [ha, Pi.single_eq_same, (isIdempotentElem_idemMorph (Y k)).eq]
    · rw [Pi.single_eq_of_ne ha, zero_mul]
  · rintro rfl
    exact h ⟨⟨(hT.rank_eq k).ge, (hT.rank_eq k).trans_lt (hT.lo_lt_hi k)⟩, hT.deg_eq k⟩
  · refine (hT.isResolutionOn_block k).congr fun x hx => ?_
    have hx' := hT.leftIdem_eq k ▸ hx.1.1 (v k)
    rw [Submodule.mem_comap, Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [smul_eq_mul, sum_mul_single, hx', LinearMap.proj_apply]
  · refine ⟨Pi.single (v k) (idemMorph θ (Y k)), ⟨?_, fun a ha => Pi.single_eq_of_ne ?_ _⟩, ?_⟩
    · rw [← hT.deg_eq k, ← hT.leftIdem_eq k]
      exact single_leftIdem_mem_leftModule (v k)
    · rintro rfl
      exact ha ⟨(hT.rank_eq k).ge, (hT.rank_eq k).trans_lt (hT.lo_lt_hi k)⟩
    · rw [sum_mul_single, Pi.single_eq_same, (isIdempotentElem_idemMorph (Y k)).eq, sub_self]
      exact zero_mem _
  · obtain rfl := hT.eq_of_deg_eq k a h₁ h₂ hd
    rw [sum_mul_single, Pi.single_eq_same, ← hT.leftComponent_eq_moveElt k l hkl,
      ← hT.leftIdem_eq l, ← hT.leftIdem_eq k, leftIdem_mul_leftComponent,
      leftComponent_mul_leftIdem, sub_self]
    exact zero_mem _

end IsNamedCone

end KLRW
