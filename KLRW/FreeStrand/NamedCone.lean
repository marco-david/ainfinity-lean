/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ChangeOfObjects
public import KLRW.FreeStrand.CupResolution

/-! # Iterated cones over named representatives of the far classes

Let `P` have two red strands and weight zero, and let the parameters be units. The complexes of
`KLRW/FreeStrand/StandardCone.lean` that resolve the cup modules (`KLRW.IsStandardCone`) have one
block for every element of `KLRW.BlockRep P`, that is, for the state of every far class that
`Quotient.out` chooses. An explicit complex cannot use these states, because the choice is not
computable: it names its own state `Y k` in every far class. This file states the conditions for
named states (`KLRW.IsNamedCone`) and deduces the projective resolution.

## Main definitions

* `KLRW.IsNamedCone T rank Y lo hi v`: the states `Y k` represent every far class of states whose
  blocks are minuscule words exactly once, and `T` is an iterated cone of resolutions of their
  standard modules along the complex of standard modules.
* `KLRW.withFarReps T`: the complex `T` with the chosen states of the far classes as objects.
* `KLRW.IsNamedCone.repEquiv`: the bijection between the names and the chosen states.
* `KLRW.IsNamedCone.namedAugmentation`: the augmentation of `T` to the cup module of `Y k₀`.
* `KLRW.IsNamedCone.projectiveResolution`: if no named state other than `Y k₀` has degree zero, the
  complex of projective left modules of `T` is a projective resolution of the cup module of `Y k₀`.

## Main statements

* `KLRW.IsNamedCone.isStandardCone`: if `T` is a cone over named states, then `withFarReps T` is a
  cone over the chosen states.
* `KLRW.IsNamedCone.exists_leftD_eq`: every cycle of `T` of positive degree is a boundary.
* `KLRW.IsNamedCone.coe_namedAugmentation`: the augmentation sends a tuple to the class of its
  component at the first summand of the block of `k₀`.

## Proof

Replace the object of every summand of `T` by the chosen state of its far class. The far morphisms
between the two states are mutually inverse isomorphisms, so this is a change of objects
(`KLRW.IsObjectChange`). They transport the ideals of the standard modules
(`KLRW.mul_farMorph_mem_standardIdeal`) and the elements `KLRW.moveElt`. So the new complex
satisfies the conditions of `KLRW.IsStandardCone`, and its exactness gives the exactness of `T`.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

/-! ## The chosen states as objects -/

section ChangeOfObjects

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {X : T.ι → KLRWObject P}
variable {p q : T.ι → KLRWAlg θ P} {n : ℕ}

/-- **The isomorphism of the projective modules** of `T` and of the complex with the new objects:
right multiplication by the isomorphisms `q`. Its inverse is right multiplication by `p`. -/
noncomputable def leftModuleEquivWithObjects (h : IsObjectChange T X p q) (n : ℕ) :
    leftModule T n ≃ₗ[KLRWAlg θ P] leftModule (withObjects T X p q h) n :=
  { (tupleMulRight q).restrict fun _ hx => tupleMulRight_mem_leftModule_withObjects h hx with
    invFun := (tupleMulRight p).restrict fun _ hx => tupleMulRight_mem_leftModule h hx
    left_inv := fun x => Subtype.ext (tupleMulRight_tupleMulRight_of_mem_leftModule h x.2)
    right_inv := fun x =>
      Subtype.ext (tupleMulRight_tupleMulRight_of_mem_leftModule_withObjects h x.2) }

/-- The isomorphism multiplies the component at `a` by `q a` on the right. -/
lemma coe_leftModuleEquivWithObjects_apply (h : IsObjectChange T X p q)
    (x : leftModule T n) (a : T.ι) :
    (leftModuleEquivWithObjects h n x).1 a = x.1 a * q a := rfl

/-- The isomorphisms of the projective modules commute with the differentials. -/
lemma leftDRestrict_comp_leftModuleEquivWithObjects (h : IsObjectChange T X p q) (n : ℕ) :
    leftDRestrict (withObjects T X p q h) n ∘ₗ (leftModuleEquivWithObjects h (n + 1)).toLinearMap =
      (leftModuleEquivWithObjects h n).toLinearMap ∘ₗ leftDRestrict T n :=
  LinearMap.ext fun x => Subtype.ext (leftD_withObjects_tupleMulRight h x.1)

/-- The boundaries of `T` are the tuples that are sent to boundaries of the complex with the new
objects. -/
lemma comap_range_leftDRestrict_withObjects (h : IsObjectChange T X p q) (n : ℕ) :
    (LinearMap.range (leftDRestrict (withObjects T X p q h) n)).comap
      (leftModuleEquivWithObjects h n).toLinearMap = LinearMap.range (leftDRestrict T n) := by
  rw [← LinearEquiv.range_comp (leftModuleEquivWithObjects h (n + 1)),
    leftDRestrict_comp_leftModuleEquivWithObjects, LinearMap.range_comp]
  exact Submodule.comap_map_eq_of_injective (leftModuleEquivWithObjects h n).injective _

variable (T) in
/-- The far morphisms between the objects of `T` and the chosen states of their far classes are a
change of objects. -/
lemma isObjectChange_farRep : IsObjectChange T (fun a => (T.obj a).toKLRWObject.farRep)
    (fun a => farMorph θ (T.obj a).toKLRWObject.farRep (T.obj a).toKLRWObject)
    (fun a => farMorph θ (T.obj a).toKLRWObject (T.obj a).toKLRWObject.farRep) where
  left_mem _ := farMorph_mem_klrwHom θ _ _
  right_mem _ := farMorph_mem_klrwHom θ _ _
  left_mul_right _ := farMorph_mul_farMorph_symm θ (isFarReachable_farRep _)
  right_mul_left _ := farMorph_mul_farMorph_symm θ (isFarReachable_farRep _).symm

variable (T) in
/-- The complex `T`, in which the object of every summand is replaced by the chosen state of its
far class. -/
@[reducible]
noncomputable def withFarReps : IdempotentSumComplex (KLRWCat θ P) :=
  withObjects T _ _ _ (isObjectChange_farRep T)

/-- If the idempotent of a summand of `T` is the identity, so is that of `withFarReps T`. -/
lemma idem_withFarReps {a : T.ι} (ha : T.idem a = 𝟙 _) : (withFarReps T).idem a = 𝟙 _ := by
  refine KLRWCat.hom_ext ?_
  rw [KLRWCat.id_val]
  change (KLRWAlg.flip θ (_ * leftIdem T a * _)).unop = _
  rw [leftIdem_eq_idemMorph ha, mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ _ _),
    farMorph_mul_farMorph_symm θ (isFarReachable_farRep _), KLRWAlg.flip_idemMorph,
    MulOpposite.unop_op]

end ChangeOfObjects

/-! ## The transport of the standard modules -/

/-- An element `x` with `x * e_W = x` lies in the ideal of the standard module of `W` if and only if
its product with the far morphism from `Y` to `W` lies in the ideal of `Y`. -/
lemma mul_farMorph_mem_standardIdeal_iff {V : Type*} [DecidableEq V] [Fintype V]
    {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S]
    {θ : KLRWParams S Γ} {W Y : KLRWObject P} (h : W.IsFarReachable Y) {x : KLRWAlg θ P}
    (hx : x * idemMorph θ W = x) :
    x * farMorph θ W Y ∈ standardIdeal θ Y ↔ x ∈ standardIdeal θ W := by
  refine ⟨fun hm => ?_, mul_farMorph_mem_standardIdeal h⟩
  have := mul_farMorph_mem_standardIdeal h.symm hm
  rwa [mul_assoc, farMorph_mul_farMorph_symm θ h, hx] at this

/-- The chosen state of a far class has the degree of the states of the class. -/
lemma KLRWObject.lastBlockLength_farRep {V : Type*} [DecidableEq V] [Fintype V]
    {Γ : SimpleGraph V} {numRed : ℕ} {P : KLRWStructure Γ numRed} (Y : KLRWObject P) :
    Y.farRep.lastBlockLength = Y.lastBlockLength :=
  Y.isFarReachable_farRep.lastBlockLength_eq

/-- The isomorphism of the cup modules of two states `X` and `Y` of a far class sends the class of
`y` to the class of `y * farMorph θ X Y`. -/
lemma coe_cupModuleEquiv {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
    {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X Y : KLRWObject P}
    (h : X.IsFarReachable Y) {w : Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}}
    {y : KLRWAlg θ P} (hw : w.1 = Submodule.Quotient.mk y) :
    (h.cupModuleEquiv θ w).1 = Submodule.Quotient.mk (y * farMorph θ X Y) := by
  obtain ⟨w, hw'⟩ := w
  obtain rfl : w = Submodule.Quotient.mk y := hw
  rfl

/-! ## Cones over named states -/

variable {V : Type u} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ 2} {κ : Type*}

/-- The complex `T` is an iterated cone of resolutions of the standard modules of the named states
`Y k`. The states `Y k` represent every far class of states whose blocks are minuscule words exactly
once. The summands of `T` are divided into blocks, one for every name `k`: the block of `k` consists
of the summands with rank in the interval `[lo k, hi k)`, and its first summand `v k` is the
projective module `A e_{Y k}` in the degree of `Y k`. The block of `k` is a resolution of the
standard module of `Y k`, and the components between the first summands of the blocks are the
elements `moveElt θ (Y k) (Y l)` of the differential of the complex of standard modules. This is
`KLRW.IsStandardCone` with named states in the place of the chosen ones. -/
structure IsNamedCone (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ)
    (Y : κ → KLRWObject P) (lo hi : κ → ℕ) (v : κ → T.ι) : Prop where
  /-- The blocks of the named states are minuscule words. -/
  isBlockMinuscule : ∀ k, (Y k).IsBlockMinuscule
  /-- Different names belong to different far classes. -/
  eq_of_isFarReachable : ∀ k l, (Y k).IsFarReachable (Y l) → k = l
  /-- Every state whose blocks are minuscule words is in the far class of a named state. -/
  exists_isFarReachable : ∀ X : KLRWObject P, X.IsBlockMinuscule → ∃ k, X.IsFarReachable (Y k)
  /-- The summand `v k` is the first one of the block of `k`. -/
  rank_eq : ∀ k, rank (v k) = lo k
  /-- The block of `k` contains the rank of `v k`. -/
  lo_lt_hi : ∀ k, lo k < hi k
  /-- The object of the summand `v k` is the state `Y k`. -/
  obj_eq : ∀ k, (T.obj (v k)).toKLRWObject = Y k
  /-- The idempotent of the summand `v k` is the identity. -/
  idem_eq : ∀ k, T.idem (v k) = 𝟙 _
  /-- The degree of the summand `v k` is the degree of `Y k`. -/
  deg_eq : ∀ k, T.deg (v k) = (Y k).lastBlockLength
  /-- The block of `k` has no other summand of this degree. -/
  eq_of_deg_eq : ∀ k a, lo k ≤ rank a → rank a < hi k → T.deg a = (Y k).lastBlockLength → a = v k
  /-- Every summand lies in a block. -/
  exists_mem : ∀ a, ∃ k, lo k ≤ rank a ∧ rank a < hi k
  /-- The intervals of different names are disjoint. -/
  disjoint : ∀ k l, k ≠ l → hi k ≤ lo l ∨ hi l ≤ lo k
  /-- The blocks are ordered by the degrees of the named states. -/
  hi_le_lo : ∀ k l, (Y k).lastBlockLength < (Y l).lastBlockLength → hi k ≤ lo l
  /-- The differential lowers the rank. -/
  isTriangular : IsTriangular T rank
  /-- The block of `k` is a resolution of the standard module of `Y k`. -/
  isResolutionOn_block : ∀ k, IsResolutionOn T rank (lo k) (hi k) (Y k).lastBlockLength
    (Submodule.comap (LinearMap.proj (v k)) (standardIdeal θ (Y k)))
  /-- There are no components between different blocks of the same degree. -/
  leftComponent_eq_zero : ∀ k l, k ≠ l → (Y k).lastBlockLength = (Y l).lastBlockLength → ∀ a b,
    lo k ≤ rank a → rank a < hi k → lo l ≤ rank b → rank b < hi l → leftComponent T a b = 0
  /-- The components between the first summands of the blocks. -/
  leftComponent_eq_moveElt : ∀ k l, (Y k).lastBlockLength = (Y l).lastBlockLength + 1 →
    leftComponent T (v k) (v l) = moveElt θ (Y k) (Y l)

namespace IsNamedCone

variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {Y : κ → KLRWObject P}
variable {lo hi : κ → ℕ} {v : κ → T.ι} (hT : IsNamedCone T rank Y lo hi v)

/-! ### The bijection with the chosen states -/

/-- **The bijection between the names and the chosen states**: it sends `k` to the chosen state of
the far class of `Y k`. -/
noncomputable def repEquiv : κ ≃ BlockRep P :=
  .ofBijective (fun k => ⟨(Y k).farRep, (Y k).farRep_farRep,
      (Y k).isFarReachable_farRep.isBlockMinuscule (hT.isBlockMinuscule k)⟩) <| by
    refine ⟨fun k l h => hT.eq_of_isFarReachable k l ?_, fun i => ?_⟩
    · have h' : (Y k).farRep = (Y l).farRep := congrArg Subtype.val h
      exact (Y k).isFarReachable_farRep.symm.trans (h' ▸ (Y l).isFarReachable_farRep)
    · obtain ⟨k, hk⟩ := hT.exists_isFarReachable i.1 i.2.2
      exact ⟨k, Subtype.ext (hk.farRep_eq.symm.trans i.2.1)⟩

/-- The state of `repEquiv k` is the chosen state of the far class of `Y k`. -/
lemma coe_repEquiv (k : κ) : (hT.repEquiv k).1 = (Y k).farRep := rfl

/-- The state of `repEquiv k` is in the far class of `Y k`. -/
lemma isFarReachable_repEquiv (k : κ) : (hT.repEquiv k).1.IsFarReachable (Y k) :=
  (Y k).isFarReachable_farRep

/-! ### The cone over the chosen states -/

/-- With the chosen states as objects, the summands of `T` are divided into the same blocks. -/
lemma isStandardDecomposition : IsStandardDecomposition (withFarReps T) rank
    (lo ∘ hT.repEquiv.symm) (hi ∘ hT.repEquiv.symm) (v ∘ hT.repEquiv.symm) := by
  constructor
  case idem_eq => exact fun i => idem_withFarReps (hT.idem_eq _)
  all_goals simp only [hT.repEquiv.surjective.forall, hT.repEquiv.surjective.exists,
    Function.comp_apply, Equiv.symm_apply_apply, coe_repEquiv, lastBlockLength_farRep, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  · exact hT.rank_eq
  · exact hT.lo_lt_hi
  · exact fun k => congrArg farRep (hT.obj_eq k)
  · exact hT.deg_eq
  · exact hT.eq_of_deg_eq
  · exact hT.exists_mem
  · exact hT.disjoint
  · exact hT.hi_le_lo

include hT in
/-- With the chosen states as objects, the block of `k` is a resolution of the standard module of
the chosen state of the far class of `Y k`. -/
lemma isResolutionOn_withFarReps (k : κ) :
    IsResolutionOn (withFarReps T) rank (lo k) (hi k) (Y k).lastBlockLength
      (Submodule.comap (LinearMap.proj (v k)) (standardIdeal θ (Y k).farRep)) := by
  refine ((hT.isResolutionOn_block k).withObjects (isObjectChange_farRep T)).congr fun x hx => ?_
  have h := mul_idemMorph_of_mul_leftIdem (hx.1.1 (v k))
  simp only [hT.obj_eq] at h
  simp only [Submodule.mem_comap, LinearMap.proj_apply, tupleMulRight_apply, hT.obj_eq]
  exact mul_farMorph_mem_standardIdeal_iff (Y k).isFarReachable_farRep h

include hT in
/-- With the chosen states as objects, the components between the first summands of the blocks are
the elements `moveElt` for the chosen states. -/
lemma leftComponent_withFarReps {k l : κ} (h : (Y k).lastBlockLength = (Y l).lastBlockLength + 1) :
    leftComponent (withFarReps T) (v k) (v l) = moveElt θ (Y k).farRep (Y l).farRep := by
  rw [leftComponent_withObjects, hT.leftComponent_eq_moveElt k l h, hT.obj_eq, hT.obj_eq,
    farMorph_mul_moveElt θ (Y k).isFarReachable_farRep,
    moveElt_mul_farMorph θ _ (Y l).isFarReachable_farRep.symm]

/-- **The cone over the chosen states.** If `T` is an iterated cone over named states, then the same
complex with the chosen states as objects is an iterated cone over the chosen states. -/
theorem isStandardCone : IsStandardCone (withFarReps T) rank
    (lo ∘ hT.repEquiv.symm) (hi ∘ hT.repEquiv.symm) (v ∘ hT.repEquiv.symm) := by
  refine ⟨hT.isStandardDecomposition,
    (isTriangular_withObjects_iff _).2 hT.isTriangular, ?_, ?_, ?_⟩ <;>
  simp only [hT.repEquiv.surjective.forall, Function.comp_apply, Equiv.symm_apply_apply,
    coe_repEquiv, lastBlockLength_farRep, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  · exact hT.isResolutionOn_withFarReps
  · intro k l h hkl a b ha ha' hb hb'
    rw [leftComponent_withObjects, hT.leftComponent_eq_zero k l h hkl a b ha ha' hb hb', mul_zero,
      zero_mul]
  · exact fun k l => hT.leftComponent_withFarReps

/-! ### The resolution -/

variable (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hT hw hr ht hu in
/-- **Exactness in positive degrees.** Every cycle of `T` of positive degree is a boundary. -/
theorem exists_leftD_eq (n : ℕ) : ∀ x ∈ leftModule T (n + 1), leftD T x = 0 →
    ∃ w ∈ leftModule T (n + 2), leftD T w = x :=
  exists_leftD_eq_of_withObjects _ (hT.isStandardCone.exists_leftD_eq hw hr ht hu n)

/-- **The augmentation to the cup module of `Y k₀`**: a tuple of degree zero is sent to the class of
its component at `v k₀` in `A / A f A` (`KLRW.IsNamedCone.coe_namedAugmentation`), where `f` is the
violated idempotent. It is defined as the augmentation of the cone over the chosen states, between
the isomorphisms of the projective modules and of the cup modules. -/
noncomputable def namedAugmentation (k₀ : κ) :
    leftModule T 0 →ₗ[KLRWAlg θ P] Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ (Y k₀)) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} :=
  ((hT.isFarReachable_repEquiv k₀).cupModuleEquiv θ).toLinearMap ∘ₗ
    (LinearMap.proj (hT.repEquiv k₀) ∘ₗ
      cupAugmentation (withFarReps T) (v ∘ hT.repEquiv.symm) hr ht hu) ∘ₗ
    (leftModuleEquivWithObjects (isObjectChange_farRep T) 0).toLinearMap

/-- The augmentation sends a tuple to the class of its component at `v k₀`. -/
lemma coe_namedAugmentation (k₀ : κ) (x : leftModule T 0) :
    (hT.namedAugmentation hr ht hu k₀ x :
      KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) =
        Submodule.Quotient.mk (x.1 (v k₀)) := by
  have h := mul_idemMorph_of_mul_leftIdem (x.2.1 (v k₀))
  rw [hT.obj_eq] at h
  have hx := (coe_leftModuleEquivWithObjects_apply (isObjectChange_farRep T) x (v k₀)).trans
    (congrArg (fun Z => x.1 (v k₀) * farMorph θ Z Z.farRep) (hT.obj_eq k₀))
  refine (coe_cupModuleEquiv (hT.isFarReachable_repEquiv k₀)
    (hT.isStandardDecomposition.coe_cupAugmentation hr ht hu _ _)).trans
    (congrArg Submodule.Quotient.mk ?_)
  rw [Function.comp_apply, Equiv.symm_apply_apply, coe_repEquiv, LinearEquiv.coe_coe, hx, mul_assoc,
    farMorph_mul_farMorph_symm θ (Y k₀).isFarReachable_farRep.symm, h]

/-- **The augmentation is surjective.** -/
theorem namedAugmentation_surjective (k₀ : κ) :
    Function.Surjective (hT.namedAugmentation hr ht hu k₀) :=
  ((hT.isFarReachable_repEquiv k₀).cupModuleEquiv θ).surjective.comp <|
    ((Function.surjective_eval (hT.repEquiv k₀)).comp
      (hT.isStandardDecomposition.cupAugmentation_surjective hr ht hu)).comp
        (leftModuleEquivWithObjects (isObjectChange_farRep T) 0).surjective

include hw in
/-- **Exactness in degree zero.** If no named state other than `Y k₀` has degree zero, the kernel
of the augmentation is the image of the first differential. -/
theorem ker_namedAugmentation {k₀ : κ} (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    LinearMap.ker (hT.namedAugmentation hr ht hu k₀) = LinearMap.range (leftDRestrict T 0) := by
  have h₀' : ∀ j : BlockRep P, j.1.lastBlockLength = 0 → j = hT.repEquiv k₀ :=
    hT.repEquiv.surjective.forall.2 fun l hl =>
      congrArg _ (h₀ l ((Y l).lastBlockLength_farRep.symm.trans hl))
  rw [namedAugmentation, LinearEquiv.ker_comp, LinearMap.ker_comp,
    ker_proj_comp_cupAugmentation hr ht hu h₀', hT.isStandardCone.ker_cupAugmentation hw hr ht hu]
  exact comap_range_leftDRestrict_withObjects _ 0

/-- **The projective resolution of one cup module, for named states.** Let `P` have two red strands
and weight zero, and let the parameters be units. Let `T` be an iterated cone of resolutions of the
standard modules of the named states `Y k`, and suppose that at most the state `Y k₀` has degree
zero, that is, a red last strand. Then the complex of projective left modules of `T` is a projective
resolution of the cup module of `Y k₀`, the submodule of `A / A f A` generated by the class of the
idempotent of `Y k₀`. Here `f` is the violated idempotent. -/
noncomputable def projectiveResolution {k₀ : κ} (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ (Y k₀)) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  leftProjectiveResolutionOfSurjective T (hT.namedAugmentation hr ht hu k₀)
    (hT.exists_leftD_eq hw hr ht hu) (hT.namedAugmentation_surjective hr ht hu k₀)
    (hT.ker_namedAugmentation hw hr ht hu h₀)

/-- The complex of `projectiveResolution` is the complex of projective left modules of `T`. -/
@[simp] lemma projectiveResolution_complex {k₀ : κ}
    (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    (hT.projectiveResolution hw hr ht hu h₀).complex = leftChainComplex T := rfl

/-- The augmentation of `projectiveResolution` is `namedAugmentation`. -/
lemma projectiveResolution_π_f_zero {k₀ : κ} (h₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    (hT.projectiveResolution hw hr ht hu h₀).π.f 0 =
      ModuleCat.ofHom (hT.namedAugmentation hr ht hu k₀) :=
  leftProjectiveResolutionOfSurjective_π_f_zero _ _ _ _ _

end IsNamedCone

end KLRW
