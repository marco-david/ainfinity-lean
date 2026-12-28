/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ConeResolution
public import KLRW.FreeStrand.StandardDecomposition

/-! # Iterated cones of resolutions of the standard modules resolve the cup modules

Let `P` have two red strands and weight zero, and let the parameters be units. Let `T` be a complex
whose summands are divided into blocks (`KLRW/FreeStrand/StandardDecomposition.lean`), such that the
block of the class `i` is a resolution of the standard module of `i`. If the components between the
first summands of the blocks are the elements `KLRW.moveElt` of the differential of the complex of
standard modules, then `T` is a resolution of the cup modules.

## Main definitions

* `KLRW.IsStandardCone T rank lo hi v`: the blocks are resolutions of the standard modules, and the
  components between their first summands are those of the complex of standard modules.
* `KLRW.cupAugmentation T v`: the augmentation to the cup modules.
* `KLRW.IsStandardCone.projectiveResolution`: the projective resolution of the cup modules.

## Main statements

* `KLRW.IsStandardCone.isResolutionOn`: the blocks of degree at least `n` are a resolution.
* `KLRW.IsStandardCone.exists_leftD_eq`: exactness in positive degrees.
* `KLRW.IsStandardCone.ker_cupAugmentation`: exactness in degree zero.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}

/-! ## The induction step -/

variable [LinearOrder V] {P : KLRWStructure Γ 2} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {rank : T.ι → ℕ} {lo hi : BlockRep P → ℕ} {v : BlockRep P → T.ι} {n : ℕ}
variable {y z : T.ι → KLRWAlg θ P}

section Step

variable (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

namespace IsStandardDecomposition

variable (hD : IsStandardDecomposition T rank lo hi v)
include hD

omit [LinearOrder V] in
/-- Let `y` be a tuple of degree `n + 1` on the blocks of degree at least `n + 1`. Then the sum over
all summands of the products of the components of `y` with a function is the sum over the first
summands of the blocks. -/
lemma sum_mul_eq {m : ℕ} (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) m (n + 1))
    (hdeg : ∀ i a, lo i ≤ rank a → rank a < hi i → i.1.lastBlockLength ≤ T.deg a)
    (f : T.ι → KLRWAlg θ P) : ∑ a, y a * f a = ∑ i, y (v i) * f (v i) := by
  refine (Fintype.sum_of_injective v hD.injective _ _ (fun a ha => ?_) fun _ => rfl).symm
  by_contra h
  have h0 : y a ≠ 0 := left_ne_zero_of_mul h
  obtain ⟨i, h₁, h₂⟩ := hD.exists_mem a
  have hrank := not_not.1 (mt (hy.2 a) h0)
  have hi := (hD.blockStart_le_rank_iff h₁ h₂).1 hrank.1
  have hd := not_not.1 (mt (hy.1.2 a) h0)
  exact ha ⟨i, (hD.eq_of_deg_eq i a h₁ h₂ (by have := hdeg i a h₁ h₂; omega)).symm⟩

/-- **The lowest components and the differential of the complex of standard modules.** Let `y` be a
tuple of degree `n + 1` and `z` a tuple of degree `n`, whose components at the first summands of the
blocks are the products of `y` with the elements `moveElt`. Then the classes of `z` are the
differential of the classes of `y`. -/
lemma standardClasses_eq_standardDifferential (hy : y ∈ leftModule T (n + 1))
    (hz : z ∈ leftModule T n)
    (h : ∀ j : BlockRep P, j.1.lastBlockLength = n →
      z (v j) = ∑ i : BlockRep P, y (v i) * moveElt θ i.1 j.1) :
    standardClasses v z = standardDifferential θ hw ht hu (standardClasses v y) := by
  refine funext fun j => ?_
  by_cases hj : j.1.lastBlockLength = n
  · refine Subtype.ext ((hD.coe_standardClasses hz j).trans ?_)
    rw [h j hj]
    exact (coe_standardDifferential hw ht hu (hD.coe_standardClasses hy) j).symm
  · rw [hD.standardClasses_mem hz j hj,
      standardDifferential_mem_standardDegreePart hw ht hu (hD.standardClasses_mem hy) j hj]

/-- Let `y` be a tuple of degree `n + 1` on the blocks of degree at least `n + 1`, and let the
components of `z` at the first summands of the blocks of degree `n` be those of the product of `y`
with a matrix `F`. If the entries of `F` between the first summands are the elements `moveElt`, the
classes of `z` are the differential of the classes of `y`. -/
lemma standardClasses_eq_standardDifferential_of_sum {m : ℕ}
    (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) m (n + 1)) (hz : z ∈ leftModule T n)
    (hdeg : ∀ i a, lo i ≤ rank a → rank a < hi i → i.1.lastBlockLength ≤ T.deg a)
    {F : T.ι → T.ι → KLRWAlg θ P}
    (hF : ∀ i j : BlockRep P, i.1.lastBlockLength = n + 1 → j.1.lastBlockLength = n →
      F (v i) (v j) = moveElt θ i.1 j.1)
    (h : ∀ j : BlockRep P, j.1.lastBlockLength = n → z (v j) = ∑ a, y a * F a (v j)) :
    standardClasses v z = standardDifferential θ hw ht hu (standardClasses v y) := by
  refine hD.standardClasses_eq_standardDifferential hw ht hu hy.1 hz fun j hj => ?_
  rw [h j hj, hD.sum_mul_eq hy hdeg fun a => F a (v j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1.lastBlockLength = n + 1
  · rw [hF i j hi hj]
  · rw [hy.1.2 _ ((hD.deg_eq i).trans_ne hi), zero_mul, zero_mul]

/-- **The boundaries of the cone.** Let `g` be a map from the tuples on the blocks of degree at
least `n + 1` that induces the differential of the complex of standard modules on the classes. The
submodule generated by the tuples with class zero and the image of `g` consists of the tuples whose
classes are in the image of the part of degree `n + 1` under the differential. -/
lemma ker_standardClasses_sup_map_eq {m : ℕ} (hm : n + 2 ≤ m)
    {g : (T.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] T.ι → KLRWAlg θ P}
    (hg : ∀ y ∈ leftModuleOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1),
      standardClasses v (g y) = standardDifferential θ hw ht hu (standardClasses v y)) :
    LinearMap.ker (standardClasses v) ⊔
        (leftModuleOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1)).map g =
      ((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
        (standardClasses v) := by
  refine le_antisymm (sup_le (fun x hx => ?_) ?_) ?_
  · rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
    exact zero_mem _
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hD.standardClasses_mem hy.1, (hg y hy).symm⟩
  · rintro x ⟨z, hz, hzx⟩
    obtain ⟨y, hy, rfl⟩ := hD.exists_standardClasses_eq hz
    have hy' := leftModuleOn_mono le_rfl (blockStart_mono hi hm) hy
    refine Submodule.mem_sup.2 ⟨x - g y, ?_, g y, Submodule.mem_map_of_mem hy', sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, hg y hy', hzx, sub_self]

include hr in
/-- **Injectivity in the lowest degree.** A tuple of degree `n + 1` has a class that the
differential of the complex of standard modules kills if and only if its class is in the image of
the differential. This is the exactness of the complex of standard modules in degree `n + 1`. -/
lemma standardDifferential_standardClasses_eq_zero_iff (hy : y ∈ leftModule T (n + 1)) :
    standardDifferential θ hw ht hu (standardClasses v y) = 0 ↔
      y ∈ ((standardDegreePart θ P (n + 2)).map (standardDifferential θ hw ht hu)).comap
        (standardClasses v) := by
  -- The exactness in positive degrees holds for all `r`, so `hr` is not needed.
  have _ := hr
  rw [map_standardDifferential_standardDegreePart_add_two hw ht hu]
  exact ⟨fun h => ⟨hD.standardClasses_mem hy, h⟩, fun h => h.2⟩

/-- **The start of the induction.** If `n` is larger than the number of black strands, there are no
blocks of degree at least `n`, and they are trivially a resolution, with the boundaries of
`KLRW.IsStandardCone.isResolutionOn`. -/
lemma isResolutionOn_of_height_lt {m : ℕ} (hn : BasisSpan.height P.blackStrands < n) :
    IsResolutionOn T rank (blockStart hi n) m n
      (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
        (standardClasses v)) := by
  refine (isResolutionOn_bot fun a h _ => (h.not_gt (hD.rank_lt hn a)).elim).congr fun x hx => ?_
  obtain rfl := eq_zero_of_mem_leftModuleOn hx fun a h _ => (h.not_gt (hD.rank_lt hn a)).elim
  exact iff_of_true (zero_mem _) (zero_mem _)

end IsStandardDecomposition

end Step

/-! ## Soundness -/

/-- The complex `T` is an iterated cone of resolutions of the standard modules. Its differential is
triangular for `rank`, its summands are divided into blocks
(`KLRW.IsStandardDecomposition`), and
* the block of the class `i` is a resolution of the standard module of `i` that starts in the degree
  of `i`,
* there are no components between the blocks of two different classes of the same degree,
* the components between the first summands of the blocks are the elements `moveElt θ i j` of the
  differential of the complex of standard modules. -/
structure IsStandardCone (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ)
    (lo hi : BlockRep P → ℕ) (v : BlockRep P → T.ι) : Prop
    extends IsStandardDecomposition T rank lo hi v where
  /-- The differential lowers the rank. -/
  isTriangular : IsTriangular T rank
  /-- The block of `i` is a resolution of the standard module of `i`. -/
  isResolutionOn_block : ∀ i, IsResolutionOn T rank (lo i) (hi i) i.1.lastBlockLength
    (Submodule.comap (LinearMap.proj (v i)) (standardIdeal θ i.1))
  /-- There are no components between different blocks of the same degree. -/
  leftComponent_eq_zero : ∀ i j, i ≠ j → i.1.lastBlockLength = j.1.lastBlockLength → ∀ a b,
    lo i ≤ rank a → rank a < hi i → lo j ≤ rank b → rank b < hi j → leftComponent T a b = 0
  /-- The components between the first summands of the blocks. -/
  leftComponent_eq_moveElt : ∀ i j, i.1.lastBlockLength = j.1.lastBlockLength + 1 →
    leftComponent T (v i) (v j) = moveElt θ i.1 j.1

section Soundness

variable (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

variable (T v) in
/-- **The augmentation to the cup modules**: a tuple of degree zero is sent to the image of its
classes under the augmentation of the complex of standard modules. The component at `i` is the class
of the component at `v i` in `A / A f A`, where `f` is the violated idempotent. -/
noncomputable def cupAugmentation : leftModule T 0 →ₗ[KLRWAlg θ P]
    (i : BlockRep P) → Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ i.1) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} :=
  totalAugmentation hr ht hu ∘ₗ standardClasses v ∘ₗ (leftModule T 0).subtype

omit [LinearOrder V] in
/-- The component at `i` of the augmentation is the class of the component at `v i`. -/
lemma IsStandardDecomposition.coe_cupAugmentation (hD : IsStandardDecomposition T rank lo hi v)
    (x : leftModule T 0) (i : BlockRep P) :
    (cupAugmentation T v hr ht hu x i :
      KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) =
        Submodule.Quotient.mk (x.1 (v i)) :=
  coe_totalAugmentation hr ht hu (hD.coe_standardClasses x.2 i)

omit [LinearOrder V] in
/-- **The augmentation is surjective.** -/
theorem IsStandardDecomposition.cupAugmentation_surjective
    (hD : IsStandardDecomposition T rank lo hi v) :
    Function.Surjective (cupAugmentation T v hr ht hu) := fun z => by
  obtain ⟨y, hy, rfl⟩ := (map_totalAugmentation_standardDegreePart_zero hr ht hu).ge
    (Submodule.mem_top (x := z))
  obtain ⟨x, hx, rfl⟩ := hD.exists_standardClasses_eq hy
  exact ⟨⟨x, hx.1⟩, rfl⟩

namespace IsStandardCone

variable (hT : IsStandardCone T rank lo hi v)
include hT

/-- The differential from the blocks of degree at least `n + 1` to the blocks of degree `n` induces
the differential of the complex of standard modules on the classes. -/
lemma standardClasses_leftDOn {m : ℕ}
    (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) m (n + 1)) :
    standardClasses v (leftDOn T rank (blockStart hi n) (blockStart hi (n + 1)) y) =
      standardDifferential θ hw ht hu (standardClasses v y) := by
  have hD := hT.toIsStandardDecomposition
  refine hD.standardClasses_eq_standardDifferential_of_sum hw ht hu hy
    (leftDOn_mem_leftModuleOn hy.1).1 (fun i => (hT.isResolutionOn_block i).le_deg)
    (fun i j hi hj => hT.leftComponent_eq_moveElt i j (hj ▸ hi)) fun j hj => ?_
  rw [leftDOn_apply, rankProj_apply_of_mem _ (hD.rank_mem_level hj), leftD_apply]

include hr in
/-- **The blocks of degree at least `n` are a resolution.** Its boundaries of degree `n` are the
tuples whose classes are in the image of the part of degree `n + 1` under the differential of the
complex of standard modules. -/
theorem isResolutionOn (hn : n ≤ BasisSpan.height P.blackStrands + 1) :
    IsResolutionOn T rank (blockStart hi n)
      (blockStart hi (BasisSpan.height P.blackStrands + 2)) n
      (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
        (standardClasses v)) := by
  have hD := hT.toIsStandardDecomposition
  induction hn using Nat.decreasingInduction with
  | self => exact hD.isResolutionOn_of_height_lt hw ht hu (Nat.lt_succ_self _)
  | of_succ n hn ih =>
    have hg {y m} := hT.standardClasses_leftDOn hw ht hu (y := y) (m := m) (n := n)
    rw [← hD.ker_standardClasses_sup_map_eq hw ht hu
      (m := BasisSpan.height P.blackStrands + 2) (by omega) fun y hy => hg hy]
    refine .cone hT.isTriangular (blockStart_mono hi n.le_succ) (blockStart_mono hi (by omega))
      (hD.isResolutionOn_level hT.isResolutionOn_block hT.leftComponent_eq_zero n) ih
      fun y hy h => (hD.standardDifferential_standardClasses_eq_zero_iff hw hr ht hu hy.1).1 ?_
    rw [← hg hy, LinearMap.mem_ker.1 h]

include hr in
/-- The complex of all summands is a resolution. -/
lemma isResolutionOn_zero :
    IsResolutionOn T rank 0 (blockStart hi (BasisSpan.height P.blackStrands + 2)) 0
      (((standardDegreePart θ P 1).map (standardDifferential θ hw ht hu)).comap
        (standardClasses v)) :=
  (congrArg (IsResolutionOn T rank · _ 0 _) (blockStart_zero hi)).mp
    (hT.isResolutionOn hw hr ht hu (Nat.zero_le _))

include hw hr ht hu

/-- **Exactness in positive degrees.** Every cycle of positive degree is a boundary. -/
theorem exists_leftD_eq (n : ℕ) (x : T.ι → KLRWAlg θ P) (hx : x ∈ leftModule T (n + 1))
    (hd : leftD T x = 0) : ∃ w ∈ leftModule T (n + 2), leftD T w = x :=
  (hT.isResolutionOn_zero hw hr ht hu).exists_leftD_eq
    (hT.toIsStandardDecomposition.rank_lt (by omega)) n x hx hd

/-- **Exactness in degree zero.** The kernel of the augmentation is the image of the first
differential. -/
theorem ker_cupAugmentation :
    LinearMap.ker (cupAugmentation T v hr ht hu) = LinearMap.range (leftDRestrict T 0) := by
  have hD := hT.toIsStandardDecomposition
  ext x
  have h := (hT.isResolutionOn_zero hw hr ht hu).exists_leftD_eq_iff (hD.rank_lt (by omega)) x.1 x.2
  rw [map_standardDifferential_standardDegreePart_one hw hr ht hu] at h
  refine Iff.trans ⟨fun hx => h.2 ⟨hD.standardClasses_mem x.2, hx⟩, fun hx => (h.1 hx).2⟩ ⟨?_, ?_⟩
  · exact fun ⟨w, hw, hwx⟩ => ⟨⟨w, hw⟩, Subtype.ext hwx⟩
  · exact fun ⟨w, hwx⟩ => ⟨w.1, w.2, congrArg Subtype.val hwx⟩

/-- **The projective resolution of the cup modules.** Let `P` have two red strands and weight zero,
and let the parameters be units. If `T` is an iterated cone of resolutions of the standard modules,
the complex of projective left modules of `T` is a projective resolution of the product of the cup
modules, the submodules of `A / A f A` generated by the classes of the idempotents `e_i`. Here `f`
is the violated idempotent. -/
noncomputable def projectiveResolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P)
      ((i : BlockRep P) → Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ i.1) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  leftProjectiveResolutionOfSurjective T (cupAugmentation T v hr ht hu)
    (hT.exists_leftD_eq hw hr ht hu)
    (hT.toIsStandardDecomposition.cupAugmentation_surjective hr ht hu)
    (hT.ker_cupAugmentation hw hr ht hu)

/-- The complex of `projectiveResolution` is the complex of projective left modules of `T`. -/
@[simp] lemma projectiveResolution_complex :
    (hT.projectiveResolution hw hr ht hu).complex = leftChainComplex T := rfl

end IsStandardCone

end Soundness

end KLRW
