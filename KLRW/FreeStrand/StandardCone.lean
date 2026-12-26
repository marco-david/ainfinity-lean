/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ConeExtension
public import KLRW.Exactness.DirectSumResolution
public import KLRW.Standard.GradedExact

/-! # Resolutions of the cup modules as iterated cones

Let `P` have two red strands and weight zero, and let the parameters be units. The complex of
standard modules resolves the cup modules (`KLRW/Standard/GradedExact.lean`). This file glues
projective resolutions of the standard modules along the differential of this complex.

Let `T` be an `IdempotentSumComplex` whose summands are divided into blocks, one block for every
class `i : BlockRep P`, such that the block of `i` is a resolution of the standard module of `i`,
shifted by the degree of `i`. If the components between the first summands of the blocks are the
elements `KLRW.moveElt` of the differential of the complex of standard modules, then `T` is a
resolution of the cup modules. Conversely, if the resolutions of the standard modules are given,
there are components between the blocks for which this holds.

## Main definitions

* `KLRW.IsStandardDecomposition T rank lo hi v`: the block of the class `i` consists of the summands
  with rank in `[lo i, hi i)`, and its first summand is `v i`.
* `KLRW.IsStandardCone T rank lo hi v`: the blocks are resolutions of the standard modules, and the
  components between their first summands are those of the complex of standard modules.
* `KLRW.standardClasses v`: the tuple of the classes, in the standard modules, of the components of
  a tuple at the summands `v i`.
* `KLRW.cupAugmentation T v`: the augmentation to the cup modules.
* `KLRW.IsStandardCone.projectiveResolution`: the projective resolution of the cup modules.

## Main statements

* `KLRW.IsStandardCone.isResolutionOn`: the blocks of degree at least `n` are a resolution.
* `KLRW.IsStandardCone.exists_leftD_eq`: exactness in positive degrees.
* `KLRW.IsStandardCone.ker_cupAugmentation`: exactness in degree zero.
* `KLRW.IsStandardDecomposition.exists_isStandardCone`: the components between the blocks exist.

## Proof

Both main results are proved by downward induction on `n`, for the summands in the blocks of the
classes of degree at least `n`. Their boundaries of degree `n` are the tuples whose classes are in
the image of the part of degree `n + 1` under the differential of the complex of standard modules.
The blocks of degree `n` form a direct sum. The induction step is the cone lemma
(`KLRW.IsResolutionOn.cone`, `KLRW.exists_isResolutionOn_cone`), and the injectivity in the lowest
degree is the exactness of the complex of standard modules in degree `n + 1`.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Decompositions into blocks -/

section Decomposition

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The summands of `T` are divided into blocks, one for every class `i : BlockRep P`. The block of
`i` consists of the summands with rank in the interval `[lo i, hi i)`. The intervals are disjoint,
and those of the classes of smaller degree (`KLRW.KLRWObject.lastBlockLength`) come first. The first
summand `v i` of the block of `i` is the projective module `A e_i` in the degree of `i`, and it is
the only summand of this degree in the block. -/
structure IsStandardDecomposition (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ)
    (lo hi : BlockRep P → ℕ) (v : BlockRep P → T.ι) : Prop where
  /-- The summand `v i` is the first one of the block of `i`. -/
  rank_eq : ∀ i, rank (v i) = lo i
  /-- The block of `i` contains the rank of `v i`. -/
  lo_lt_hi : ∀ i, lo i < hi i
  /-- The object of the summand `v i` is the state `i`. -/
  obj_eq : ∀ i, (T.obj (v i)).toKLRWObject = i.1
  /-- The idempotent of the summand `v i` is the identity. -/
  idem_eq : ∀ i, T.idem (v i) = 𝟙 _
  /-- The degree of the summand `v i` is the degree of `i`. -/
  deg_eq : ∀ i, T.deg (v i) = i.1.lastBlockLength
  /-- The block of `i` has no other summand of this degree. -/
  eq_of_deg_eq : ∀ i a, lo i ≤ rank a → rank a < hi i → T.deg a = i.1.lastBlockLength → a = v i
  /-- Every summand lies in a block. -/
  exists_mem : ∀ a, ∃ i, lo i ≤ rank a ∧ rank a < hi i
  /-- The intervals of different classes are disjoint. -/
  disjoint : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i
  /-- The blocks are ordered by the degrees of the classes. -/
  hi_le_lo : ∀ i j : BlockRep P, i.1.lastBlockLength < j.1.lastBlockLength → hi i ≤ lo j

/-- The rank that separates the blocks of degree less than `n` from the others: the least upper
bound of the ends `hi i` of the blocks of degree less than `n`. -/
noncomputable def blockStart (hi : BlockRep P → ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : BlockRep P => i.1.lastBlockLength < n).sup hi

lemma le_blockStart (hi : BlockRep P → ℕ) {n : ℕ} {i : BlockRep P}
    (h : i.1.lastBlockLength < n) : hi i ≤ blockStart hi n :=
  Finset.le_sup (f := hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)

lemma blockStart_mono (hi : BlockRep P → ℕ) : Monotone (blockStart hi) := fun _ _ h =>
  Finset.sup_mono (Finset.monotone_filter_right _ fun _ _ hi => hi.trans_le h)

@[simp] lemma blockStart_zero (hi : BlockRep P → ℕ) : blockStart hi 0 = 0 := by
  simp [blockStart]

variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo hi : BlockRep P → ℕ}
variable {v : BlockRep P → T.ι} {n : ℕ} {i j : BlockRep P} {a : T.ι}

namespace IsStandardDecomposition

variable (hD : IsStandardDecomposition T rank lo hi v)
include hD

lemma blockStart_le (h : n ≤ i.1.lastBlockLength) : blockStart hi n ≤ lo i :=
  Finset.sup_le fun j hj => hD.hi_le_lo j i ((Finset.mem_filter.1 hj).2.trans_le h)

/-- A summand of the block of `i` has rank at least `blockStart hi n` if and only if the degree of
`i` is at least `n`. -/
lemma blockStart_le_rank_iff (h₁ : lo i ≤ rank a) (h₂ : rank a < hi i) :
    blockStart hi n ≤ rank a ↔ n ≤ i.1.lastBlockLength := by
  refine ⟨fun h => ?_, fun h => (hD.blockStart_le h).trans h₁⟩
  by_contra! h'
  exact (h₂.trans_le ((le_blockStart hi h').trans h)).false

/-- A summand of the block of `i` is in the blocks of degree `n` if and only if `i` has degree
`n`. -/
lemma mem_level_iff (h₁ : lo i ≤ rank a) (h₂ : rank a < hi i) :
    blockStart hi n ≤ rank a ∧ rank a < blockStart hi (n + 1) ↔ i.1.lastBlockLength = n := by
  have h := hD.blockStart_le_rank_iff (n := n) h₁ h₂
  have h' := hD.blockStart_le_rank_iff (n := n + 1) h₁ h₂
  omega

lemma rank_mem (i : BlockRep P) : lo i ≤ rank (v i) ∧ rank (v i) < hi i :=
  ⟨(hD.rank_eq i).ge, (hD.rank_eq i).trans_lt (hD.lo_lt_hi i)⟩

/-- The first summand of a block of degree `n` is in the blocks of degree `n`. -/
lemma rank_mem_level (h : i.1.lastBlockLength = n) :
    blockStart hi n ≤ rank (v i) ∧ rank (v i) < blockStart hi (n + 1) :=
  (hD.mem_level_iff (hD.rank_mem i).1 (hD.rank_mem i).2).2 h

/-- There are no blocks of degree larger than the number of black strands. -/
lemma rank_lt (hn : BasisSpan.height P.blackStrands < n) (a : T.ι) :
    rank a < blockStart hi n := by
  obtain ⟨i, -, h⟩ := hD.exists_mem a
  exact h.trans_le (le_blockStart hi (i.1.lastBlockLength_le.trans_lt hn))

/-- The block of a summand is unique. -/
lemma eq_of_mem (h₁ : lo i ≤ rank a) (h₂ : rank a < hi i) (h₃ : lo j ≤ rank a)
    (h₄ : rank a < hi j) : i = j := by
  by_contra h
  have := hD.disjoint i j h
  omega

lemma injective : Function.Injective v := fun i j h =>
  hD.eq_of_mem (hD.rank_mem i).1 (hD.rank_mem i).2 (h ▸ (hD.rank_mem j).1) (h ▸ (hD.rank_mem j).2)

lemma leftIdem_eq (i : BlockRep P) : leftIdem T (v i) = idemMorph θ i.1 := by
  rw [leftIdem_eq_idemMorph (hD.idem_eq i), hD.obj_eq]

/-- A decomposition only depends on the summands, not on the differential. -/
lemma withLeftComponents {c : T.ι → T.ι → KLRWAlg θ P} (hc : IsLeftDifferential T c) :
    IsStandardDecomposition (withLeftComponents T c hc) rank lo hi v :=
  ⟨hD.rank_eq, hD.lo_lt_hi, hD.obj_eq, hD.idem_eq, hD.deg_eq, hD.eq_of_deg_eq, hD.exists_mem,
    hD.disjoint, hD.hi_le_lo⟩

end IsStandardDecomposition

/-! ## The classes in the standard modules -/

/-- The classes of the components at `v i`: the linear map that sends a tuple `x` to the tuple of
the classes of `x (v i) * e_i` in the standard modules `A e_i / N_i`. -/
noncomputable def standardClasses {ι : Type*} (v : BlockRep P → ι) :
    (ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (i : BlockRep P) → standardModule θ i.1 :=
  LinearMap.pi fun i => LinearMap.toSpanSingleton (KLRWAlg θ P) (standardModule θ i.1)
    ⟨Submodule.Quotient.mk (idemMorph θ i.1), Submodule.mem_span_singleton_self _⟩ ∘ₗ
      LinearMap.proj (v i)

variable {x y z : T.ι → KLRWAlg θ P}

namespace IsStandardDecomposition

variable (hD : IsStandardDecomposition T rank lo hi v)
include hD

lemma coe_standardClasses (hx : x ∈ leftModule T n) (i : BlockRep P) :
    (standardClasses v x i : KLRWAlg θ P ⧸ standardIdeal θ i.1) = Submodule.Quotient.mk (x (v i)) :=
  congrArg Submodule.Quotient.mk (show x (v i) * idemMorph θ i.1 = x (v i) from
    hD.leftIdem_eq i ▸ hx.1 (v i))

/-- The classes of a tuple of degree `n` have degree `n` in the complex of standard modules. -/
lemma standardClasses_mem (hx : x ∈ leftModule T n) :
    standardClasses v x ∈ standardDegreePart θ P n := fun i hi => by
  refine Subtype.ext ((hD.coe_standardClasses hx i).trans ?_)
  rw [hx.2 (v i) ((hD.deg_eq i).trans_ne hi)]
  rfl

/-- The classes of a tuple are zero if and only if its components are in the ideals of the standard
modules. -/
lemma standardClasses_eq_zero_iff (hx : x ∈ leftModule T n) :
    standardClasses v x = 0 ↔ ∀ i, x (v i) ∈ standardIdeal θ i.1 := by
  refine funext_iff.trans (forall_congr' fun i => Subtype.ext_iff.trans ?_)
  rw [hD.coe_standardClasses hx]
  exact Submodule.Quotient.mk_eq_zero _

/-- **Lifting classes.** Every element of degree `n` of the complex of standard modules is the tuple
of classes of a tuple on the blocks of degree `n`. -/
lemma exists_standardClasses_eq {z : (i : BlockRep P) → standardModule θ i.1}
    (hz : z ∈ standardDegreePart θ P n) :
    ∃ x ∈ leftModuleOn T rank (blockStart hi n) (blockStart hi (n + 1)) n,
      standardClasses v x = z := by
  classical
  choose a ha haz using fun i => exists_coe_eq_mk (z i)
  let x : T.ι → KLRWAlg θ P :=
    ∑ i : BlockRep P with i.1.lastBlockLength = n, Pi.single (v i) (a i)
  have hx : x ∈ leftModuleOn T rank (blockStart hi n) (blockStart hi (n + 1)) n := by
    refine sum_mem fun i hi => ?_
    have hin := (Finset.mem_filter.1 hi).2
    refine ⟨hin ▸ hD.deg_eq i ▸ single_mem_leftModule (hD.leftIdem_eq i ▸ ha i), fun b hb => ?_⟩
    refine Pi.single_eq_of_ne (fun h : b = v i => hb ?_) _
    exact h ▸ hD.rank_mem_level hin
  refine ⟨x, hx, funext fun j => ?_⟩
  by_cases hj : j.1.lastBlockLength = n
  · refine Subtype.ext ((hD.coe_standardClasses hx.1 j).trans ((haz j).trans ?_).symm)
    simp only [x, Finset.sum_apply]
    rw [Finset.sum_eq_single j, Pi.single_eq_same]
    · exact fun i _ hij => Pi.single_eq_of_ne (hD.injective.ne hij.symm) _
    · exact fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)).elim
  · rw [hD.standardClasses_mem hx.1 j hj, hz j hj]

/-- **The blocks of one degree.** Suppose that the blocks are resolutions of the standard modules,
and that there are no components between different blocks of degree `n`. Then the blocks of degree
`n` form a resolution, and its boundaries are the tuples whose classes are zero. -/
theorem isResolutionOn_level
    (hres : ∀ i, IsResolutionOn T rank (lo i) (hi i) i.1.lastBlockLength
      (Submodule.comap (LinearMap.proj (v i)) (standardIdeal θ i.1)))
    (h0 : ∀ i j, i ≠ j → i.1.lastBlockLength = j.1.lastBlockLength → ∀ a b, lo i ≤ rank a →
      rank a < hi i → lo j ≤ rank b → rank b < hi j → leftComponent T a b = 0) (n : ℕ) :
    IsResolutionOn T rank (blockStart hi n) (blockStart hi (n + 1)) n
      (LinearMap.ker (standardClasses v)) := by
  refine (isResolutionOn_iInf_comap_rankProj
    (κ := {i : BlockRep P // i.1.lastBlockLength = n}) (los := fun i => lo i.1)
    (his := fun i => hi i.1) (fun i => ⟨hD.blockStart_le i.2.ge, le_blockStart hi (by omega)⟩)
    (fun i j h => hD.disjoint i.1 j.1 (Subtype.coe_ne_coe.2 h)) (fun a h₁ h₂ => ?_)
    (fun i j h => h0 i.1 j.1 (Subtype.coe_ne_coe.2 h) (i.2.trans j.2.symm))
    fun i => i.2 ▸ hres i.1).congr fun x hx => ?_
  · obtain ⟨i, hi⟩ := hD.exists_mem a
    exact ⟨⟨i, (hD.mem_level_iff hi.1 hi.2).1 ⟨h₁, h₂⟩⟩, hi⟩
  · rw [LinearMap.mem_ker, hD.standardClasses_eq_zero_iff hx.1, Submodule.mem_iInf,
      Subtype.forall]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h _ => ?_⟩
    · by_cases hi : i.1.lastBlockLength = n
      · exact rankProj_apply_of_mem x (hD.rank_mem i) ▸ h hi
      · exact hx.1.2 (v i) ((hD.deg_eq i).trans_ne hi) ▸ zero_mem _
    · exact (congrArg (· ∈ standardIdeal θ i.1) (rankProj_apply_of_mem x (hD.rank_mem i))).mpr h

end IsStandardDecomposition

end Decomposition

/-! ## The induction step -/

variable [LinearOrder V] {P : KLRWStructure Γ 2} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {rank : T.ι → ℕ} {lo hi : BlockRep P → ℕ} {v : BlockRep P → T.ι} {n : ℕ}
variable {x y z : T.ι → KLRWAlg θ P}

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
  rw [map_standardDifferential_standardDegreePart_add_two hw hr ht hu]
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
  refine hD.standardClasses_eq_standardDifferential hw ht hu hy.1
    (leftDOn_mem_leftModuleOn hy.1).1 fun j hj => ?_
  rw [leftDOn_apply, rankProj_apply_of_mem _ (hD.rank_mem_level hj), leftD_apply,
    hD.sum_mul_eq hy fun i => (hT.isResolutionOn_block i).le_deg]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1.lastBlockLength = n + 1
  · rw [hT.leftComponent_eq_moveElt i j (hj ▸ hi)]
  · rw [hy.1.2 _ ((hD.deg_eq i).trans_ne hi), zero_mul, zero_mul]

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

/-! ## Existence -/

section Existence

variable (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

open Classical in
variable (T v) in
/-- The matrix of the lowest components from the blocks of degree `n + 1` to the blocks of degree
`n`: its entry at `(v i, v j)`, for `i` of degree `n + 1` and `j` of degree `n`, is the element
`moveElt θ i j` of the differential of the complex of standard modules, and the other entries are
zero. -/
noncomputable def moveMatrix (n : ℕ) (a b : T.ι) : KLRWAlg θ P :=
  if (a ∈ Set.range v ∧ T.deg a = n + 1) ∧ b ∈ Set.range v ∧ T.deg b = n then
    moveElt θ (T.obj a).toKLRWObject (T.obj b).toKLRWObject
  else 0

namespace IsStandardDecomposition

variable (hD : IsStandardDecomposition T rank lo hi v)
include hD

lemma moveMatrix_apply {i j : BlockRep P} (hi : i.1.lastBlockLength = n + 1)
    (hj : j.1.lastBlockLength = n) : moveMatrix T v n (v i) (v j) = moveElt θ i.1 j.1 := by
  rw [moveMatrix, ite_eq_left, hD.obj_eq, hD.obj_eq]
  exact ⟨⟨⟨i, rfl⟩, (hD.deg_eq i).trans hi⟩, ⟨j, rfl⟩, (hD.deg_eq j).trans hj⟩

/-- The matrix consists of components of the lowest degree. -/
lemma isLowestComponentMatrix_moveMatrix {m : ℕ} (hm : n + 2 ≤ m) :
    IsLowestComponentMatrix T rank (blockStart hi n) (blockStart hi (n + 1)) (blockStart hi m) n
      (moveMatrix T v n) where
  apply_eq_zero a b h := by
    refine ite_eq_right ?_
    rintro ⟨⟨⟨i, rfl⟩, hi⟩, ⟨j, rfl⟩, hj⟩
    have h₁ := hD.rank_mem_level ((hD.deg_eq i).symm.trans hi)
    have h₂ := hD.rank_mem_level ((hD.deg_eq j).symm.trans hj)
    exact h ⟨⟨h₁.1, h₁.2.trans_le (blockStart_mono _ hm), hi⟩, h₂.1, h₂.2, hj⟩
  idem_mul a b := by
    rw [moveMatrix]
    split_ifs with h
    · obtain ⟨⟨⟨i, rfl⟩, -⟩, -⟩ := h
      rw [hD.leftIdem_eq, hD.obj_eq, idemMorph_mul_of_mem _ (moveElt_mem_klrwHom θ _ _)]
    · exact mul_zero _
  mul_idem a b := by
    rw [moveMatrix]
    split_ifs with h
    · obtain ⟨-, ⟨j, rfl⟩, -⟩ := h
      rw [hD.leftIdem_eq, hD.obj_eq, mul_idemMorph_of_mem _ (moveElt_mem_klrwHom θ _ _)]
    · exact zero_mul _

/-- The product with the matrix induces the differential of the complex of standard modules on the
classes. -/
lemma standardClasses_linearCombination_moveMatrix {m : ℕ} (hm : n + 2 ≤ m)
    (hdeg : ∀ i a, lo i ≤ rank a → rank a < hi i → i.1.lastBlockLength ≤ T.deg a)
    (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1)) :
    standardClasses v (Fintype.linearCombination (KLRWAlg θ P) (moveMatrix T v n) y) =
      standardDifferential θ hw ht hu (standardClasses v y) := by
  have hM := hD.isLowestComponentMatrix_moveMatrix hm
  refine hD.standardClasses_eq_standardDifferential hw ht hu hy.1 (linearCombination_mem
    fun a _ => ⟨hM.mul_idem a, fun b hb => hM.apply_eq_zero a b (by tauto)⟩) fun j hj => ?_
  rw [linearCombination_apply_apply, hD.sum_mul_eq hy hdeg fun a => moveMatrix T v n a (v j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1.lastBlockLength = n + 1
  · rw [hD.moveMatrix_apply hi hj]
  · rw [hy.1.2 _ ((hD.deg_eq i).trans_ne hi), zero_mul, zero_mul]

include hr in
/-- **One step of the construction.** Suppose that the blocks of degree `n` and the blocks of degree
at least `n + 1` are resolutions, and that `T` has no components between the blocks of degree less
than `m` and the other blocks, for `m ≤ n + 1`. Then there are components from the blocks of degree
at least `n + 1` to the blocks of degree `n` for which the blocks of degree at least `n` are a
resolution. -/
lemma exists_isLeftDifferential_succ (hT : IsTriangular T rank)
    (hdeg : ∀ i a, lo i ≤ rank a → rank a < hi i → i.1.lastBlockLength ≤ T.deg a)
    (h0 : ∀ m ≤ n + 1, ∀ a b, blockStart hi m ≤ rank a → rank b < blockStart hi m →
      leftComponent T a b = 0) {m : ℕ} (hm : n + 2 ≤ m) (hall : ∀ a, rank a < blockStart hi m)
    (hs : IsResolutionOn T rank (blockStart hi n) (blockStart hi (n + 1)) n
      (LinearMap.ker (standardClasses v)))
    (hres : IsResolutionOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1)
      (((standardDegreePart θ P (n + 2)).map (standardDifferential θ hw ht hu)).comap
        (standardClasses v))) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, ¬(blockStart hi (n + 1) ≤ rank a ∧ blockStart hi n ≤ rank b ∧
        rank b < blockStart hi (n + 1)) → c a b = leftComponent T a b) ∧
      (∀ i j : BlockRep P, i.1.lastBlockLength = n + 1 → j.1.lastBlockLength = n →
        c (v i) (v j) = moveElt θ i.1 j.1) ∧
      IsTriangular (KLRW.withLeftComponents T c hc) rank ∧
      IsResolutionOn (KLRW.withLeftComponents T c hc) rank (blockStart hi n) (blockStart hi m) n
        (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
          (standardClasses v)) := by
  have hg {y} := hD.standardClasses_linearCombination_moveMatrix hw ht hu (y := y) hm hdeg
  have hiff {y} (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1)) :=
    hD.standardDifferential_standardClasses_eq_zero_iff hw hr ht hu hy.1
  have hiso (a b) (h : ¬((blockStart hi n ≤ rank a ∧ rank a < blockStart hi m) ↔
      (blockStart hi n ≤ rank b ∧ rank b < blockStart hi m))) : leftComponent T a b = 0 := by
    have := hall a
    have := hall b
    exact (le_or_gt (rank a) (rank b)).elim (hT a b)
      fun _ => h0 n n.le_succ a b (by omega) (by omega)
  obtain ⟨c, hc, hcT, hcm, hT', hres'⟩ := exists_isResolutionOn_cone hT
    (blockStart_mono hi n.le_succ) (blockStart_mono hi (by omega)) hiso
    (fun a b h _ _ h' => h0 (n + 1) le_rfl a b h h') hs hres
    (hD.isLowestComponentMatrix_moveMatrix hm)
    (fun y hy h => (hg hy).trans ((hiff hy).2 h)) fun y hy h => (hiff hy).1 ((hg hy).symm.trans h)
  refine ⟨c, hc, fun a b h => hcT a b (by tauto), fun i j hi hj => ?_, hT', ?_⟩
  · have h₁ := hD.rank_mem_level hi
    have h₂ := hD.rank_mem_level hj
    rw [hcm _ _ h₁.1 (hall _) ((hD.deg_eq i).trans hi) h₂.1 h₂.2, hD.moveMatrix_apply hi hj]
  · rwa [hD.ker_standardClasses_sup_map_eq hw ht hu hm fun y hy => hg hy] at hres'

omit [LinearOrder V] in
/-- If there are no components between different blocks, there are none between the blocks of degree
less than `n` and the other blocks. -/
lemma leftComponent_eq_zero_of_blockStart_le
    (h0 : ∀ i j, i ≠ j → ∀ a b, lo i ≤ rank a → rank a < hi i → lo j ≤ rank b → rank b < hi j →
      leftComponent T a b = 0) {a b : T.ι} (ha : blockStart hi n ≤ rank a)
    (hb : rank b < blockStart hi n) : leftComponent T a b = 0 := by
  obtain ⟨i, hi⟩ := hD.exists_mem a
  obtain ⟨j, hj⟩ := hD.exists_mem b
  refine h0 i j (fun h => hb.not_ge ?_) a b hi.1 hi.2 hj.1 hj.2
  exact (hD.blockStart_le_rank_iff hj.1 hj.2).2 (h ▸ (hD.blockStart_le_rank_iff hi.1 hi.2).1 ha)

variable (hT : IsTriangular T rank)
  (hres : ∀ i, IsResolutionOn T rank (lo i) (hi i) i.1.lastBlockLength
    (Submodule.comap (LinearMap.proj (v i)) (standardIdeal θ i.1)))
  (h0 : ∀ i j, i ≠ j → ∀ a b, lo i ≤ rank a → rank a < hi i → lo j ≤ rank b → rank b < hi j →
    leftComponent T a b = 0)
include hT hres h0

include hr in
/-- **The components between the blocks of degree at least `n`.** Suppose that the blocks are
resolutions of the standard modules, and that `T` has no components between different blocks. Then
there is a differential with the components `moveElt` between the first summands of the blocks of
degree at least `n`, for which these blocks are a resolution. It agrees with the differential of `T`
except for the components from the blocks of degree greater than `k` to the blocks of degree `k`,
for `k ≥ n`. -/
theorem exists_isLeftDifferential (hn : n ≤ BasisSpan.height P.blackStrands + 1) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, (∀ k, n ≤ k → ¬(blockStart hi (k + 1) ≤ rank a ∧ blockStart hi k ≤ rank b ∧
        rank b < blockStart hi (k + 1))) → c a b = leftComponent T a b) ∧
      (∀ i j : BlockRep P, n ≤ j.1.lastBlockLength →
        i.1.lastBlockLength = j.1.lastBlockLength + 1 → c (v i) (v j) = moveElt θ i.1 j.1) ∧
      IsTriangular (KLRW.withLeftComponents T c hc) rank ∧
      IsResolutionOn (KLRW.withLeftComponents T c hc) rank (blockStart hi n)
        (blockStart hi (BasisSpan.height P.blackStrands + 2)) n
        (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
          (standardClasses v)) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    refine ⟨_, isLeftDifferential_leftComponent T, fun _ _ _ => rfl, fun i j h => ?_,
      fun a b h => ?_, (hD.withLeftComponents _).isResolutionOn_of_height_lt hw ht hu
        (Nat.lt_succ_self _)⟩
    · exact absurd j.1.lastBlockLength_le (by omega)
    · exact (leftComponent_withLeftComponents (T := T) _ a b).trans (hT a b h)
  | of_succ n hn ih =>
    obtain ⟨c, hc, hcT, hcm, hT', hres'⟩ := ih
    have hs := hD.isResolutionOn_level hres (fun i j h _ => h0 i j h) n
    have hsc := (isResolutionOn_withLeftComponents_iff hc fun a b _ ha _ _ =>
      hcT a b fun k hk h => (blockStart_mono hi (by omega : n + 1 ≤ k + 1)).not_gt
        (h.1.trans_lt ha)).2 hs
    have h0c (m) (hm : m ≤ n + 1) (a b) (ha : blockStart hi m ≤ rank a)
        (hb : rank b < blockStart hi m) : c a b = 0 :=
      (hcT a b fun k hk h => (h.2.1.trans_lt hb).not_ge (blockStart_mono hi (by omega))).trans
        (hD.leftComponent_eq_zero_of_blockStart_le h0 ha hb)
    obtain ⟨c', hc', hcT', hcm', hT'', hres''⟩ :=
      (hD.withLeftComponents hc).exists_isLeftDifferential_succ hw hr ht hu hT'
        (fun i => (hres i).le_deg)
        (fun m hm a b ha hb => (leftComponent_withLeftComponents hc a b).trans
          (h0c m hm a b ha hb)) (by omega : n + 2 ≤ _) (hD.rank_lt (by omega)) hsc hres'
    have hd : IsLeftDifferential T c' :=
      ⟨hc'.mem, hc'.eq_zero, hc'.idem_mul, hc'.mul_idem, hc'.sum_mul⟩
    refine ⟨c', hd, fun a b h => ?_, fun i j hj hij => ?_, hT'', hres''⟩
    · rw [hcT' a b (h n le_rfl), leftComponent_withLeftComponents,
        hcT a b fun k hk => h k (by omega)]
    · obtain rfl | hj := eq_or_lt_of_le hj
      · exact hcm' i j hij rfl
      · have hv := (hD.blockStart_le_rank_iff (hD.rank_mem j).1 (hD.rank_mem j).2).2 hj
        rw [hcT' _ _ fun h => h.2.2.not_ge hv, leftComponent_withLeftComponents, hcm i j hj hij]

include hw hr ht hu in
/-- **The iterated cone exists.** Let `P` have two red strands and weight zero, and let the
parameters be units. Suppose that the blocks of `T` are resolutions of the standard modules, and
that `T` has no components between different blocks. Then there is a differential that agrees with
the one of `T` inside the blocks, for which the complex is an iterated cone along the complex of
standard modules. By `KLRW.IsStandardCone.projectiveResolution`, it gives a projective resolution of
the cup modules. -/
theorem exists_isStandardCone :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ i a b, lo i ≤ rank a → rank a < hi i → lo i ≤ rank b → rank b < hi i →
        c a b = leftComponent T a b) ∧
      IsStandardCone (KLRW.withLeftComponents T c hc) rank lo hi v := by
  obtain ⟨c, hc, hcT, hcm, hT', -⟩ :=
    hD.exists_isLeftDifferential hw hr ht hu hT hres h0 (Nat.zero_le _)
  have hsame (i j : BlockRep P) (hij : i.1.lastBlockLength = j.1.lastBlockLength) (a b)
      (ha : lo i ≤ rank a) (ha' : rank a < hi i) (hb : lo j ≤ rank b) (hb' : rank b < hi j) :
      c a b = leftComponent T a b := hcT a b fun k _ h => h.2.2.not_ge <|
    (hD.blockStart_le_rank_iff hb hb').2 (hij ▸ (hD.blockStart_le_rank_iff ha ha').1 h.1)
  refine ⟨c, hc, fun i => hsame i i rfl, hD.withLeftComponents hc, hT', fun i => ?_,
    fun i j h hij a b ha ha' hb hb' => ?_, fun i j h => ?_⟩
  · exact (isResolutionOn_withLeftComponents_iff hc fun a b ha ha' hb hb' =>
      hsame i i rfl a b ha ha' hb hb').2 (hres i)
  · rw [leftComponent_withLeftComponents, hsame i j hij a b ha ha' hb hb',
      h0 i j h a b ha ha' hb hb']
  · rw [leftComponent_withLeftComponents, hcm i j (Nat.zero_le _) h]

end IsStandardDecomposition

end Existence

end KLRW
