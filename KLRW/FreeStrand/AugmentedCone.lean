/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.StandardConeSoundness

/-! # Iterated cones of resolutions with a general augmentation

Let `P` have two red strands and weight zero, and let the parameters be units. In
`KLRW/FreeStrand/StandardConeSoundness.lean` the summands of a complex `T` are divided into blocks,
each a resolution of a standard module `A e_Y / N_Y`, and the block of `Y` has *one* summand of
lowest degree, the module `A e_Y` itself. The minimal complexes are not of this form: there the
summands of lowest degree of a block are pieces `A g` of `A e_Y`, for idempotents `g` of
`e_Y A e_Y`. If the block is a retract of a resolution of the standard module, its augmentation is
still a right multiplication: a tuple `x` goes to the class of `∑ a, x a * w a` for a family of
elements `w a ∈ A e_Y`.

This file proves the soundness of iterated cones for such blocks. The condition on the leading
components is no longer an equation with the elements `KLRW.moveElt`, but the congruence
`∑ b, d_ab * w b ≡ w a * moveElt Y Y₂` modulo the ideal of the standard module of `Y₂`.

## Main definitions

* `KLRW.IsAugmentedDecomposition T rank Y lo hi w`: the block of the name `k` consists of the
  summands with rank in `[lo k, hi k)`, and it is a resolution of the standard module of `Y k` with
  the augmentation given by `w k`.
* `KLRW.InducesMoves T rank Y lo hi w F`: the matrix `F` induces the differential of the complex of
  standard modules on the summands of lowest degree of the blocks.
* `KLRW.IsAugmentedCone T rank Y lo hi w`: a decomposition whose leading components induce the
  differential of the complex of standard modules.
* `KLRW.augmentedClasses w`: the tuple of the classes of the sums `∑ a, x a * w i a`.

## Main statements

* `KLRW.IsAugmentedCone.isResolutionOn`: the blocks of degree at least `n` are a resolution.
* `KLRW.IsAugmentedCone.exists_leftD_eq`: exactness in positive degrees.
* `KLRW.IsAugmentedCone.exists_leftD_eq_iff`: exactness in degree zero, before the augmentation.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}

/-! ## The conditions -/

/-- The summands of the complex `T` are divided into resolutions of the standard modules of the
states `Y k`, with general augmentations. There is one block for every name `k`: the summands with
rank in the interval `[lo k, hi k)`. The augmentation of the block of `k` sends a tuple `x` to the
class of `∑ a, x a * w k a` in the standard module of `Y k`. The components between blocks of
different degrees are arbitrary, as long as they lower the rank. -/
structure IsAugmentedDecomposition {P : KLRWStructure Γ 2} {κ : Type*}
    (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ) (Y : κ → KLRWObject P)
    (lo hi : κ → ℕ) (w : κ → T.ι → KLRWAlg θ P) : Prop where
  /-- Every summand lies in a block. -/
  exists_mem : ∀ a, ∃ k, lo k ≤ rank a ∧ rank a < hi k
  /-- The intervals of different names are disjoint. -/
  disjoint : ∀ k l, k ≠ l → hi k ≤ lo l ∨ hi l ≤ lo k
  /-- The blocks are ordered by the degrees of the states. -/
  hi_le_lo : ∀ k l, (Y k).lastBlockLength < (Y l).lastBlockLength → hi k ≤ lo l
  /-- The differential lowers the rank. -/
  isTriangular : IsTriangular T rank
  /-- There are no components between different blocks of the same degree. -/
  leftComponent_eq_zero : ∀ k l, k ≠ l → (Y k).lastBlockLength = (Y l).lastBlockLength → ∀ a b,
    lo k ≤ rank a → rank a < hi k → lo l ≤ rank b → rank b < hi l → leftComponent T a b = 0
  /-- The augmentation of the block of `k` has values in `A e_{Y k}`. -/
  mul_idemMorph : ∀ k a, w k a * idemMorph θ (Y k) = w k a
  /-- The augmentation of the block of `k` only sees its summands of lowest degree. -/
  eq_zero : ∀ k a, ¬((lo k ≤ rank a ∧ rank a < hi k) ∧ T.deg a = (Y k).lastBlockLength) →
    w k a = 0
  /-- The block of `k` is a resolution, and its boundaries are the kernel of the augmentation. -/
  isResolutionOn_block : ∀ k, IsResolutionOn T rank (lo k) (hi k) (Y k).lastBlockLength
    (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P) (w k)) (standardIdeal θ (Y k)))
  /-- The augmentation of the block of `k` is surjective. -/
  exists_sub_mem : ∀ k, ∃ x ∈ leftModuleOn T rank (lo k) (hi k) (Y k).lastBlockLength,
    ∑ a, x a * w k a - idemMorph θ (Y k) ∈ standardIdeal θ (Y k)

/-- The sum of the products of a tuple with a family that has a single entry. -/
lemma sum_mul_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [NonUnitalNonAssocSemiring A]
    (x : ι → A) (v : ι) (c : A) : ∑ a, x a * Pi.single (M := fun _ => A) v c a = x v * c := by
  rw [Finset.sum_eq_single v (fun a _ ha => by rw [Pi.single_eq_of_ne ha, mul_zero]) (by simp),
    Pi.single_eq_same]

omit [DecidableRel Γ.Adj] in
open Classical in
/-- **Blocks with a first summand.** If the block of every `k` has exactly one summand `v k` of
lowest degree, this summand is the module `A e_{Y k}`, and the boundaries of the block are the
tuples whose component at `v k` is in the ideal of the standard module, then the augmentations with
the single entry `e_{Y k}` at `v k` make the blocks resolutions of the standard modules. -/
theorem isAugmentedDecomposition_single {P : KLRWStructure Γ 2} {κ : Type*}
    {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
    {Y : κ → KLRWObject P} {lo hi : κ → ℕ} {v : κ → T.ι}
    (hv : ∀ k, lo k ≤ rank (v k) ∧ rank (v k) < hi k)
    (hdeg : ∀ k, T.deg (v k) = (Y k).lastBlockLength)
    (hidem : ∀ k, leftIdem T (v k) = idemMorph θ (Y k))
    (hmem : ∀ a, ∃ k, lo k ≤ rank a ∧ rank a < hi k)
    (hdisj : ∀ k l, k ≠ l → hi k ≤ lo l ∨ hi l ≤ lo k)
    (hle : ∀ k l, (Y k).lastBlockLength < (Y l).lastBlockLength → hi k ≤ lo l)
    (hT : IsTriangular T rank)
    (h0 : ∀ k l, k ≠ l → (Y k).lastBlockLength = (Y l).lastBlockLength → ∀ a b, lo k ≤ rank a →
      rank a < hi k → lo l ≤ rank b → rank b < hi l → leftComponent T a b = 0)
    (hres : ∀ k, IsResolutionOn T rank (lo k) (hi k) (Y k).lastBlockLength
      (Submodule.comap (LinearMap.proj (v k)) (standardIdeal θ (Y k)))) :
    IsAugmentedDecomposition T rank Y lo hi fun k => Pi.single (v k) (idemMorph θ (Y k)) := by
  refine ⟨hmem, hdisj, hle, hT, h0, fun k a => ?_, fun k a h => Pi.single_eq_of_ne ?_ _,
    fun k => (hres k).congr fun x hx => ?_, fun k => ⟨Pi.single (v k) (idemMorph θ (Y k)),
      ⟨?_, fun a ha => Pi.single_eq_of_ne ?_ _⟩, ?_⟩⟩
  · by_cases ha : a = v k
    · rw [ha, Pi.single_eq_same, (isIdempotentElem_idemMorph (Y k)).eq]
    · rw [Pi.single_eq_of_ne ha, zero_mul]
  · rintro rfl
    exact h ⟨hv k, hdeg k⟩
  · have hx' := hidem k ▸ hx.1.1 (v k)
    rw [Submodule.mem_comap, Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [smul_eq_mul, sum_mul_single, hx', LinearMap.proj_apply]
  · rw [← hdeg k, ← hidem k]
    exact SetLike.mem_coe.2 (single_mem_leftModule (leftIdem_mul_leftIdem T (v k)))
  · rintro rfl
    exact ha (hv k)
  · rw [sum_mul_single, Pi.single_eq_same, (isIdempotentElem_idemMorph (Y k)).eq, sub_self]
    exact zero_mem _

/-- The matrix `F` induces the differential of the complex of standard modules: for a summand `a` of
lowest degree of the block of `k` and a name `l` of a degree that is smaller by one, the
augmentation of the block of `l` sends the row `a` of `F` to the class of
`w k a * moveElt (Y k) (Y l)`. -/
def InducesMoves [LinearOrder V] {P : KLRWStructure Γ 2} {κ : Type*}
    (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ) (Y : κ → KLRWObject P)
    (lo hi : κ → ℕ) (w : κ → T.ι → KLRWAlg θ P) (F : T.ι → T.ι → KLRWAlg θ P) : Prop :=
  ∀ k l, (Y k).lastBlockLength = (Y l).lastBlockLength + 1 → ∀ a, lo k ≤ rank a → rank a < hi k →
    T.deg a = (Y k).lastBlockLength →
      ∑ b, F a b * w l b - w k a * moveElt θ (Y k) (Y l) ∈ standardIdeal θ (Y l)

/-- The complex `T` is an iterated cone of resolutions of the standard modules of the states `Y k`,
with general augmentations: it is divided into such resolutions
(`KLRW.IsAugmentedDecomposition`), and its leading components induce the differential of the complex
of standard modules. A cone `KLRW.IsNamedCone`, whose blocks have one summand `v k` of lowest degree
with the module `A e_{Y k}`, satisfies this for the `w k` with the single entry `e_{Y k}` at `v k`
(`KLRW.IsNamedCone.isAugmentedCone`). -/
structure IsAugmentedCone [LinearOrder V] {P : KLRWStructure Γ 2} {κ : Type*}
    (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ) (Y : κ → KLRWObject P)
    (lo hi : κ → ℕ) (w : κ → T.ι → KLRWAlg θ P) : Prop
    extends IsAugmentedDecomposition T rank Y lo hi w where
  /-- The leading components between two blocks induce the map between the standard modules. -/
  inducesMoves : InducesMoves T rank Y lo hi w (leftComponent T)

/-! ## The classes in the standard modules -/

/-- The classes of the sums `∑ a, x a * w i a`: the linear map that sends a tuple `x` to the tuple
of the classes of `(∑ a, x a * w i a) * e_i` in the standard modules `A e_i / N_i`. -/
noncomputable def augmentedClasses {numRed : ℕ} {P : KLRWStructure Γ numRed} {ι : Type*} [Fintype ι]
    (w : BlockRep P → ι → KLRWAlg θ P) :
    (ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (i : BlockRep P) → standardModule θ i.1 :=
  LinearMap.pi fun i => LinearMap.toSpanSingleton (KLRWAlg θ P) (standardModule θ i.1)
    ⟨Submodule.Quotient.mk (idemMorph θ i.1), Submodule.mem_span_singleton_self _⟩ ∘ₗ
      Fintype.linearCombination (KLRWAlg θ P) (w i)

variable {P : KLRWStructure Γ 2} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {rank : T.ι → ℕ} {lo hi : BlockRep P → ℕ} {w : BlockRep P → T.ι → KLRWAlg θ P} {n m : ℕ}
variable {i j : BlockRep P} {a : T.ι} {x y z : T.ι → KLRWAlg θ P}

namespace IsAugmentedDecomposition

variable (hT : IsAugmentedDecomposition T rank (fun i : BlockRep P => i.1) lo hi w)
include hT

/-! ## The blocks of one degree -/

lemma blockStart_le (h : n ≤ i.1.lastBlockLength) : blockStart hi n ≤ lo i :=
  Finset.sup_le fun j hj => hT.hi_le_lo j i ((Finset.mem_filter.1 hj).2.trans_le h)

/-- A summand of the block of `i` has rank at least `blockStart hi n` if and only if the degree of
`i` is at least `n`. -/
lemma blockStart_le_rank_iff (h₁ : lo i ≤ rank a) (h₂ : rank a < hi i) :
    blockStart hi n ≤ rank a ↔ n ≤ i.1.lastBlockLength := by
  refine ⟨fun h => ?_, fun h => (hT.blockStart_le h).trans h₁⟩
  by_contra! h'
  exact (h₂.trans_le ((le_blockStart hi h').trans h)).false

/-- There are no blocks of degree larger than the number of black strands. -/
lemma rank_lt (hn : BasisSpan.height P.blackStrands < n) (a : T.ι) :
    rank a < blockStart hi n := by
  obtain ⟨i, -, h⟩ := hT.exists_mem a
  exact h.trans_le (le_blockStart hi (i.1.lastBlockLength_le.trans_lt hn))

lemma coe_augmentedClasses (x : T.ι → KLRWAlg θ P) (i : BlockRep P) :
    (augmentedClasses w x i : KLRWAlg θ P ⧸ standardIdeal θ i.1) =
      Submodule.Quotient.mk (∑ a, x a * w i a) := by
  refine congrArg Submodule.Quotient.mk (show (∑ a, x a • w i a) * idemMorph θ i.1 = _ from ?_)
  simp only [smul_eq_mul, Finset.sum_mul, mul_assoc, hT.mul_idemMorph]

/-- The class at `i` is zero if and only if the sum is in the ideal of the standard module. -/
lemma augmentedClasses_eq_zero_iff (x : T.ι → KLRWAlg θ P) :
    augmentedClasses w x i = 0 ↔ ∑ a, x a * w i a ∈ standardIdeal θ i.1 := by
  rw [Subtype.ext_iff, hT.coe_augmentedClasses]
  exact Submodule.Quotient.mk_eq_zero _

/-- The classes of a tuple of degree `n` have degree `n` in the complex of standard modules. -/
lemma augmentedClasses_mem (hx : x ∈ leftModule T n) :
    augmentedClasses w x ∈ standardDegreePart θ P n := fun i hi => by
  refine (hT.augmentedClasses_eq_zero_iff x).2 ?_
  rw [Finset.sum_eq_zero fun a _ => ?_]
  · exact zero_mem _
  · by_cases ha : T.deg a = n
    · rw [hT.eq_zero i a fun h => hi (h.2.symm.trans ha), mul_zero]
    · rw [hx.2 a ha, zero_mul]

/-- The classes only depend on the projections onto the blocks. -/
lemma sum_rankProj_mul {l h : ℕ} (hl : l ≤ lo i) (hh : hi i ≤ h) (x : T.ι → KLRWAlg θ P) :
    ∑ a, rankProj rank l h x a * w i a = ∑ a, x a * w i a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : l ≤ rank a ∧ rank a < h
  · rw [rankProj_apply_of_mem x ha]
  · rw [hT.eq_zero i a fun h' => ha (by omega), mul_zero, mul_zero]

/-- The classes of a tuple on the block of `i` are zero at all other names. -/
lemma augmentedClasses_eq_zero_of_mem {i j : BlockRep P}
    (hx : x ∈ leftModuleOn T rank (lo i) (hi i) n) (hij : i ≠ j) : augmentedClasses w x j = 0 := by
  refine (hT.augmentedClasses_eq_zero_iff x).2 ?_
  rw [Finset.sum_eq_zero fun a _ => ?_]
  · exact zero_mem _
  · by_cases ha : lo i ≤ rank a ∧ rank a < hi i
    · rw [hT.eq_zero j a fun h' => by have := hT.disjoint i j hij; omega, mul_zero]
    · rw [hx.2 a ha, zero_mul]

/-- **Lifting classes.** Every element of degree `n` of the complex of standard modules is the tuple
of classes of a tuple on the blocks of degree `n`. -/
lemma exists_augmentedClasses_eq {z : (i : BlockRep P) → standardModule θ i.1}
    (hz : z ∈ standardDegreePart θ P n) :
    ∃ x ∈ leftModuleOn T rank (blockStart hi n) (blockStart hi (n + 1)) n,
      augmentedClasses w x = z := by
  classical
  choose c hc hcz using fun i => exists_coe_eq_mk (z i)
  choose x hx hxe using hT.exists_sub_mem
  refine ⟨∑ i : BlockRep P with i.1.lastBlockLength = n, c i • x i, sum_mem fun i hi => ?_,
    funext fun j => ?_⟩
  · obtain rfl := (Finset.mem_filter.1 hi).2
    exact Submodule.smul_mem _ _ (leftModuleOn_mono (hT.blockStart_le le_rfl)
      (le_blockStart _ (Nat.lt_succ_self _)) (hx i))
  · have hij (i : BlockRep P) (h : i ≠ j) := hT.augmentedClasses_eq_zero_of_mem (hx i) h
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply]
    by_cases hj : j.1.lastBlockLength = n
    · rw [Finset.sum_eq_single_of_mem j (by simpa using hj) fun i _ h => by
        rw [hij i h, smul_zero]]
      refine Subtype.ext ((congrArg (c j • ·) (hT.coe_augmentedClasses (x j) j)).trans
        (((Submodule.Quotient.eq _).2 ?_).trans (hcz j).symm))
      have h : c j * ∑ a, x j a * w j a - c j =
          c j * (∑ a, x j a * w j a - idemMorph θ j.1) := by rw [mul_sub, hc j]
      exact (congrArg (· ∈ standardIdeal θ j.1) h).mpr (Ideal.mul_mem_left _ _ (hxe j))
    · rw [hz j hj]
      exact Finset.sum_eq_zero fun i hi => by
        rw [hij i (by rintro rfl; exact hj (Finset.mem_filter.1 hi).2), smul_zero]

/-- **The blocks of one degree.** The blocks of degree `n` form a resolution, and its boundaries are
the tuples whose classes are zero. -/
theorem isResolutionOn_level (n : ℕ) :
    IsResolutionOn T rank (blockStart hi n) (blockStart hi (n + 1)) n
      (LinearMap.ker (augmentedClasses w)) := by
  refine (isResolutionOn_iInf_comap_rankProj
    (κ := {i : BlockRep P // i.1.lastBlockLength = n}) (los := fun i => lo i.1)
    (his := fun i => hi i.1) (fun i => ⟨hT.blockStart_le i.2.ge, le_blockStart hi (by omega)⟩)
    (fun i j h => hT.disjoint i.1 j.1 (Subtype.coe_ne_coe.2 h)) (fun a h₁ h₂ => ?_)
    (fun i j h => hT.leftComponent_eq_zero i.1 j.1 (Subtype.coe_ne_coe.2 h)
      (i.2.trans j.2.symm)) fun i => i.2 ▸ hT.isResolutionOn_block i.1).congr fun x hx => ?_
  · obtain ⟨i, hi⟩ := hT.exists_mem a
    have h := (hT.blockStart_le_rank_iff hi.1 hi.2).1 h₁
    have h' := mt (hT.blockStart_le_rank_iff hi.1 hi.2).2 (not_le.2 h₂)
    exact ⟨⟨i, by omega⟩, hi⟩
  · rw [LinearMap.mem_ker, Submodule.mem_iInf, Subtype.forall, funext_iff]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h _ => ?_⟩
    · by_cases hi : i.1.lastBlockLength = n
      · exact (hT.augmentedClasses_eq_zero_iff x).2
          (hT.sum_rankProj_mul le_rfl le_rfl x ▸ h hi)
      · exact hT.augmentedClasses_mem hx.1 i hi
    · change ∑ a, rankProj rank (lo i) (hi i) x a * w i a ∈ standardIdeal θ i.1
      rw [hT.sum_rankProj_mul le_rfl le_rfl]
      exact (hT.augmentedClasses_eq_zero_iff x).1 h

/-! ## The induction step -/

section Step

variable [LinearOrder V] (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

variable {F : T.ι → T.ι → KLRWAlg θ P}

omit hT in
/-- The difference of the two sums in `augmentedClasses_eq_standardDifferential`, by the summands of
`T`. -/
lemma sum_mul_sub_eq_sum (F : T.ι → T.ι → KLRWAlg θ P) (w : BlockRep P → T.ι → KLRWAlg θ P)
    (y : T.ι → KLRWAlg θ P) (j : BlockRep P) :
    ∑ b, (∑ a, y a * F a b) * w j b - ∑ i, (∑ a, y a * w i a) * moveElt θ i.1 j.1 =
      ∑ a, y a * (∑ b, F a b * w j b - ∑ i, w i a * moveElt θ i.1 j.1) := by
  simp only [Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (γ := BlockRep P)]

/-- One summand `a` of the blocks of degree at least `n + 1`: its row in a matrix that induces the
differential of the complex of standard modules. -/
lemma sum_mul_sub_mem (hF : InducesMoves T rank (fun i : BlockRep P => i.1) lo hi w F)
    (hj : j.1.lastBlockLength = n) (hd : T.deg a = n + 1) (ha : blockStart hi (n + 1) ≤ rank a) :
    ∑ b, F a b * w j b - ∑ i, w i a * moveElt θ i.1 j.1 ∈ standardIdeal θ j.1 := by
  obtain ⟨i, h₁, h₂⟩ := hT.exists_mem a
  have h := (hT.blockStart_le_rank_iff h₁ h₂).1 ha
  have h' := (hT.isResolutionOn_block i).le_deg a h₁ h₂
  rw [Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
  · exact hF i j (by beta_reduce; omega) a h₁ h₂ (by beta_reduce; omega)
  · rw [hT.eq_zero l a fun h' => by have := hT.disjoint l i hl; omega, zero_mul]

/-- **The lowest components and the differential of the complex of standard modules.** Let `y` be a
tuple of degree `n + 1` on the blocks of degree at least `n + 1`, and let `z` be a tuple of degree
`n` with the same augmentations as the product of `y` with a matrix that induces the differential
of the complex of standard modules. Then the classes of `z` are the differential of those of `y`. -/
lemma augmentedClasses_eq_standardDifferential
    (hF : InducesMoves T rank (fun i : BlockRep P => i.1) lo hi w F)
    (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) m (n + 1)) (hz : z ∈ leftModule T n)
    (h : ∀ j : BlockRep P, j.1.lastBlockLength = n →
      ∑ b, z b * w j b = ∑ b, (∑ a, y a * F a b) * w j b) :
    augmentedClasses w z = standardDifferential θ hw ht hu (augmentedClasses w y) := by
  refine funext fun j => ?_
  by_cases hj : j.1.lastBlockLength = n
  · refine Subtype.ext ((hT.coe_augmentedClasses _ j).trans (Eq.trans ?_
      (coe_standardDifferential hw ht hu (hT.coe_augmentedClasses y) j).symm))
    rw [h j hj, Submodule.Quotient.eq, sum_mul_sub_eq_sum]
    refine sum_mem fun a _ => ?_
    by_cases ha : T.deg a = n + 1 ∧ blockStart hi (n + 1) ≤ rank a
    · exact Ideal.mul_mem_left _ _ (hT.sum_mul_sub_mem hF hj ha.1 ha.2)
    · rw [apply_eq_zero_of_mem_leftModuleOn_of_not_and hy fun h => ha ⟨h.2, h.1.1⟩, zero_mul]
      exact zero_mem _
  · rw [hT.augmentedClasses_mem hz j hj,
      standardDifferential_mem_standardDegreePart hw ht hu (hT.augmentedClasses_mem hy.1) j hj]

/-- **The boundaries of the cone.** Let `g` be a map from the tuples on the blocks of degree at
least `n + 1` that induces the differential of the complex of standard modules on the classes. The
submodule generated by the tuples with class zero and the image of `g` consists of the tuples whose
classes are in the image of the part of degree `n + 1` under the differential. -/
lemma ker_augmentedClasses_sup_map_eq (hm : n + 2 ≤ m)
    {g : (T.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] T.ι → KLRWAlg θ P}
    (hg : ∀ y ∈ leftModuleOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1),
      augmentedClasses w (g y) = standardDifferential θ hw ht hu (augmentedClasses w y)) :
    LinearMap.ker (augmentedClasses w) ⊔
        (leftModuleOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1)).map g =
      ((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
        (augmentedClasses w) := by
  refine le_antisymm (sup_le (fun x hx => ?_) ?_) ?_
  · rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
    exact zero_mem _
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hT.augmentedClasses_mem hy.1, (hg y hy).symm⟩
  · rintro x ⟨z, hz, hzx⟩
    obtain ⟨y, hy, rfl⟩ := hT.exists_augmentedClasses_eq hz
    have hy' := leftModuleOn_mono le_rfl (blockStart_mono hi hm) hy
    refine Submodule.mem_sup.2 ⟨x - g y, ?_, _, Submodule.mem_map_of_mem hy', sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, hg y hy', hzx, sub_self]

/-- **Injectivity in the lowest degree.** The differential of the complex of standard modules kills
the classes of a tuple of degree `n + 1` if and only if they are in the image of the differential.
This is the exactness of the complex of standard modules in degree `n + 1`. -/
lemma standardDifferential_augmentedClasses_eq_zero_iff (hy : y ∈ leftModule T (n + 1)) :
    standardDifferential θ hw ht hu (augmentedClasses w y) = 0 ↔
      y ∈ ((standardDegreePart θ P (n + 2)).map (standardDifferential θ hw ht hu)).comap
        (augmentedClasses w) := by
  rw [map_standardDifferential_standardDegreePart_add_two hw ht hu]
  exact ⟨fun h => ⟨hT.augmentedClasses_mem hy, h⟩, fun h => h.2⟩

/-- **The start of the induction.** If `n` is larger than the number of black strands, there are no
blocks of degree at least `n`, and they are trivially a resolution. -/
lemma isResolutionOn_of_height_lt (hn : BasisSpan.height P.blackStrands < n) :
    IsResolutionOn T rank (blockStart hi n) m n
      (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
        (augmentedClasses w)) := by
  refine (isResolutionOn_bot fun a h _ => (h.not_gt (hT.rank_lt hn a)).elim).congr fun x hx => ?_
  obtain rfl := eq_zero_of_mem_leftModuleOn hx fun a h _ => (h.not_gt (hT.rank_lt hn a)).elim
  exact iff_of_true (zero_mem _) (zero_mem _)

end Step

end IsAugmentedDecomposition

/-! ## Soundness -/

namespace IsAugmentedCone

variable [LinearOrder V] (hT : IsAugmentedCone T rank (fun i : BlockRep P => i.1) lo hi w)
variable (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
include hT

/-- The differential from the blocks of degree at least `n + 1` to the blocks of degree `n` induces
the differential of the complex of standard modules on the classes. -/
lemma augmentedClasses_leftDOn
    (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) m (n + 1)) :
    augmentedClasses w (leftDOn T rank (blockStart hi n) (blockStart hi (n + 1)) y) =
      standardDifferential θ hw ht hu (augmentedClasses w y) :=
  hT.augmentedClasses_eq_standardDifferential hw ht hu hT.inducesMoves hy
    (leftDOn_mem_leftModuleOn hy.1).1 fun j hj => by
      rw [leftDOn_apply, hT.sum_rankProj_mul (hT.blockStart_le hj.ge)
        (le_blockStart hi (by omega))]
      simp only [leftD_apply]

/-- **The blocks of degree at least `n` are a resolution.** Its boundaries of degree `n` are the
tuples whose classes are in the image of the part of degree `n + 1` under the differential of the
complex of standard modules. -/
theorem isResolutionOn (hn : n ≤ BasisSpan.height P.blackStrands + 1) :
    IsResolutionOn T rank (blockStart hi n)
      (blockStart hi (BasisSpan.height P.blackStrands + 2)) n
      (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
        (augmentedClasses w)) := by
  induction hn using Nat.decreasingInduction with
  | self => exact hT.isResolutionOn_of_height_lt hw ht hu (Nat.lt_succ_self _)
  | of_succ n hn ih =>
    have hg {y m} := hT.augmentedClasses_leftDOn hw ht hu (y := y) (m := m) (n := n)
    rw [← hT.ker_augmentedClasses_sup_map_eq hw ht hu
      (m := BasisSpan.height P.blackStrands + 2) (by omega) fun y hy => hg hy]
    refine .cone hT.isTriangular (blockStart_mono hi n.le_succ) (blockStart_mono hi (by omega))
      (hT.isResolutionOn_level n) ih fun y hy h =>
        (hT.standardDifferential_augmentedClasses_eq_zero_iff hw ht hu hy.1).1 ?_
    rw [← hg hy, LinearMap.mem_ker.1 h]

/-- The complex of all summands is a resolution. -/
lemma isResolutionOn_zero :
    IsResolutionOn T rank 0 (blockStart hi (BasisSpan.height P.blackStrands + 2)) 0
      (((standardDegreePart θ P 1).map (standardDifferential θ hw ht hu)).comap
        (augmentedClasses w)) :=
  (congrArg (IsResolutionOn T rank · _ 0 _) (blockStart_zero hi)).mp
    (hT.isResolutionOn hw ht hu (Nat.zero_le _))

include hw ht hu in
/-- **Exactness in positive degrees.** Every cycle of positive degree is a boundary. -/
theorem exists_leftD_eq (n : ℕ) (x : T.ι → KLRWAlg θ P) (hx : x ∈ leftModule T (n + 1))
    (hd : leftD T x = 0) : ∃ w ∈ leftModule T (n + 2), leftD T w = x :=
  (hT.isResolutionOn_zero hw ht hu).exists_leftD_eq (hT.rank_lt (by omega)) n x hx hd

include hw in
/-- **Exactness in degree zero.** A tuple of degree zero is a boundary if and only if the
augmentation of the complex of standard modules kills its classes. -/
theorem exists_leftD_eq_iff (hx : x ∈ leftModule T 0) :
    (∃ w ∈ leftModule T 1, leftD T w = x) ↔
      totalAugmentation hr ht hu (augmentedClasses w x) = 0 := by
  have h := (hT.isResolutionOn_zero hw ht hu).exists_leftD_eq_iff (hT.rank_lt (by omega)) x hx
  rw [map_standardDifferential_standardDegreePart_one hw hr ht hu] at h
  exact h.trans ⟨fun h => h.2, fun h => ⟨hT.augmentedClasses_mem hx, h⟩⟩

end IsAugmentedCone

end KLRW
