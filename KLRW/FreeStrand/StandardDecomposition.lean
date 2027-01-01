/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ChangeOfDifferential
public import KLRW.Exactness.DirectSumResolution
public import KLRW.Standard.GradedExact

/-! # Decompositions of a complex into blocks for the standard modules

Let the summands of an `IdempotentSumComplex` be divided into blocks, one block for every class
`i : BlockRep P`, such that the first summand of the block of `i` is the projective module `A e_i`
in the degree of `i`. The components of a tuple at the first summands of the blocks then have
classes in the standard modules. This file relates the tuples on the blocks of one degree to the
complex of standard modules. If the blocks are resolutions of the standard modules, the blocks of
one degree form a direct sum of resolutions.

## Main definitions

* `KLRW.IsStandardDecomposition T rank lo hi v`: the block of the class `i` consists of the summands
  with rank in `[lo i, hi i)`, and its first summand is `v i`.
* `KLRW.blockStart hi n`: the rank that separates the blocks of degree less than `n` from the
  others.
* `KLRW.standardClasses v`: the tuple of the classes, in the standard modules, of the components of
  a tuple at the summands `v i`.

## Main statements

* `KLRW.IsStandardDecomposition.exists_standardClasses_eq`: every element of degree `n` of the
  complex of standard modules is the tuple of classes of a tuple on the blocks of degree `n`.
* `KLRW.IsStandardDecomposition.isResolutionOn_level`: the blocks of degree `n` form a resolution.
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

open Classical in
/-- The idempotent of `i` at the summand `v i` is a tuple on the block of `i`. -/
lemma single_mem_leftModuleOn (i : BlockRep P) : Pi.single (v i) (idemMorph θ i.1) ∈
    leftModuleOn T rank (lo i) (hi i) i.1.lastBlockLength := by
  refine ⟨?_, fun a ha => Pi.single_eq_of_ne (by rintro rfl; exact ha (hD.rank_mem i)) _⟩
  rw [← hD.deg_eq i, ← hD.leftIdem_eq i]
  exact SetLike.mem_coe.2 (single_mem_leftModule (leftIdem_mul_leftIdem T (v i)))

open Classical in
/-- The idempotent of `i` at the summand `v i` absorbs the idempotents of the summands. -/
lemma leftIdem_mul_single (i : BlockRep P) (a : T.ι) :
    leftIdem T a * (Pi.single (v i) (idemMorph θ i.1) : T.ι → KLRWAlg θ P) a =
      (Pi.single (v i) (idemMorph θ i.1) : T.ι → KLRWAlg θ P) a := by
  by_cases ha : a = v i
  · rw [ha, Pi.single_eq_same, hD.leftIdem_eq, (isIdempotentElem_idemMorph i.1).eq]
  · rw [Pi.single_eq_of_ne ha, mul_zero]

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

variable {x : T.ι → KLRWAlg θ P}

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

open Classical in
/-- A sum of tuples with one entry, at the first summands of the blocks of degree `n`, is a tuple on
the blocks of degree `n`. -/
lemma sum_single_mem_leftModuleOn {a : BlockRep P → KLRWAlg θ P}
    (ha : ∀ i, a i * idemMorph θ i.1 = a i) :
    ∑ i : BlockRep P with i.1.lastBlockLength = n, Pi.single (v i) (a i) ∈
      leftModuleOn T rank (blockStart hi n) (blockStart hi (n + 1)) n := by
  refine sum_mem fun i hi => ?_
  have hin := (Finset.mem_filter.1 hi).2
  refine ⟨hin ▸ hD.deg_eq i ▸ single_mem_leftModule (hD.leftIdem_eq i ▸ ha i), fun b hb => ?_⟩
  refine Pi.single_eq_of_ne (fun h : b = v i => hb ?_) _
  exact h ▸ hD.rank_mem_level hin

/-- **Lifting classes.** Every element of degree `n` of the complex of standard modules is the tuple
of classes of a tuple on the blocks of degree `n`. -/
lemma exists_standardClasses_eq {z : (i : BlockRep P) → standardModule θ i.1}
    (hz : z ∈ standardDegreePart θ P n) :
    ∃ x ∈ leftModuleOn T rank (blockStart hi n) (blockStart hi (n + 1)) n,
      standardClasses v x = z := by
  classical
  choose a ha haz using fun i => exists_coe_eq_mk (z i)
  have hx := hD.sum_single_mem_leftModuleOn (n := n) ha
  refine ⟨_, hx, funext fun j => ?_⟩
  by_cases hj : j.1.lastBlockLength = n
  · refine Subtype.ext ((hD.coe_standardClasses hx.1 j).trans ((haz j).trans ?_).symm)
    rw [Finset.sum_apply, Finset.sum_eq_single j, Pi.single_eq_same]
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

end KLRW
