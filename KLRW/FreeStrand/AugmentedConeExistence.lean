/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ConeExtension
public import KLRW.FreeStrand.AugmentedCone

/-! # Existence of iterated cones with general augmentations

Let `P` have two red strands and weight zero, and let the parameters `t` and `u` be units. Suppose
that the summands of a complex `T` are divided into resolutions of the standard modules, with
general augmentations (`KLRW.IsAugmentedDecomposition`), and that `T` has no components between
different blocks. This file shows that components between the blocks exist for which `T` is an
iterated cone along the complex of standard modules. Their part of lowest degree can be prescribed:
it is any matrix that induces the differential of the complex of standard modules
(`KLRW.IsLeadingMatrix`). The other components are not computed.

The proof is a downward induction on `n`, for the blocks of degree at least `n`. In each step the
components from the blocks of degree greater than `n` to those of degree `n` are filled in
(`KLRW.exists_isResolutionOn_cone`).

## Main definitions

* `KLRW.IsLeadingMatrix T rank Y lo hi w F`: the matrix `F` consists of components of lowest degree
  between the blocks, and it induces the differential of the complex of standard modules.
* `KLRW.leadingMatrix θ Y w v`: such a matrix, for the augmentations `w k` and lifts `v k` of the
  generators of the standard modules (`KLRW.IsAugmentedDecomposition.isLeadingMatrix`).

## Main statements

* `KLRW.IsAugmentedDecomposition.exists_isLeftDifferential_of_isLeadingMatrix`: the components
  between the blocks exist, for the chosen states of the far classes.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}

/-! ## Changing the differential -/

section ChangeOfDifferential

variable {κ : Type*} {Y : κ → KLRWObject P} {lo hi : κ → ℕ} {w : κ → T.ι → KLRWAlg θ P}

/-- A decomposition into resolutions stays one for a triangular differential that agrees with the
one of `T` between the blocks of the same degree. -/
lemma IsAugmentedDecomposition.withLeftComponents (hT : IsAugmentedDecomposition T rank Y lo hi w)
    {c : T.ι → T.ι → KLRWAlg θ P} (hc : IsLeftDifferential T c)
    (hcT : ∀ k l, (Y k).lastBlockLength = (Y l).lastBlockLength → ∀ a b, lo k ≤ rank a →
      rank a < hi k → lo l ≤ rank b → rank b < hi l → c a b = leftComponent T a b)
    (htri : IsTriangular (KLRW.withLeftComponents T c hc) rank) :
    IsAugmentedDecomposition (KLRW.withLeftComponents T c hc) rank Y lo hi w where
  exists_mem := hT.exists_mem
  disjoint := hT.disjoint
  hi_le_lo := hT.hi_le_lo
  isTriangular := htri
  leftComponent_eq_zero k l hkl h a b h₁ h₂ h₃ h₄ := by
    rw [leftComponent_withLeftComponents, hcT k l h a b h₁ h₂ h₃ h₄,
      hT.leftComponent_eq_zero k l hkl h a b h₁ h₂ h₃ h₄]
  mul_idemMorph := hT.mul_idemMorph
  eq_zero := hT.eq_zero
  isResolutionOn_block k :=
    (isResolutionOn_withLeftComponents_iff hc fun a b => hcT k k rfl a b).2
      (hT.isResolutionOn_block k)
  exists_sub_mem := hT.exists_sub_mem

end ChangeOfDifferential

/-! ## Matrices of leading components -/

section LeadingMatrix

variable [LinearOrder V] {κ : Type*}

/-- The matrix `F` consists of components of lowest degree between the blocks of `T`: an entry that
is not zero goes from a summand of lowest degree of the block of some `k` to one of the block of
some `l`, where the degree of `Y l` is smaller by one than the degree of `Y k`. It induces the
differential of the complex of standard modules. -/
structure IsLeadingMatrix (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ)
    (Y : κ → KLRWObject P) (lo hi : κ → ℕ) (w : κ → T.ι → KLRWAlg θ P)
    (F : T.ι → T.ι → KLRWAlg θ P) : Prop where
  /-- The support of the matrix. -/
  exists_mem : ∀ a b, F a b ≠ 0 → ∃ k l, (Y k).lastBlockLength = (Y l).lastBlockLength + 1 ∧
    ((lo k ≤ rank a ∧ rank a < hi k) ∧ T.deg a = (Y k).lastBlockLength) ∧
      (lo l ≤ rank b ∧ rank b < hi l) ∧ T.deg b = (Y l).lastBlockLength
  /-- The entries are compatible with the idempotents of the rows. -/
  idem_mul : ∀ a b, leftIdem T a * F a b = F a b
  /-- The entries are compatible with the idempotents of the columns. -/
  mul_idem : ∀ a b, F a b * leftIdem T b = F a b
  /-- The matrix induces the differential of the complex of standard modules. -/
  inducesMoves : InducesMoves T rank Y lo hi w F

/-- This property does not depend on the differential of `T`. -/
lemma IsLeadingMatrix.withLeftComponents {Y : κ → KLRWObject P} {lo hi : κ → ℕ}
    {w : κ → T.ι → KLRWAlg θ P} {F : T.ι → T.ι → KLRWAlg θ P}
    (hF : IsLeadingMatrix T rank Y lo hi w F) {c : T.ι → T.ι → KLRWAlg θ P}
    (hc : IsLeftDifferential T c) :
    IsLeadingMatrix (KLRW.withLeftComponents T c hc) rank Y lo hi w F :=
  ⟨hF.exists_mem, hF.idem_mul, hF.mul_idem, hF.inducesMoves⟩

end LeadingMatrix

section Explicit

variable [LinearOrder V] {κ : Type*} [Fintype κ]
variable {Y : κ → KLRWObject P} {lo hi : κ → ℕ} {w v : κ → T.ι → KLRWAlg θ P}

variable (θ) in
/-- The matrix with the entry `w k a * moveElt θ (Y k) (Y l) * v l b` between a summand `a` of the
block of `k` and a summand `b` of the block of `l`, if the degree of `Y l` is smaller by one than
the degree of `Y k`, and the entry zero otherwise
(`KLRW.IsAugmentedDecomposition.leadingMatrix_apply`). Here `w k` is the augmentation of the block
of `k`, and `v l` is meant to be a tuple that the augmentation of the block of `l` sends to the
class of the idempotent. -/
noncomputable def leadingMatrix {ι : Type*} (Y : κ → KLRWObject P) (w v : κ → ι → KLRWAlg θ P)
    (a b : ι) : KLRWAlg θ P :=
  ∑ k, ∑ l with (Y k).lastBlockLength = (Y l).lastBlockLength + 1,
    w k a * moveElt θ (Y k) (Y l) * v l b

namespace IsAugmentedDecomposition

variable (hT : IsAugmentedDecomposition T rank Y lo hi w)
variable (hv : ∀ k, v k ∈ leftModuleOn T rank (lo k) (hi k) (Y k).lastBlockLength)
include hT hv

/-- The entries of the matrix between the blocks of two names whose degrees differ by one. -/
lemma leadingMatrix_apply {k l : κ} (hkl : (Y k).lastBlockLength = (Y l).lastBlockLength + 1)
    {a b : T.ι} (ha : lo k ≤ rank a ∧ rank a < hi k) (hb : lo l ≤ rank b ∧ rank b < hi l) :
    leadingMatrix θ Y w v a b = w k a * moveElt θ (Y k) (Y l) * v l b := by
  rw [leadingMatrix, Finset.sum_eq_single k (fun k' _ hk => ?_) (by simp),
    Finset.sum_eq_single_of_mem l (by simpa using hkl) fun l' _ hl => ?_]
  · rw [(hv l').2 b fun h => by have := hT.disjoint l' l hl; omega, mul_zero]
  · refine Finset.sum_eq_zero fun l' _ => ?_
    rw [hT.eq_zero k' a fun h => by have := hT.disjoint k' k hk; omega, zero_mul, zero_mul]

/-- **The matrix of leading components.** If the augmentation of the block of every `k` sends the
tuple `v k` to the class of the idempotent of `Y k`, the matrix `leadingMatrix θ Y w v` induces the
differential of the complex of standard modules. -/
theorem isLeadingMatrix (hidem : ∀ k a, leftIdem T a * w k a = w k a)
    (hvw : ∀ k, ∑ a, v k a * w k a - idemMorph θ (Y k) ∈ standardIdeal θ (Y k)) :
    IsLeadingMatrix T rank Y lo hi w (leadingMatrix θ Y w v) where
  exists_mem a b h := by
    obtain ⟨k, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨l, hl, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hb := by_contra fun h' => right_ne_zero_of_mul h ((hv l).2 b h')
    exact ⟨k, l, (Finset.mem_filter.1 hl).2, by_contra fun h' =>
      left_ne_zero_of_mul (left_ne_zero_of_mul h) (hT.eq_zero k a h'), hb,
      by_contra fun h' => right_ne_zero_of_mul h ((hv l).1.2 b h')⟩
  idem_mul a b := by
    simp only [leadingMatrix, Finset.mul_sum, ← mul_assoc, hidem]
  mul_idem a b := by
    simp only [leadingMatrix, Finset.sum_mul, mul_assoc, (hv _).1.1 b]
  inducesMoves k l hkl a ha ha' hd := by
    have h : ∑ b, leadingMatrix θ Y w v a b * w l b =
        w k a * moveElt θ (Y k) (Y l) * ∑ b, v l b * w l b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : lo l ≤ rank b ∧ rank b < hi l
      · rw [hT.leadingMatrix_apply hv hkl ⟨ha, ha'⟩ hb, mul_assoc]
      · rw [hT.eq_zero l b fun h => hb h.1, mul_zero, mul_zero, mul_zero]
    have h' : w k a * moveElt θ (Y k) (Y l) * idemMorph θ (Y l) =
        w k a * moveElt θ (Y k) (Y l) := by
      rw [mul_assoc, mul_idemMorph_of_mem _ (moveElt_mem_klrwHom θ _ _)]
    rw [h]
    nth_rw 2 [← h']
    rw [← mul_sub]
    exact Ideal.mul_mem_left _ _ (hvw l)

end IsAugmentedDecomposition

end Explicit

/-! ## The construction -/

section Existence

variable [DecidableRel Γ.Adj] {lo hi : BlockRep P → ℕ} {w : BlockRep P → T.ι → KLRWAlg θ P}
variable {F : T.ι → T.ι → KLRWAlg θ P} {y : T.ι → KLRWAlg θ P} {n m : ℕ}

variable (hw : P.weight = 0)
variable (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

namespace IsAugmentedDecomposition

variable (hT : IsAugmentedDecomposition T rank (fun i : BlockRep P => i.1) lo hi w)
include hT

/-- If there are no components between different blocks, there are none between the blocks of degree
less than `n` and the other blocks. -/
lemma leftComponent_eq_zero_of_blockStart_le
    (h0 : ∀ i j, i ≠ j → ∀ a b, lo i ≤ rank a → rank a < hi i → lo j ≤ rank b → rank b < hi j →
      leftComponent T a b = 0) {a b : T.ι} (ha : blockStart hi n ≤ rank a)
    (hb : rank b < blockStart hi n) : leftComponent T a b = 0 := by
  obtain ⟨i, hi⟩ := hT.exists_mem a
  obtain ⟨j, hj⟩ := hT.exists_mem b
  refine h0 i j (fun h => hb.not_ge ?_) a b hi.1 hi.2 hj.1 hj.2
  exact (hT.blockStart_le_rank_iff hj.1 hj.2).2 (h ▸ (hT.blockStart_le_rank_iff hi.1 hi.2).1 ha)

/-- If the summands `a` and `b` are in blocks of the same degree, it is impossible that the block of
`a` has a degree greater than `k` and the block of `b` has the degree `k`. -/
lemma not_blockStart_le_of_lastBlockLength_eq {i j : BlockRep P} {a b : T.ι}
    (hij : i.1.lastBlockLength = j.1.lastBlockLength) (ha : lo i ≤ rank a) (ha' : rank a < hi i)
    (hb : lo j ≤ rank b) (hb' : rank b < hi j) (k : ℕ) :
    ¬(blockStart hi (k + 1) ≤ rank a ∧ blockStart hi k ≤ rank b ∧
      rank b < blockStart hi (k + 1)) := fun h => h.2.2.not_ge <|
  (hT.blockStart_le_rank_iff hb hb').2 (hij ▸ (hT.blockStart_le_rank_iff ha ha').1 h.1)

variable [LinearOrder V]

section Step

variable (hF : IsLeadingMatrix T rank (fun i : BlockRep P => i.1) lo hi w F)
include hF

/-- The part of a leading matrix with columns in the blocks of degree `n` consists of components of
lowest degree from the blocks of degree at least `n + 1` to those of degree `n`. -/
lemma isLowestComponentMatrix (hm : n + 2 ≤ m) :
    IsLowestComponentMatrix T rank (blockStart hi n) (blockStart hi (n + 1)) (blockStart hi m) n
      fun a => rankProj rank (blockStart hi n) (blockStart hi (n + 1)) (F a) where
  apply_eq_zero a b h := by
    rw [rankProj_apply]
    refine ite_eq_right_iff.2 fun hb => by_contra fun h' => h ?_
    obtain ⟨i, j, hij, ⟨ha, hd⟩, hb', hd'⟩ := hF.exists_mem a b h'
    have h₁ := (hT.blockStart_le_rank_iff hb'.1 hb'.2).1 hb.1
    have h₂ := mt (hT.blockStart_le_rank_iff hb'.1 hb'.2).2 hb.2.not_ge
    have h₃ := (hT.blockStart_le_rank_iff (n := n + 1) ha.1 ha.2).2 (by omega)
    exact ⟨⟨h₃, ha.2.trans_le (le_blockStart hi (by omega)), by omega⟩, hb.1, hb.2, by omega⟩
  idem_mul a b := by rw [rankProj_apply, mul_ite, hF.idem_mul, mul_zero]
  mul_idem a b := by rw [rankProj_apply, ite_mul, hF.mul_idem, zero_mul]

/-- The product with the part of a leading matrix with columns in the blocks of degree `n` induces
the differential of the complex of standard modules on the classes. -/
lemma augmentedClasses_linearCombination_rankProj
    (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) m (n + 1)) :
    augmentedClasses w (Fintype.linearCombination (KLRWAlg θ P)
        (fun a => rankProj rank (blockStart hi n) (blockStart hi (n + 1)) (F a)) y) =
      standardDifferential θ hw ht hu (augmentedClasses w y) := by
  have hM := hT.isLowestComponentMatrix hF (le_refl (n + 2))
  refine hT.augmentedClasses_eq_standardDifferential hw ht hu hF.inducesMoves hy
    (linearCombination_mem fun a _ => ⟨hM.mul_idem a, fun b hb =>
      hM.apply_eq_zero a b (by tauto)⟩) fun j hj => ?_
  have h : Fintype.linearCombination (KLRWAlg θ P)
      (fun a => rankProj rank (blockStart hi n) (blockStart hi (n + 1)) (F a)) y =
        rankProj rank (blockStart hi n) (blockStart hi (n + 1))
          (Fintype.linearCombination (KLRWAlg θ P) F y) := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul]
  rw [h, hT.sum_rankProj_mul (hT.blockStart_le hj.ge) (le_blockStart hi (by omega))]
  simp only [linearCombination_apply_apply]

/-- **One step of the construction.** Suppose that the blocks of degree at least `n + 1` are a
resolution, and that `T` has no components between the blocks of degree less than `m` and the other
blocks, for `m ≤ n + 1`. Then there are components from the blocks of degree at least `n + 1` to the
blocks of degree `n`, with the prescribed part of lowest degree, for which the blocks of degree at
least `n` are a resolution. -/
lemma exists_isLeftDifferential_succ
    (h0 : ∀ m ≤ n + 1, ∀ a b, blockStart hi m ≤ rank a → rank b < blockStart hi m →
      leftComponent T a b = 0) (hm : n + 2 ≤ m) (hall : ∀ a, rank a < blockStart hi m)
    (hres : IsResolutionOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1)
      (((standardDegreePart θ P (n + 2)).map (standardDifferential θ hw ht hu)).comap
        (augmentedClasses w))) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, ¬(blockStart hi (n + 1) ≤ rank a ∧ blockStart hi n ≤ rank b ∧
        rank b < blockStart hi (n + 1)) → c a b = leftComponent T a b) ∧
      (∀ a b, blockStart hi (n + 1) ≤ rank a → T.deg a = n + 1 → blockStart hi n ≤ rank b →
        rank b < blockStart hi (n + 1) → c a b = F a b) ∧
      IsTriangular (KLRW.withLeftComponents T c hc) rank ∧
      IsResolutionOn (KLRW.withLeftComponents T c hc) rank (blockStart hi n) (blockStart hi m) n
        (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
          (augmentedClasses w)) := by
  have hg {y m} := hT.augmentedClasses_linearCombination_rankProj hw ht hu hF (y := y) (m := m)
    (n := n)
  have hiff {y} (hy : y ∈ leftModuleOn T rank (blockStart hi (n + 1)) (blockStart hi m) (n + 1)) :=
    hT.standardDifferential_augmentedClasses_eq_zero_iff hw ht hu hy.1
  obtain ⟨c, hc, hcT, hcm, hT', hres'⟩ := exists_isResolutionOn_cone hT.isTriangular
    (blockStart_mono hi n.le_succ) (blockStart_mono hi (by omega))
    (fun _ _ => hT.isTriangular.leftComponent_eq_zero_of_not_iff hall (h0 n n.le_succ))
    (fun a b h _ _ h' => h0 (n + 1) le_rfl a b h h') (hT.isResolutionOn_level n) hres
    (hT.isLowestComponentMatrix hF hm)
    (fun y hy h => (hg hy).trans ((hiff hy).2 h)) fun y hy h => (hiff hy).1 ((hg hy).symm.trans h)
  refine ⟨c, hc, fun a b h => hcT a b (by tauto), fun a b h₁ hd h₂ h₃ => ?_, hT', ?_⟩
  · rw [hcm a b h₁ (hall a) hd h₂ h₃, rankProj_apply_of_mem _ ⟨h₂, h₃⟩]
  · rwa [hT.ker_augmentedClasses_sup_map_eq hw ht hu hm fun y hy => hg hy] at hres'

end Step

variable (hF : IsLeadingMatrix T rank (fun i : BlockRep P => i.1) lo hi w F)
  (h0 : ∀ i j, i ≠ j → ∀ a b, lo i ≤ rank a → rank a < hi i → lo j ≤ rank b → rank b < hi j →
    leftComponent T a b = 0)
include hF h0

/-- **The components between the blocks of degree at least `n`.** There is a differential with the
prescribed components of lowest degree between the blocks of degree at least `n`, for which these
blocks are a resolution. It agrees with the differential of `T` except for the components from the
blocks of degree greater than `k` to the blocks of degree `k`, for `k ≥ n`. -/
theorem exists_isResolutionOn_withLeftComponents (hn : n ≤ BasisSpan.height P.blackStrands + 1) :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ a b, (∀ k, n ≤ k → ¬(blockStart hi (k + 1) ≤ rank a ∧ blockStart hi k ≤ rank b ∧
        rank b < blockStart hi (k + 1))) → c a b = leftComponent T a b) ∧
      (∀ k, n ≤ k → ∀ a b, blockStart hi (k + 1) ≤ rank a → T.deg a = k + 1 →
        blockStart hi k ≤ rank b → rank b < blockStart hi (k + 1) → c a b = F a b) ∧
      IsTriangular (KLRW.withLeftComponents T c hc) rank ∧
      IsResolutionOn (KLRW.withLeftComponents T c hc) rank (blockStart hi n)
        (blockStart hi (BasisSpan.height P.blackStrands + 2)) n
        (((standardDegreePart θ P (n + 1)).map (standardDifferential θ hw ht hu)).comap
          (augmentedClasses w)) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    have htri : IsTriangular (KLRW.withLeftComponents T _ (isLeftDifferential_leftComponent T))
        rank := fun a b h => (leftComponent_withLeftComponents (T := T) _ a b).trans
      (hT.isTriangular a b h)
    exact ⟨_, _, fun _ _ _ => rfl, fun k hk a b h => absurd h (hT.rank_lt (by omega) a).not_ge,
      htri, (hT.withLeftComponents _ (fun _ _ _ _ _ _ _ _ _ => rfl)
        htri).isResolutionOn_of_height_lt hw ht hu (Nat.lt_succ_self _)⟩
  | of_succ n hn ih =>
    obtain ⟨c, hc, hcT, hcm, hT', hres⟩ := ih
    obtain ⟨c', hc', hcT', hcm', hT'', hres'⟩ := (hT.withLeftComponents hc
      (fun i j hij a b h₁ h₂ h₃ h₄ => hcT a b fun k _ =>
        hT.not_blockStart_le_of_lastBlockLength_eq hij h₁ h₂ h₃ h₄ k)
      hT').exists_isLeftDifferential_succ hw ht hu (hF.withLeftComponents hc)
        (fun m hm a b ha hb => (leftComponent_withLeftComponents hc a b).trans <|
          (hcT a b fun k hk h => (h.2.1.trans_lt hb).not_ge (blockStart_mono hi (by omega))).trans
            (hT.leftComponent_eq_zero_of_blockStart_le h0 ha hb))
        (by omega : n + 2 ≤ _) (hT.rank_lt (by omega)) hres
    refine ⟨c', .of_withLeftComponents hc hc', fun a b h => ?_, fun k hk a b h₁ hd h₂ h₃ => ?_,
      hT'', hres'⟩
    · rw [hcT' a b (h n le_rfl), leftComponent_withLeftComponents,
        hcT a b fun k hk => h k (by omega)]
    · obtain rfl | hk := eq_or_lt_of_le hk
      · exact hcm' a b h₁ hd h₂ h₃
      · rw [hcT' a b fun h => h.2.2.not_ge ((blockStart_mono hi hk).trans h₂),
          leftComponent_withLeftComponents, hcm k hk a b h₁ hd h₂ h₃]

include hw ht hu in
/-- **The components between the blocks exist.** Let `P` have two red strands and weight zero, and
let the parameters `t` and `u` be units. Suppose that `T` is divided into resolutions of the
standard modules with general augmentations, and that it has no components between different blocks.
Let `F` be a matrix of leading components. Then there is a triangular differential that agrees with
the one of `T` between blocks of the same degree, in particular inside every block, and that has the
components `F` of lowest degree between blocks whose degrees differ by one. By
`KLRW.IsAugmentedCone.projectiveResolution`, it gives a projective resolution of the cup modules. -/
theorem exists_isLeftDifferential_of_isLeadingMatrix :
    ∃ (c : T.ι → T.ι → KLRWAlg θ P) (hc : IsLeftDifferential T c),
      (∀ i j : BlockRep P, i.1.lastBlockLength = j.1.lastBlockLength → ∀ a b, lo i ≤ rank a →
        rank a < hi i → lo j ≤ rank b → rank b < hi j → c a b = leftComponent T a b) ∧
      (∀ i j : BlockRep P, i.1.lastBlockLength = j.1.lastBlockLength + 1 → ∀ a b, lo i ≤ rank a →
        rank a < hi i → T.deg a = i.1.lastBlockLength → lo j ≤ rank b → rank b < hi j →
          c a b = F a b) ∧
      IsTriangular (KLRW.withLeftComponents T c hc) rank := by
  obtain ⟨c, hc, hcT, hcm, hT', -⟩ :=
    hT.exists_isResolutionOn_withLeftComponents hw ht hu hF h0 (Nat.zero_le _)
  refine ⟨c, hc, fun i j hij a b h₁ h₂ h₃ h₄ => hcT a b fun k _ =>
    hT.not_blockStart_le_of_lastBlockLength_eq hij h₁ h₂ h₃ h₄ k,
    fun i j hij a b h₁ h₂ hd h₃ h₄ => ?_, hT'⟩
  exact hcm j.1.lastBlockLength (Nat.zero_le _) a b
    ((hT.blockStart_le_rank_iff h₁ h₂).2 hij.ge) (hd.trans hij)
    ((hT.blockStart_le_rank_iff h₃ h₄).2 le_rfl) (h₄.trans_le (le_blockStart hi (by omega)))

end IsAugmentedDecomposition

end Existence

end KLRW
