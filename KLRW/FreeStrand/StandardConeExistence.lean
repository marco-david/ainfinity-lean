/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ConeExtension
public import KLRW.FreeStrand.StandardConeSoundness

/-! # The iterated cone of resolutions of the standard modules exists

Let `P` have two red strands and weight zero, and let the parameters be units. Let `T` be a complex
whose summands are divided into blocks that are resolutions of the standard modules, without
components between different blocks. This file constructs components between the blocks for which
the complex is an iterated cone along the complex of standard modules (`KLRW.IsStandardCone`).

## Main definitions

* `KLRW.moveMatrix T v n`: the matrix of the components of lowest degree from the blocks of degree
  `n + 1` to the blocks of degree `n`, with the entries `KLRW.moveElt`.

## Main statements

* `KLRW.IsStandardDecomposition.exists_isLeftDifferential_succ`: one step of the construction.
* `KLRW.IsStandardDecomposition.exists_isStandardCone`: the components between the blocks exist.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}
variable [LinearOrder V] {P : KLRWStructure Γ 2} {T : IdempotentSumComplex (KLRWCat θ P)}
variable {rank : T.ι → ℕ} {lo hi : BlockRep P → ℕ} {v : BlockRep P → T.ι} {n : ℕ}
variable {y : T.ι → KLRWAlg θ P}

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
  exact hD.standardClasses_eq_standardDifferential_of_sum hw ht hu hy (linearCombination_mem
    fun a _ => ⟨hM.mul_idem a, fun b hb => hM.apply_eq_zero a b (by tauto)⟩) hdeg
    (fun _ _ => hD.moveMatrix_apply) fun j _ => linearCombination_apply_apply _ _ _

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
  obtain ⟨c, hc, hcT, hcm, hT', hres'⟩ := exists_isResolutionOn_cone hT
    (blockStart_mono hi n.le_succ) (blockStart_mono hi (by omega))
    (fun _ _ => hT.leftComponent_eq_zero_of_not_iff hall (h0 n n.le_succ))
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

omit [LinearOrder V] in
/-- If the summands `a` and `b` are in blocks of the same degree, it is impossible that the block of
`a` has a degree greater than `k` and the block of `b` has the degree `k`. -/
lemma not_blockStart_le_of_lastBlockLength_eq {i j : BlockRep P} {a b : T.ι}
    (hij : i.1.lastBlockLength = j.1.lastBlockLength) (ha : lo i ≤ rank a) (ha' : rank a < hi i)
    (hb : lo j ≤ rank b) (hb' : rank b < hi j) (k : ℕ) :
    ¬(blockStart hi (k + 1) ≤ rank a ∧ blockStart hi k ≤ rank b ∧
      rank b < blockStart hi (k + 1)) := fun h => h.2.2.not_ge <|
  (hD.blockStart_le_rank_iff hb hb').2 (hij ▸ (hD.blockStart_le_rank_iff ha ha').1 h.1)

omit [LinearOrder V] in
/-- If the blocks of `T` are resolutions and `T` has no components between different blocks of the
same degree, the blocks of degree `n` stay a resolution for a differential that agrees with the one
of `T` on the summands before the blocks of degree `n + 1`. -/
lemma isResolutionOn_level_withLeftComponents {c : T.ι → T.ι → KLRWAlg θ P}
    (hc : IsLeftDifferential T c)
    (hcT : ∀ a b, rank a < blockStart hi (n + 1) → c a b = leftComponent T a b)
    (hres : ∀ i, IsResolutionOn T rank (lo i) (hi i) i.1.lastBlockLength
      (Submodule.comap (LinearMap.proj (v i)) (standardIdeal θ i.1)))
    (h0 : ∀ i j, i ≠ j → i.1.lastBlockLength = j.1.lastBlockLength → ∀ a b, lo i ≤ rank a →
      rank a < hi i → lo j ≤ rank b → rank b < hi j → leftComponent T a b = 0) :
    IsResolutionOn (KLRW.withLeftComponents T c hc) rank (blockStart hi n) (blockStart hi (n + 1)) n
      (LinearMap.ker (standardClasses v)) :=
  (isResolutionOn_withLeftComponents_iff hc fun a b _ ha _ _ => hcT a b ha).2
    (hD.isResolutionOn_level hres h0 n)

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
    have hs := hD.isResolutionOn_level_withLeftComponents hc (n := n)
      (fun a b ha => hcT a b fun k hk h => (blockStart_mono hi (by omega : n + 1 ≤ k + 1)).not_gt
        (h.1.trans_lt ha)) hres fun i j h _ => h0 i j h
    obtain ⟨c', hc', hcT', hcm', hT'', hres''⟩ :=
      (hD.withLeftComponents hc).exists_isLeftDifferential_succ hw hr ht hu hT'
        (fun i => (hres i).le_deg)
        (fun m hm a b ha hb => (leftComponent_withLeftComponents hc a b).trans <|
          (hcT a b fun k hk h => (h.2.1.trans_lt hb).not_ge (blockStart_mono hi (by omega))).trans
            (hD.leftComponent_eq_zero_of_blockStart_le h0 ha hb))
        (by omega : n + 2 ≤ _) (hD.rank_lt (by omega)) hs hres'
    refine ⟨c', .of_withLeftComponents hc hc', fun a b h => ?_, fun i j hj hij => ?_, hT'', hres''⟩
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
  have hsame {i j a b} (hij : i.1.lastBlockLength = j.1.lastBlockLength) (ha : lo i ≤ rank a)
      (ha' : rank a < hi i) (hb : lo j ≤ rank b) (hb' : rank b < hi j) := hcT a b fun k _ =>
    hD.not_blockStart_le_of_lastBlockLength_eq hij ha ha' hb hb' k
  refine ⟨c, hc, fun i _ _ => hsame (i := i) rfl, hD.withLeftComponents hc, hT', fun i => ?_,
    fun i j h hij a b ha ha' hb hb' => ?_, fun i j h => ?_⟩
  · exact (isResolutionOn_withLeftComponents_iff hc fun a b ha ha' hb hb' =>
      hsame (i := i) rfl ha ha' hb hb').2 (hres i)
  · rw [leftComponent_withLeftComponents, hsame hij ha ha' hb hb',
      h0 i j h a b ha ha' hb hb']
  · rw [leftComponent_withLeftComponents, hcm i j (Nat.zero_le _) h]

end IsStandardDecomposition

end Existence

end KLRW
