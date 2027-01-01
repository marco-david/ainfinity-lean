/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.BlockComplex
public import KLRW.FreeStrand.AugmentedBlock
public import KLRW.FreeStrand.CubeBaseChange
public import KLRW.FreeStrand.NamedAugmentedCone

/-! # The resolution of a cup module by a cone over given blocks

Let `P` have two red strands and weight zero, and let the parameters be units. For every named state
`Y k` let `D k` be an augmented block (`KLRW/FreeStrand/AugmentedBlock.lean`) that resolves the
standard module of `Y k`. Let `T` be a complex whose summands are those of the `D k`, with degrees
raised by the length `ℓ k` of the last block of `Y k`, and whose diagonal blocks are the `D k`. If
the components between different blocks lower the length, and those of lowest degree are

  `augmentation · moveElt · lift`, up to boundaries,

then `T` is a projective resolution of the cup module of the named state of length zero. All
conditions on `T` are equations between its entries and those of the blocks. How it was proved that
the `D k` are resolutions does not matter.

In `KLRW/FreeStrand/AugmentedCone.lean` the blocks are intervals for a rank function. Here they are
given by the maps `emb k` of the summands of `D k` to those of `T`, and a rank function is
constructed (`KLRW.exists_rank_of_blocks`), so none has to be given.

## Main definitions

* `KLRW.IsBlockDecomposition T D emb`: the complex `T` has the diagonal blocks `D k`, and its
  components between different blocks lower the length.
* `KLRW.IsBlockCone T D emb`: moreover, `T` has the leading components above.

## Main statements

* `KLRW.sum_comp_eq_zero_of_blocks`: `d ≫ d = 0` only has to be tested between different blocks.
* `KLRW.IsBlockDecomposition.isAugmentedDecomposition`, `KLRW.IsBlockCone.inducesMoves`,
  `KLRW.IsBlockCone.exists_isAugmentedCone`: the conditions of the cone theorem.
* `KLRW.IsBlockCone.exists_projectiveResolution`: **the resolution of the cup module**.
* `KLRW.IsBlockCone.map_baseChange`: base change of a cone over given blocks.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

/-! ## Complexes with blocks -/

/-- If the entries of a differential between different blocks lower the length `len` of the block,
then `d a b ≫ d b c` can only be nonzero if `b` is in the block of `a` and of `c`, or if the block
of `c` has smaller length than that of `a`. -/
private lemma comp_eq_zero_of_blocks {C : Type*} [Category* C] [Preadditive C] {ι κ α : Type*}
    [Preorder α] {X : ι → C} {d : ∀ a b, X a ⟶ X b} {blk : ι → κ} {len : κ → α}
    (hlen : ∀ a b, blk a ≠ blk b → ¬len (blk b) < len (blk a) → d a b = 0) {a b c : ι}
    (hac : ¬len (blk c) < len (blk a)) (hb : ¬(blk a = blk b ∧ blk b = blk c)) :
    d a b ≫ d b c = 0 := by
  by_cases h : blk a ≠ blk b ∧ ¬len (blk b) < len (blk a)
  · rw [hlen a b h.1 h.2, Limits.zero_comp]
  · rw [hlen b c (by grind) (by grind), Limits.comp_zero]

/-- **The square of a differential with blocks.** Let `d` be a matrix of morphisms whose entries
between different blocks lower the length `len` of the block. If the diagonal blocks have square
zero, then `d ≫ d = 0` has to be tested only from a block to the blocks of smaller length. -/
theorem sum_comp_eq_zero_of_blocks {C : Type*} [Category* C] [Preadditive C] {ι κ α : Type*}
    [Fintype ι] [DecidableEq κ] [Preorder α] (X : ι → C) (d : ∀ a b, X a ⟶ X b) (blk : ι → κ)
    (len : κ → α) (hlen : ∀ a b, blk a ≠ blk b → ¬len (blk b) < len (blk a) → d a b = 0)
    (hdiag : ∀ a c, blk a = blk c → ∑ b with blk b = blk a, d a b ≫ d b c = 0)
    (hoff : ∀ a c, len (blk c) < len (blk a) → ∑ b, d a b ≫ d b c = 0) (a c : ι) :
    ∑ b, d a b ≫ d b c = 0 := by
  by_cases hac : len (blk c) < len (blk a)
  · exact hoff a c hac
  · by_cases h : blk a = blk c
    · rw [← hdiag a c h, Finset.sum_filter_of_ne]
      exact fun b _ hb => (not_not.1 fun hb' => hb (comp_eq_zero_of_blocks hlen hac hb')).1.symm
    · exact Finset.sum_eq_zero fun b _ =>
        comp_eq_zero_of_blocks hlen hac fun hb => h (hb.1.trans hb.2)

/-- The quotient of a number in terms of its digits. -/
private lemma mul_add_div_of_lt {i d n : ℕ} (h : d < n) : (i * n + d) / n = i := by
  rw [mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, add_zero]

/-- Finitely many names with lengths can be numbered such that larger lengths have larger
numbers. -/
lemma exists_injective_and_forall_lt {κ : Type*} [Finite κ] (len : κ → ℕ) :
    ∃ num : κ → ℕ, Function.Injective num ∧ ∀ k l, len k < len l → num k < num l := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨fun k => len k * n + e k, fun k l h => e.injective (Fin.ext ?_),
    fun k l h => not_le.1 fun h' => h.not_ge ?_⟩
  · simpa [Nat.mod_eq_of_lt] using congrArg (· % n) h
  · simpa only [mul_add_div_of_lt (e _).2] using Nat.div_le_div_right (c := n) h'

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}

/-- **A rank function for a complex with blocks.** Let the summands of `T` be divided into finitely
many blocks with lengths, such that the components between different blocks lower the length. Then
there is a rank function for which the differential is triangular and the blocks are disjoint
intervals, ordered by the lengths. -/
theorem exists_rank_of_blocks {numRed : ℕ} {P : KLRWStructure Γ numRed}
    {T : IdempotentSumComplex (KLRWCat θ P)} {κ : Type*} [Finite κ] {blk : T.ι → κ} {len : κ → ℕ}
    (h : ∀ a b, blk a ≠ blk b → len (blk a) ≤ len (blk b) → leftComponent T a b = 0) :
    ∃ (rank : T.ι → ℕ) (lo hi : κ → ℕ), IsTriangular T rank ∧
      (∀ k a, (lo k ≤ rank a ∧ rank a < hi k) ↔ blk a = k) ∧
      (∀ k l, k ≠ l → hi k ≤ lo l ∨ hi l ≤ lo k) ∧ ∀ k l, len k < len l → hi k ≤ lo l := by
  obtain ⟨num, hinj, hnum⟩ := exists_injective_and_forall_lt len
  obtain ⟨n, hn⟩ := Finite.exists_le T.deg
  refine ⟨fun a => num (blk a) * (n + 1) + T.deg a, fun k => num k * (n + 1),
    fun k => (num k + 1) * (n + 1), fun a b h' => ?_, fun k a => ?_,
    fun k l hkl => (hinj.ne hkl).lt_or_gt.imp (Nat.mul_le_mul_right _) (Nat.mul_le_mul_right _),
    fun k l hkl => Nat.mul_le_mul_right _ (hnum k l hkl)⟩
  · beta_reduce at h'
    by_cases hab : blk a = blk b
    · exact leftComponent_eq_zero T (by rw [hab] at h'; omega)
    · refine h a b hab (not_lt.1 fun hlt => (hnum _ _ hlt).not_ge ?_)
      simpa only [mul_add_div_of_lt (Nat.lt_succ_of_le (hn _))] using
        Nat.div_le_div_right (c := n + 1) h'
  · rw [← Nat.le_div_iff_mul_le n.succ_pos, ← Nat.div_lt_iff_lt_mul n.succ_pos,
      mul_add_div_of_lt (Nat.lt_succ_of_le (hn a)), ← hinj.eq_iff]
    omega

/-! ## The conditions -/

variable {P : KLRWStructure Γ 2} {κ : Type*}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {D : κ → AugmentedBlock θ P}
variable {emb : ∀ k, (D k).complex.ι → T.ι}

/-- The complex `T` is divided into the augmented blocks `D k`: its summands are those of the `D k`,
by the maps `emb k`, with the degrees raised by the length of the last block of the state of `D k`;
its diagonal blocks are the complexes of the `D k`; and its components between different blocks
lower the length. -/
structure IsBlockDecomposition (T : IdempotentSumComplex (KLRWCat θ P)) (D : κ → AugmentedBlock θ P)
    (emb : ∀ k, (D k).complex.ι → T.ι) : Prop where
  /-- The summands of `T` are the summands of the blocks. -/
  bijective : Function.Bijective fun p : Σ k, (D k).complex.ι => emb p.1 p.2
  /-- The degrees of the block of `k` are raised by the length of the state. -/
  deg_emb : ∀ k i, T.deg (emb k i) = (D k).state.lastBlockLength + (D k).complex.deg i
  /-- The idempotents are those of the blocks. -/
  leftIdem_emb : ∀ k i, leftIdem T (emb k i) = leftIdem (D k).complex i
  /-- The components inside of a block are those of the block. -/
  leftComponent_emb : ∀ k i j, leftComponent T (emb k i) (emb k j) = leftComponent (D k).complex i j
  /-- The components between different blocks lower the length of the state. -/
  leftComponent_emb_eq_zero : ∀ k l, k ≠ l →
    (D k).state.lastBlockLength ≤ (D l).state.lastBlockLength →
      ∀ i j, leftComponent T (emb k i) (emb l j) = 0

/-- The complex `T` is a cone over the augmented blocks `D k`: it is divided into these blocks
(`KLRW.IsBlockDecomposition`), and its components of lowest degree between two blocks induce the
maps `KLRW.moveElt` between the standard modules. It is not part of this definition that the `D k`
are resolutions. All conditions are equations, so they survive base change. -/
structure IsBlockCone [LinearOrder V] (T : IdempotentSumComplex (KLRWCat θ P))
    (D : κ → AugmentedBlock θ P) (emb : ∀ k, (D k).complex.ι → T.ι) : Prop
    extends IsBlockDecomposition T D emb where
  /-- The components of lowest degree are `augmentation · moveElt · lift`, up to the boundary of a
  tuple `w`. This is an equation of rows, one for every summand `i` of degree zero. -/
  exists_leftComponent_emb_eq : ∀ k l,
    (D k).state.lastBlockLength = (D l).state.lastBlockLength + 1 →
      ∀ i, (D k).complex.deg i = 0 → ∃ w : (D l).complex.ι → KLRWAlg θ P,
        ∀ j, (D l).complex.deg j = 0 → leftComponent T (emb k i) (emb l j) =
          (D k).augmentation i * moveElt θ (D k).state (D l).state * (D l).lift j +
            ∑ j', w j' * leftComponent (D l).complex j' j

namespace IsBlockDecomposition

variable (hT : IsBlockDecomposition T D emb)
include hT

lemma injective (k : κ) : Function.Injective (emb k) :=
  hT.bijective.1.comp sigma_mk_injective

/-- The augmentation of `D k`, extended by zero, has values in `A e_Y` for the state `Y` of
`D k`. -/
lemma extend_augmentation_mul_idemMorph (k : κ) (a : T.ι) :
    Function.extend (emb k) (D k).augmentation 0 a * idemMorph θ (D k).state =
      Function.extend (emb k) (D k).augmentation 0 a := by
  by_cases h : ∃ i, emb k i = a
  · obtain ⟨i, rfl⟩ := h
    rw [(hT.injective k).extend_apply, (D k).augmentation_mul_idemMorph]
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, zero_mul]

/-- If the augmentation of `D k` absorbs the idempotents of the summands, so does its extension by
zero. -/
lemma leftIdem_mul_extend_augmentation {k : κ}
    (h : ∀ i, leftIdem (D k).complex i * (D k).augmentation i = (D k).augmentation i) (a : T.ι) :
    leftIdem T a * Function.extend (emb k) (D k).augmentation 0 a =
      Function.extend (emb k) (D k).augmentation 0 a := by
  by_cases h' : ∃ i, emb k i = a
  · obtain ⟨i, rfl⟩ := h'
    rw [(hT.injective k).extend_apply, hT.leftIdem_emb, h]
  · rw [Function.extend_apply' _ _ _ h', Pi.zero_apply, mul_zero]

/-- The augmentation of `D k` maps its lift to the class of the idempotent, also if both are
extended by zero. -/
lemma sum_extend_lift_sub_mem {k : κ} (hD : (D k).IsResolution) :
    ∑ a, Function.extend (emb k) (D k).lift 0 a * Function.extend (emb k) (D k).augmentation 0 a -
      idemMorph θ (D k).state ∈ (D k).ideal := by
  simp only [sum_mul_extend (hT.injective k), (hT.injective k).extend_apply]
  exact hD.sum_sub_mem

/-! ## The conditions of the cone theorem -/

section

variable {rank : T.ι → ℕ} {lo hi : κ → ℕ}
variable (hmem : ∀ k a, (lo k ≤ rank a ∧ rank a < hi k) ↔ a ∈ Set.range (emb k))
include hmem

/-- The block of `k` in `T` is a resolution, if `D k` is. -/
lemma isResolutionOn {k : κ} (hD : (D k).IsResolution) :
    IsResolutionOn T rank (lo k) (hi k) (D k).state.lastBlockLength
      (Submodule.comap (Fintype.linearCombination (KLRWAlg θ P)
        (Function.extend (emb k) (D k).augmentation 0)) (D k).ideal) := by
  refine (isResolutionOn_of_injective (hT.injective k) (hmem k) (hT.deg_emb k) (hT.leftIdem_emb k)
    (hT.leftComponent_emb k) (hD.isResolutionOn (hi := 1) fun _ => one_pos)
      fun _ => one_pos).congr fun x _ => ?_
  simp only [Submodule.mem_comap, Fintype.linearCombination_apply, smul_eq_mul,
    sum_mul_extend (hT.injective k), LinearMap.funLeft_apply]

/-- The lift of `D k` is a tuple of the block of `k` in `T`. -/
lemma extend_lift_mem (k : κ) : Function.extend (emb k) (D k).lift 0 ∈
    leftModuleOn T rank (lo k) (hi k) (D k).state.lastBlockLength := by
  refine ⟨⟨fun a => ?_, fun a ha => ?_⟩, fun a ha =>
    Function.extend_apply' _ _ _ (mt (hmem k a).2 ha)⟩ <;> by_cases h : a ∈ Set.range (emb k)
  · obtain ⟨i, rfl⟩ := h
    rw [(hT.injective k).extend_apply, hT.leftIdem_emb, (D k).lift_mem.1]
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, zero_mul]
  · obtain ⟨i, rfl⟩ := h
    rw [(hT.injective k).extend_apply, (D k).lift_mem.2 i fun h => ha (by rw [hT.deg_emb, h]; rfl)]
  · exact Function.extend_apply' _ _ _ h

variable [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
include hr ht hu

/-- **The conditions of the cone theorem, without the leading components.** Let `T` be divided into
augmented blocks that are resolutions of standard modules, and let `rank` be a function for which
the blocks are intervals, as in `KLRW.exists_rank_of_blocks`. Then `T` is divided into resolutions
with augmentations. The augmentation of the block of `k` is that of `D k`, extended by zero. -/
theorem isAugmentedDecomposition (hY : ∀ k, (D k).state.IsBlockMinuscule)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    (htri : IsTriangular T rank) (hdisj : ∀ k l, k ≠ l → hi k ≤ lo l ∨ hi l ≤ lo k)
    (hle : ∀ k l, (D k).state.lastBlockLength < (D l).state.lastBlockLength → hi k ≤ lo l) :
    IsAugmentedDecomposition T rank (fun k => (D k).state) lo hi
      fun k => Function.extend (emb k) (D k).augmentation 0 where
  exists_mem a := by
    obtain ⟨⟨k, i⟩, rfl⟩ := hT.bijective.2 a
    exact ⟨k, (hmem k _).2 ⟨i, rfl⟩⟩
  disjoint := hdisj
  hi_le_lo := hle
  isTriangular := htri
  leftComponent_eq_zero k l hkl h a b ha ha' hb hb' := by
    obtain ⟨i, rfl⟩ := (hmem k a).1 ⟨ha, ha'⟩
    obtain ⟨j, rfl⟩ := (hmem l b).1 ⟨hb, hb'⟩
    exact hT.leftComponent_emb_eq_zero k l hkl h.le i j
  mul_idemMorph := hT.extend_augmentation_mul_idemMorph
  eq_zero k a h := by
    by_cases ha : a ∈ Set.range (emb k)
    · obtain ⟨i, rfl⟩ := ha
      rw [(hT.injective k).extend_apply, (D k).augmentation_eq_zero i fun hi =>
        h ⟨(hmem k _).2 ⟨i, rfl⟩, by rw [hT.deg_emb, hi, add_zero]⟩]
    · exact Function.extend_apply' _ _ _ ha
  isResolutionOn_block k :=
    AugmentedBlock.ideal_eq_standardIdeal hr ht hu (hY k) (hB k) ▸ hT.isResolutionOn hmem (hD k)
  exists_sub_mem k := ⟨_, hT.extend_lift_mem hmem k,
    AugmentedBlock.ideal_eq_standardIdeal hr ht hu (hY k) (hB k) ▸
      hT.sum_extend_lift_sub_mem (hD k)⟩

end

/-- The blocks as the fibres of a map. -/
lemma exists_eq_iff_mem_range :
    ∃ blk : T.ι → κ, ∀ k a, blk a = k ↔ a ∈ Set.range (emb k) := by
  refine ⟨fun a => ((Equiv.ofBijective _ hT.bijective).symm a).1, fun k a => ?_⟩
  obtain ⟨⟨l, i⟩, rfl⟩ := (Equiv.ofBijective _ hT.bijective).surjective a
  simp only [Equiv.symm_apply_apply]
  exact ⟨fun h => h ▸ ⟨i, rfl⟩, fun ⟨j, hj⟩ =>
    (congrArg Sigma.fst (hT.bijective.1 (a₁ := ⟨k, j⟩) (a₂ := ⟨l, i⟩) hj)).symm⟩

variable [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
include hr ht hu

/-- **A complex that is divided into augmented blocks that are resolutions of standard modules**
satisfies the conditions of the cone theorem, without the leading components, for a suitable rank
function. -/
theorem exists_isAugmentedDecomposition [Finite κ] (hY : ∀ k, (D k).state.IsBlockMinuscule)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution) :
    ∃ (rank : T.ι → ℕ) (lo hi : κ → ℕ),
      (∀ k a, (lo k ≤ rank a ∧ rank a < hi k) ↔ a ∈ Set.range (emb k)) ∧
      IsAugmentedDecomposition T rank (fun k => (D k).state) lo hi
        fun k => Function.extend (emb k) (D k).augmentation 0 := by
  obtain ⟨blk, hblk⟩ := hT.exists_eq_iff_mem_range
  obtain ⟨rank, lo, hi, htri, hmem, hdisj, hle⟩ := exists_rank_of_blocks (T := T) (blk := blk)
    (len := fun k => (D k).state.lastBlockLength) fun a b hab h => by
      obtain ⟨i, hi⟩ := (hblk _ a).1 rfl
      obtain ⟨j, hj⟩ := (hblk _ b).1 rfl
      simpa only [hi, hj] using hT.leftComponent_emb_eq_zero _ _ hab h i j
  have hmem k a := (hmem k a).trans (hblk k a)
  exact ⟨rank, lo, hi, hmem, hT.isAugmentedDecomposition hmem hr ht hu hY hB hD htri hdisj hle⟩

end IsBlockDecomposition

namespace IsBlockCone

variable [LinearOrder V] (hT : IsBlockCone T D emb) [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
include hT hr ht hu

/-- **The leading components of a cone over augmented blocks** induce the differential of the
complex of standard modules. -/
theorem inducesMoves {rank : T.ι → ℕ} {lo hi : κ → ℕ}
    (hmem : ∀ k a, (lo k ≤ rank a ∧ rank a < hi k) ↔ a ∈ Set.range (emb k))
    (hY : ∀ k, (D k).state.IsBlockMinuscule)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution) :
    InducesMoves T rank (fun k => (D k).state) lo hi
      (fun k => Function.extend (emb k) (D k).augmentation 0) (leftComponent T) :=
  fun k l hkl a ha ha' hd => by
    beta_reduce at hkl hd ⊢
    obtain ⟨i, rfl⟩ := (hmem k a).1 ⟨ha, ha'⟩
    obtain ⟨w, hw⟩ := hT.exists_leftComponent_emb_eq k l hkl i (by rw [hT.deg_emb] at hd; omega)
    rw [sum_mul_extend (hT.injective l), (hT.injective k).extend_apply,
      ← AugmentedBlock.ideal_eq_standardIdeal hr ht hu (hY l) (hB l)]
    exact (hD l).sum_mul_sub_mem
      (by rw [mul_assoc, mul_idemMorph_of_mem _ (moveElt_mem_klrwHom θ _ _)]) hw

/-- **A cone over augmented blocks that are resolutions of standard modules** satisfies the
conditions of the cone theorem, for a suitable rank function. -/
theorem exists_isAugmentedCone [Finite κ] (hY : ∀ k, (D k).state.IsBlockMinuscule)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution) :
    ∃ (rank : T.ι → ℕ) (lo hi : κ → ℕ), IsAugmentedCone T rank (fun k => (D k).state) lo hi
      fun k => Function.extend (emb k) (D k).augmentation 0 := by
  obtain ⟨rank, lo, hi, hmem, h⟩ := hT.exists_isAugmentedDecomposition hr ht hu hY hB hD
  exact ⟨rank, lo, hi, h, hT.inducesMoves hr ht hu hmem hY hB hD⟩

/-- **The projective resolution of a cup module by a cone over given blocks.** Let `P` have two red
strands and weight zero, and let the parameters be units. Let `T` be a cone over the augmented
blocks `D k`, whose states are a named family. If every `D k` is a resolution of the standard module
of its state, and at most the state of `D k₀` has degree zero, then the complex of projective left
modules of `T` is a projective resolution of the cup module of this state. -/
theorem exists_projectiveResolution (hN : IsNamedFamily fun k => (D k).state)
    (hB : ∀ k, (D k).glued = (D k).state.blackCrossings) (hD : ∀ k, (D k).IsResolution)
    (hw : P.weight = 0) {k₀ : κ} (h₀ : ∀ l, (D l).state.lastBlockLength = 0 → l = k₀) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ (D k₀).state) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})),
      R.complex = leftChainComplex T := by
  have := Finite.of_equiv _ hN.repEquiv.symm
  obtain ⟨rank, lo, hi, h⟩ := hT.exists_isAugmentedCone hr ht hu hN.isBlockMinuscule hB hD
  exact ⟨h.projectiveResolution hN hw hr ht hu h₀, rfl⟩

omit hr ht hu [DecidableRel Γ.Adj] in
/-- **Base change of a cone over augmented blocks.** -/
theorem map_baseChange {S' : Type*} [CommRing S'] (φ : S →+* S') :
    IsBlockCone (T.map (KLRWCat.baseChange φ θ)) (fun k => (D k).baseChange φ) emb where
  bijective := hT.bijective
  deg_emb := hT.deg_emb
  leftIdem_emb k i := by
    rw [leftIdem_map_baseChange, leftIdem_map_baseChange, hT.leftIdem_emb]
  leftComponent_emb k i j := by
    rw [leftComponent_map_baseChange, leftComponent_map_baseChange, hT.leftComponent_emb]
  leftComponent_emb_eq_zero k l hkl h i j := (leftComponent_map_baseChange φ T _ _).trans
    (by rw [hT.leftComponent_emb_eq_zero k l hkl h i j, map_zero])
  exists_leftComponent_emb_eq k l hkl i hi := by
    obtain ⟨w, hw⟩ := hT.exists_leftComponent_emb_eq k l hkl i hi
    refine ⟨fun j => KLRWAlg.baseChange φ θ (w j), fun j hj => ?_⟩
    rw [leftComponent_map_baseChange, hw j hj]
    simp only [map_add, map_sum, map_mul, leftComponent_map_baseChange, baseChange_moveElt]

end IsBlockCone

end KLRW
