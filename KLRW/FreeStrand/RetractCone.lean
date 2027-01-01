/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.BlockRetract
public import KLRW.FreeStrand.CubeBaseChange
public import KLRW.FreeStrand.NamedAugmentedCone

/-! # The resolution of a cup module by a cone over retracts

Let `P` have two red strands and weight zero, and let the parameters be units. For every named state
`Y k` let `C k` be a resolution of the standard module of `Y k` that starts with the summand
`A e_{Y k}`, for instance its cube. Let `T` be a triangular complex whose diagonal blocks are
retracts of the complexes `C k`, by matrices `f k` and `g k`. If the leading components of `T`
induce the maps between the standard modules, then `T` is a projective resolution of the cup module
of the named state `Y k₀`, if at most the state `Y k₀` has degree zero. The cone of the cubes is not
used.

The case of interest is that of the minimal versions of the cubes. If moreover no component between
two blocks is an isomorphism of summands, `T` is the minimal resolution of the cup module. This is
not part of the statements. A pair of isomorphic summands in two different blocks cannot be
cancelled inside this set-up, since every block is a retract of its own `C k`.

The augmentation of the block of `k` is the column of `f k` at the first summand of `C k`. The block
can start with a proper summand of `A e_{Y k}`, or with several summands.

## Main definitions

* `KLRW.IsStandardResolution`: a complex is a resolution of a standard module.
* `KLRW.IsRetractCone`: the blocks of `T` are retracts of given complexes `C k`, and the leading
  components are compatible with the maps between the standard modules.
* `KLRW.IsRetractCone.projectiveResolution`: the projective resolution of the cup module by a cone
  over retracts.

## Main statements

* `KLRW.IsRetractCone.isAugmentedCone`: a cone over retracts of resolutions of the standard modules
  satisfies the conditions of the cone (`KLRW.IsAugmentedCone`).
* `KLRW.IsRetractCone.map_baseChange`: base change of a cone over retracts.
-/

@[expose] public section

universe u u'

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type u'} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Resolutions of the standard modules -/

/-- The complex `C` is a resolution of the standard module of `Y`, which starts with the summand
`A e_Y` at the index `v`: this summand has degree zero, the complex is exact in positive degrees,
and a tuple of degree zero is a boundary if and only if its component at `v` is in the ideal of the
standard module. -/
structure IsStandardResolution {numRed : ℕ} {P : KLRWStructure Γ numRed}
    (C : IdempotentSumComplex (KLRWCat θ P)) (Y : KLRWObject P) (v : C.ι) : Prop where
  /-- The summand `v` has degree zero. -/
  deg_eq : C.deg v = 0
  /-- The summand `v` is the module `A e_Y`. -/
  leftIdem_eq : leftIdem C v = idemMorph θ Y
  /-- The complex is exact in positive degrees, and its boundaries of degree zero are the tuples
  whose component at `v` is in the ideal of the standard module. -/
  exists_isResolutionOn : ∃ (rankC : C.ι → ℕ) (hiC : ℕ), (∀ b, rankC b < hiC) ∧
    IsResolutionOn C rankC 0 hiC 0 (Submodule.comap (LinearMap.proj v) (standardIdeal θ Y))

/-! ## Cones over retracts -/

variable [LinearOrder V] {P : KLRWStructure Γ 2} {κ : Type*}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {Y : κ → KLRWObject P} {lo hi : κ → ℕ}

/-- The complex `T` is an iterated cone over retracts of the complexes `C k`. Each `C k` is meant to
be a resolution of the standard module of `Y k` that starts with the summand `v k`
(`KLRW.IsStandardResolution`). That is not part of this definition: all conditions here are
equations, so they survive base change. The block of `k` in `T` is a retract of `C k`, by the
matrices `f k` and `g k`. The two families `h₀` and `h₁` are witnesses of congruences modulo the
ideals of the standard modules. If `C k` is a resolution of the standard module, this ideal contains
the components `leftComponent (C k) c (v k)`:
* the retraction followed by the inclusion is the identity at `v k`, up to boundaries;
* the leading components of `T` induce the maps `KLRW.moveElt` between the standard modules.

Such witnesses always exist if the two congruences hold, since the components at `v k` then generate
the ideal. -/
structure IsRetractCone (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ)
    (Y : κ → KLRWObject P) (lo hi : κ → ℕ) (C : κ → IdempotentSumComplex (KLRWCat θ P))
    (v : ∀ k, (C k).ι) (f : ∀ k, T.ι → (C k).ι → KLRWAlg θ P)
    (g : ∀ k, (C k).ι → T.ι → KLRWAlg θ P) (h₀ : ∀ k, (C k).ι → KLRWAlg θ P)
    (h₁ : ∀ k, T.ι → (C k).ι → KLRWAlg θ P) : Prop where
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
  /-- The block of `k` is a retract of `C k`. -/
  isBlockRetract : ∀ k, IsBlockRetract T (C k) rank (lo k) (hi k) (Y k).lastBlockLength (f k) (g k)
  /-- The retraction followed by the inclusion is the identity at `v k`, up to boundaries. -/
  sum_retraction_mul_inclusion : ∀ k, ∑ a, g k (v k) a * f k a (v k) +
    ∑ c, h₀ k c * leftComponent (C k) c (v k) = idemMorph θ (Y k)
  /-- The leading components are the maps between the standard modules, up to boundaries. -/
  sum_leftComponent_mul_inclusion : ∀ k l, (Y k).lastBlockLength = (Y l).lastBlockLength + 1 →
    ∀ a, lo k ≤ rank a → rank a < hi k → T.deg a = (Y k).lastBlockLength →
      ∑ b, leftComponent T a b * f l b (v l) = f k a (v k) * moveElt θ (Y k) (Y l) +
        ∑ c, h₁ l a c * leftComponent (C l) c (v l)

namespace IsRetractCone

variable {C : κ → IdempotentSumComplex (KLRWCat θ P)} {v : ∀ k, (C k).ι}
variable {f : ∀ k, T.ι → (C k).ι → KLRWAlg θ P} {g : ∀ k, (C k).ι → T.ι → KLRWAlg θ P}
variable {h₀ : ∀ k, (C k).ι → KLRWAlg θ P} {h₁ : ∀ k, T.ι → (C k).ι → KLRWAlg θ P}
variable (hT : IsRetractCone T rank Y lo hi C v f g h₀ h₁)
include hT

section

variable (hC : ∀ k, IsStandardResolution (C k) (Y k) (v k))
include hC

omit [DecidableRel Γ.Adj] [LinearOrder V] hT in
/-- The components of `C k` that end at `v k` lie in the ideal of the standard module. -/
lemma leftComponent_mem (k : κ) (c : (C k).ι) :
    leftComponent (C k) c (v k) ∈ standardIdeal θ (Y k) := by
  classical
  by_cases hc : (C k).deg c = 1
  · obtain ⟨rankC, hiC, hall, h⟩ := (hC k).exists_isResolutionOn
    have hm := hc ▸ single_leftIdem_mem_leftModule (T := C k) c
    have := (h.exists_leftD_eq_iff hall _ (leftD_mem_leftModule (n := 0) hm)).1 ⟨_, hm, rfl⟩
    rwa [leftD_single_leftIdem] at this
  · rw [_root_.KLRW.leftComponent_eq_zero (C k) (by rw [(hC k).deg_eq]; exact hc)]
    exact zero_mem _

omit [DecidableRel Γ.Adj] in
/-- The augmentation of the block of `k` is surjective. -/
lemma exists_sub_mem (k : κ) :
    ∃ x ∈ leftModuleOn T rank (lo k) (hi k) (Y k).lastBlockLength,
      ∑ a, x a * f k a (v k) - idemMorph θ (Y k) ∈ standardIdeal θ (Y k) := by
  classical
  have hm : Pi.single (v k) (idemMorph θ (Y k)) ∈ leftModule (C k) 0 := by
    rw [← (hC k).deg_eq, ← (hC k).leftIdem_eq]
    exact single_leftIdem_mem_leftModule (v k)
  have hs : ∑ c, h₀ k c * leftComponent (C k) c (v k) ∈ standardIdeal θ (Y k) :=
    sum_mem fun c _ => Ideal.mul_mem_left _ _ (leftComponent_mem hC k c)
  have hy := (hT.isBlockRetract k).retraction_mem hm
  rw [Nat.add_zero] at hy
  refine ⟨_, hy, ?_⟩
  simp only [linearCombination_matrix_single, mul_assoc, ← Finset.mul_sum]
  rw [eq_sub_of_add_eq (hT.sum_retraction_mul_inclusion k), mul_sub,
    (isIdempotentElem_idemMorph (Y k)).eq, sub_sub_cancel_left]
  exact neg_mem (Ideal.mul_mem_left _ _ hs)

omit [DecidableRel Γ.Adj] in
/-- **A cone over retracts of resolutions of the standard modules** satisfies the conditions of the
cone theorem. The augmentation of the block of `k` is the column of the inclusion at `v k`. -/
theorem isAugmentedCone : IsAugmentedCone T rank Y lo hi fun k a => f k a (v k) where
  exists_mem := hT.exists_mem
  disjoint := hT.disjoint
  hi_le_lo := hT.hi_le_lo
  isTriangular := hT.isTriangular
  leftComponent_eq_zero := hT.leftComponent_eq_zero
  mul_idemMorph k a := (hC k).leftIdem_eq ▸ (hT.isBlockRetract k).inclusion_mul_leftIdem a (v k)
  eq_zero k a h := (hT.isBlockRetract k).inclusion_eq_zero a (v k)
    (by rwa [(hC k).deg_eq, add_zero])
  isResolutionOn_block k := by
    obtain ⟨rankC, hiC, hall, h⟩ := (hC k).exists_isResolutionOn
    refine ((hT.isBlockRetract k).isResolutionOn h hall).congr fun x _ => ?_
    simp only [Submodule.mem_comap, LinearMap.proj_apply, Fintype.linearCombination_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exists_sub_mem := hT.exists_sub_mem hC
  inducesMoves k l hkl a ha ha' hd := by
    rw [hT.sum_leftComponent_mul_inclusion k l hkl a ha ha' hd, add_sub_cancel_left]
    exact sum_mem fun c _ => Ideal.mul_mem_left _ _ (leftComponent_mem hC l c)

variable (hY : IsNamedFamily Y) (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

/-- **The projective resolution of a cup module by a cone over retracts.** Let `P` have two red
strands and weight zero, and let the parameters be units. If the diagonal blocks of the triangular
complex `T` are retracts of resolutions of the standard modules of the named states `Y k`, and the
leading components of `T` induce the maps between the standard modules, and at most the state `Y k₀`
has degree zero, then the complex of projective left modules of `T` is a projective resolution of
the cup module of `Y k₀`. The idempotents of the summands of `T` are arbitrary. -/
noncomputable def projectiveResolution {k₀ : κ} (hk₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ (Y k₀)) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  (hT.isAugmentedCone hC).projectiveResolution hY hw hr ht hu hk₀

/-- The complex of `projectiveResolution` is the complex of projective left modules of `T`. -/
@[simp] lemma projectiveResolution_complex {k₀ : κ}
    (hk₀ : ∀ l, (Y l).lastBlockLength = 0 → l = k₀) :
    (hT.projectiveResolution hC hY hw hr ht hu hk₀).complex = leftChainComplex T := rfl

end

omit [DecidableRel Γ.Adj] in
/-- **Base change of a cone over retracts.** -/
theorem map_baseChange {S' : Type*} [CommRing S'] (φ : S →+* S') :
    IsRetractCone (T.map (KLRWCat.baseChange φ θ)) rank Y lo hi
      (fun k => (C k).map (KLRWCat.baseChange φ θ)) v
      (fun k a b => KLRWAlg.baseChange φ θ (f k a b))
      (fun k b a => KLRWAlg.baseChange φ θ (g k b a))
      (fun k c => KLRWAlg.baseChange φ θ (h₀ k c))
      (fun l a c => KLRWAlg.baseChange φ θ (h₁ l a c)) where
  exists_mem := hT.exists_mem
  disjoint := hT.disjoint
  hi_le_lo := hT.hi_le_lo
  isTriangular := hT.isTriangular.map_baseChange φ
  leftComponent_eq_zero k l hkl h a b ha ha' hb hb' :=
    (leftComponent_map_baseChange φ T a b).trans
      (by rw [hT.leftComponent_eq_zero k l hkl h a b ha ha' hb hb', map_zero])
  isBlockRetract k := (hT.isBlockRetract k).map_baseChange φ
  sum_retraction_mul_inclusion k := by
    have h := congrArg (KLRWAlg.baseChange φ θ) (hT.sum_retraction_mul_inclusion k)
    simpa only [map_add, map_sum, map_mul, ← leftComponent_map_baseChange,
      KLRWAlg.baseChange_idemMorph] using h
  sum_leftComponent_mul_inclusion k l hkl a ha ha' hd := by
    have h := congrArg (KLRWAlg.baseChange φ θ)
      (hT.sum_leftComponent_mul_inclusion k l hkl a ha ha' hd)
    simpa only [map_add, map_sum, map_mul, ← leftComponent_map_baseChange,
      baseChange_moveElt] using h

end IsRetractCone

end KLRW
