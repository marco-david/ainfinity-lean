/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.LeftModule
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Graded endomorphisms of a sum of projective modules, as matrices

Let `A` be a ring with a grading `𝒜 : ℤ → σ`, and let `g a`, for `a` in a finite type `ι`, be
idempotents of degree `0`, each with a homological degree `deg a` and a grading shift `s a`:
the data of the graded right module `⊕ₐ g_a A`, without a differential. An endomorphism of this
module that lowers the homological degree by `k` and has degree `0` for the grading is a matrix
`x` over `A` whose entry `x b a`, the component from the summand `a` to the summand `b`, lies in
`g_b A g_a`, has degree `s a - s b`, and vanishes unless `deg a = deg b + k`. These matrices
form the additive group `KLRW.gradedEnd 𝒜 g deg s k`, and the product of matrices is the
composition. For the KLRW algebra the anti-involution `KLRWAlg.flip` turns these into the
endomorphisms of the left module `⊕ₐ A ĝ_a` of `KLRW/Grading/LeftModule.lean`, where `ĝ_a` is the
reflection of `g_a`. A differential is an element `D` of `gradedEnd 𝒜 g deg s 1` with
`D * D = 0`.

The summands are *rigid* for the differential `D` (`KLRW.IsRigid`) if every `x` in
`gradedEnd 𝒜 g deg s 1` that anticommutes with `D` is a commutator `D * h - h * D` with `h` in
`gradedEnd 𝒜 g deg s 0`: the first cohomology group of the complex of graded endomorphisms
vanishes. This is the hypothesis under which a deformation of `D` is unique up to gauge
equivalence (`KLRW/Deformation/Polynomial.lean`).

## Main definitions

* `KLRW.gradedEnd 𝒜 g deg s k`: the graded endomorphisms of homological degree `-k`.
* `KLRW.gradedEndProj 𝒜 g deg s k`: the projection of the matrices over a graded algebra onto the
  graded endomorphisms of homological degree `-k`.
* `KLRW.IsRigid 𝒜 g deg s D`: the first cohomology group of the graded endomorphisms, with the
  differential `x ↦ D * x ± x * D`, vanishes.
* `KLRW.dMatrix T`: the matrix of the differential of a complex `T` of formal direct summands
  of the KLRW category.

## Main statements

* `KLRW.mul_mem_gradedEnd`: the product of endomorphisms of homological degrees `-k` and `-l`
  has homological degree `-(k + l)`.
* `KLRW.single_mem_gradedEnd`, `KLRW.smul_mem_gradedEnd`: matrices with one entry, and
  multiples by scalars.
* `KLRW.IsGradedComplex.dMatrix_mem_gradedEnd`, `KLRW.dMatrix_mul_dMatrix`: the matrix of the
  differential of a graded complex is a differential in the sense above.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

/-! ## Graded endomorphisms and rigidity -/

section Ring

variable {ι : Type*} [Fintype ι] {A σ : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℤ → σ) (g : ι → A) (deg : ι → ℕ) (s : ι → ℤ)

/-- The graded endomorphisms of homological degree `-k` of the right module `⊕ₐ g_a A`, whose
summand `a` has the homological degree `deg a` and a generator of degree `s a`: the matrices `x`
whose entry `x b a`, the component from the summand `a` to the summand `b`, lies in `g_b A g_a`,
has degree `s a - s b`, and vanishes unless `deg a = deg b + k`. -/
def gradedEnd (k : ℕ) : AddSubgroup (Matrix ι ι A) where
  carrier := {x | ∀ b a, (deg a ≠ deg b + k → x b a = 0) ∧ g b * x b a = x b a ∧
    x b a * g a = x b a ∧ x b a ∈ 𝒜 (s a - s b)}
  zero_mem' b a := ⟨fun _ => rfl, mul_zero _, zero_mul _, zero_mem _⟩
  add_mem' {x y} hx hy b a := by
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx b a
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hy b a
    refine ⟨fun h => ?_, ?_, ?_, add_mem hx4 hy4⟩
    · rw [Matrix.add_apply, hx1 h, hy1 h, add_zero]
    · rw [Matrix.add_apply, mul_add, hx2, hy2]
    · rw [Matrix.add_apply, add_mul, hx3, hy3]
  neg_mem' {x} hx b a := by
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx b a
    refine ⟨fun h => ?_, ?_, ?_, neg_mem hx4⟩
    · rw [Matrix.neg_apply, hx1 h, neg_zero]
    · rw [Matrix.neg_apply, mul_neg, hx2]
    · rw [Matrix.neg_apply, neg_mul, hx3]

variable {𝒜 g deg s}

omit [Fintype ι] in
lemma mem_gradedEnd {k : ℕ} {x : Matrix ι ι A} :
    x ∈ gradedEnd 𝒜 g deg s k ↔ ∀ b a, (deg a ≠ deg b + k → x b a = 0) ∧
      g b * x b a = x b a ∧ x b a * g a = x b a ∧ x b a ∈ 𝒜 (s a - s b) :=
  Iff.rfl

/-- The product of graded endomorphisms of homological degrees `-k` and `-l` is a graded
endomorphism of homological degree `-(k + l)`. -/
theorem mul_mem_gradedEnd [SetLike.GradedMul 𝒜] {k l : ℕ} {x y : Matrix ι ι A}
    (hx : x ∈ gradedEnd 𝒜 g deg s k) (hy : y ∈ gradedEnd 𝒜 g deg s l) :
    x * y ∈ gradedEnd 𝒜 g deg s (k + l) := by
  refine fun c a => ⟨fun h => ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : deg b = deg c + k
    · rw [(hy b a).1 (by omega), mul_zero]
    · rw [(hx c b).1 hb, zero_mul]
  · simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, (hx c _).2.1]
  · simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc, (hy _ a).2.2.1]
  · rw [Matrix.mul_apply]
    refine sum_mem fun b _ => ?_
    have := SetLike.GradedMul.mul_mem (hx c b).2.2.2 (hy b a).2.2.2
    rwa [sub_add_sub_cancel'] at this

omit [Fintype ι] in
/-- A matrix with one non-zero entry is a graded endomorphism if its entry is one. -/
lemma single_mem_gradedEnd [DecidableEq ι] {k : ℕ} {a b : ι} {y : A} (hdeg : deg a = deg b + k)
    (hl : g b * y = y) (hr : y * g a = y) (hy : y ∈ 𝒜 (s a - s b)) :
    Matrix.single b a y ∈ gradedEnd 𝒜 g deg s k := by
  intro b' a'
  rw [Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun h => absurd hdeg h, hl, hr, hy⟩
  · exact ⟨fun _ => rfl, mul_zero _, zero_mul _, zero_mem _⟩

variable (𝒜 g deg s) in
/-- The summands are rigid for the matrix `D`: every graded endomorphism `x` of homological degree
`-1` with `D * x + x * D = 0` is of the form `D * h - h * D` for a graded endomorphism `h` of
homological degree `0`. If `D` is a differential, that is `D ∈ gradedEnd 𝒜 g deg s 1` and
`D * D = 0`, this says that the first cohomology group of the complex of graded endomorphisms
vanishes, so `D` has no deformations of the first order other than those of the gauge
transformations `1 + h`. -/
def IsRigid (D : Matrix ι ι A) : Prop :=
  ∀ x ∈ gradedEnd 𝒜 g deg s 1, D * x + x * D = 0 → ∃ h ∈ gradedEnd 𝒜 g deg s 0, x = D * h - h * D

end Ring

section Algebra

variable {ι S A : Type*} [CommRing S] [Ring A] [Algebra S A] {𝒜 : ℤ → Submodule S A}
  {g : ι → A} {deg : ι → ℕ} {s : ι → ℤ}

/-- The graded endomorphisms over a graded algebra are closed under multiplication by
scalars. -/
lemma smul_mem_gradedEnd {k : ℕ} (c : S) {x : Matrix ι ι A} (hx : x ∈ gradedEnd 𝒜 g deg s k) :
    c • x ∈ gradedEnd 𝒜 g deg s k := by
  intro b a
  obtain ⟨h0, hb, ha, hs⟩ := hx b a
  refine ⟨fun h => ?_, ?_, ?_, Submodule.smul_mem _ c hs⟩
  · rw [Matrix.smul_apply, h0 h, smul_zero]
  · rw [Matrix.smul_apply, mul_smul_comm, hb]
  · rw [Matrix.smul_apply, smul_mul_assoc, ha]

end Algebra

/-! ## The projection onto the graded endomorphisms -/

section Projection

variable {ι S A : Type*} [CommRing S] [Ring A] [Algebra S A] (𝒜 : ℤ → Submodule S A)
  [GradedAlgebra 𝒜] (g : ι → A) (deg : ι → ℕ) (s : ι → ℤ)

/-- The projection of the matrices over `A` onto the graded endomorphisms of homological degree
`-k` of the module `⊕ₐ g_a A`: the entry at `(b, a)` is replaced by `g_b * y * g_a`, where `y` is
its component of degree `s a - s b`, and by zero unless `deg a = deg b + k`. -/
def gradedEndProj (k : ℕ) : Matrix ι ι A →ₗ[S] Matrix ι ι A where
  toFun x := .of fun b a =>
    if deg a = deg b + k then g b * GradedAlgebra.proj 𝒜 (s a - s b) (x b a) * g a else 0
  map_add' x y := by
    ext b a
    by_cases h : deg a = deg b + k <;> simp [h, mul_add, add_mul]
  map_smul' c x := by
    ext b a
    by_cases h : deg a = deg b + k <;> simp [h]

variable {𝒜 g deg s} {k : ℕ}

lemma gradedEndProj_apply (x : Matrix ι ι A) (b a : ι) :
    gradedEndProj 𝒜 g deg s k x b a = if deg a = deg b + k then
      g b * GradedAlgebra.proj 𝒜 (s a - s b) (x b a) * g a else 0 :=
  rfl

/-- The projection fixes the graded endomorphisms. -/
lemma gradedEndProj_eq_self {x : Matrix ι ι A} (hx : x ∈ gradedEnd 𝒜 g deg s k) :
    gradedEndProj 𝒜 g deg s k x = x := by
  ext b a
  obtain ⟨h0, hb, ha, hs⟩ := hx b a
  rw [gradedEndProj_apply, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hs, hb, ha]
  exact ite_eq_left_iff.2 fun h => (h0 h).symm

/-- The values of the projection are graded endomorphisms, if the `g_a` are idempotents of
degree `0`. -/
lemma gradedEndProj_mem (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ 𝒜 0)
    (x : Matrix ι ι A) : gradedEndProj 𝒜 g deg s k x ∈ gradedEnd 𝒜 g deg s k := by
  intro b a
  rw [gradedEndProj_apply]
  split_ifs with h
  · refine ⟨fun h' => absurd h h', ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, (hgi b).eq]
    · rw [mul_assoc, (hgi a).eq]
    · have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hg0 b)
        (DirectSum.decompose 𝒜 (x b a) (s a - s b)).2) (hg0 a)
      rwa [zero_add, add_zero] at this
  · exact ⟨fun _ => rfl, mul_zero _, zero_mul _, zero_mem _⟩

end Projection

/-! ## The matrix of the differential of a complex -/

section Complex

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P))

/-- The matrix of the differential of a complex of formal direct summands of the KLRW category:
the entry at `(b, a)` is the component from the summand `a` to the summand `b`, as an element of
the KLRW algebra. With this convention the composition of components is the product of
matrices. -/
def dMatrix : Matrix T.ι T.ι (KLRWAlg θ P) :=
  Matrix.of fun b a => (T.d a b).val

omit [DecidableRel Γ.Adj] in
@[simp] lemma dMatrix_apply (b a : T.ι) : dMatrix T b a = (T.d a b).val :=
  rfl

omit [DecidableRel Γ.Adj] in
/-- The matrix of the differential squares to zero. -/
theorem dMatrix_mul_dMatrix : dMatrix T * dMatrix T = 0 := by
  ext c a
  have h := congrArg Subtype.val (T.sum_d_comp_d a c)
  rw [AddSubmonoidClass.coe_finsetSum] at h
  simp only [Matrix.mul_apply, dMatrix_apply, Matrix.zero_apply]
  exact h

variable {T}

/-- The matrix of the differential of a graded complex is a graded endomorphism of homological
degree `-1` of its summands. -/
theorem IsGradedComplex.dMatrix_mem_gradedEnd {s : T.ι → ℤ} (h : IsGradedComplex T s) :
    dMatrix T ∈ gradedEnd (KLRWAlg.grading θ P) (fun a => (T.idem a).val) T.deg s 1 := by
  refine fun b a => ⟨fun hab => ?_, ?_, ?_, h.d_mem_grading a b⟩
  · rw [dMatrix_apply, T.d_eq_zero a b hab]
    rfl
  · exact congrArg (·.val) (T.d_comp_idem a b)
  · exact congrArg (·.val) (T.idem_comp_d a b)

end Complex

end KLRW
