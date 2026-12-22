/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Deformation.GradedEnd
public import KLRW.ForMathlib.FilteredGauge
public import KLRW.ForMathlib.SMulTopIdeal
public import KLRW.Grading.BaseChange

/-! # Uniqueness of the corrected differential over a polynomial ring

Let `A` be the KLRW algebra with coefficients in a polynomial ring `R = k[x_i]` and any
parameters `θ` in `R`, and let `A₀` be the KLRW algebra over `k` with the parameters at the origin
`x = 0`. Base change along the evaluation at the origin is a homomorphism `π : A → A₀`. A
differential over `A` that specializes to a given one over `A₀` differs from it by corrections of
positive order in the variables. This file shows that the corrections are unique up to gauge
equivalence, to every order, if the first cohomology group of the graded endomorphisms at the
origin vanishes.

Precisely, let `D` and `D'` be two differentials on the same graded projective module `⊕ₐ A g_a`,
in the sense of `KLRW/Deformation/GradedEnd.lean`, with `π D = π D'`, and suppose that the summands
are rigid for `π D` (`KLRW.IsRigid`). Then for every `N` there is a graded endomorphism `H` of
homological degree `0` with `π H = 0` and `D' * (1 + H) ≡ (1 + H) * D` modulo `I ^ N`, where `I` is
the ideal of the variables (`KLRW.exists_gauge_of_isRigid`). The statement is about each finite
order `N`: `H` depends on `N`, and no convergence is claimed.

## Proof

The induction on the order is `TwoSidedIdeal.exists_mul_one_add_sub_mem`, applied to the ring `E`
of matrices over `A` with the filtration by the two-sided ideals `I ^ n • E`. Its inductive step
(`KLRW.IsRigid.exists_add_sub_mem_smul_top`) uses that `E` is a free `R`-module with a basis that
base change carries to a basis over `k` (`KLRW.algBasis`). Hence the kernel of `π` is `I • E`, and
an element of `I ^ n • E` is a sum `∑ m, x^m • z m` over monomials of degree `n` whose coefficients
`z m` are unique modulo `I • E`.

Let `x = ∑ m, x^m • z m` be a graded endomorphism that anticommutes with `D` modulo `I ^ (n + 1)`.
The `z m` can be chosen graded, by the projection `KLRW.gradedEndProj`. By uniqueness each `π (z m)`
anticommutes with `π D`, so by rigidity it is the commutator of `π D` with some `h m` over `k`. Lift
the `h m` to graded endomorphisms over `R`. Then `x` is the commutator of `D` with
`∑ m, x^m • h m`, modulo `I ^ (n + 1)`.

## Main definitions

* `KLRW.gradedEndProj 𝒜 g deg s k`: the projection of the matrices over a graded algebra onto the
  graded endomorphisms of homological degree `-k`.

## Main statements

* `KLRW.map_baseChange_eq_zero_iff`: the kernel of the base change of matrices.
* `KLRW.exists_mem_gradedEnd_map_baseChange_eq`: graded endomorphisms lift along a surjective
  base change.
* `KLRW.IsRigid.exists_add_sub_mem_smul_top`: the inductive step.
* `KLRW.exists_gauge_of_isRigid`: uniqueness of the differential up to gauge equivalence, to every
  order in the variables.
-/

@[expose] public section

namespace KLRW

/-! ## The projection onto the graded endomorphisms -/

section Projection

variable {ι S A : Type*} [CommRing S] [Ring A] [Algebra S A] (𝒜 : ℤ → Submodule S A)
  [GradedAlgebra 𝒜] (g : ι → A) (deg : ι → ℕ) (s : ι → ℤ)

variable {𝒜 g deg s} in
omit [GradedAlgebra 𝒜] in
/-- The graded endomorphisms are closed under multiplication by scalars. -/
lemma smul_mem_gradedEnd {k : ℕ} (c : S) {x : Matrix ι ι A} (hx : x ∈ gradedEnd 𝒜 g deg s k) :
    c • x ∈ gradedEnd 𝒜 g deg s k := by
  intro b a
  obtain ⟨h0, hb, ha, hs⟩ := hx b a
  refine ⟨fun h => ?_, ?_, ?_, Submodule.smul_mem _ c hs⟩
  · rw [Matrix.smul_apply, h0 h, smul_zero]
  · rw [Matrix.smul_apply, mul_smul_comm, hb]
  · rw [Matrix.smul_apply, smul_mul_assoc, ha]

/-- The projection of the matrices over `A` onto the graded endomorphisms of homological degree
`-k` of the module `⊕ₐ A g_a`: the entry at `(b, a)` is replaced by `g_b * y * g_a`, where `y` is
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

/-! ## Matrices over the KLRW algebra under base change -/

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  {numRed : ℕ} {P : KLRWStructure Γ numRed} {ι : Type*} [Fintype ι]

section BaseChange

variable {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (θ : KLRWParams S Γ)

omit [Fintype ι] in
/-- Base change of matrices is semilinear. -/
lemma map_baseChange_smul (c : S) (x : Matrix ι ι (KLRWAlg θ P)) :
    (c • x).map (KLRWAlg.baseChange f θ) = f c • x.map (KLRWAlg.baseChange f θ) := by
  ext b a
  exact KLRWAlg.baseChange_smul f θ c (x b a)

/-- Base change carries the basis of the matrices over the KLRW algebra to the basis. -/
lemma map_baseChange_matrix_algBasis
    (i : ι × ι × Σ p : KLRWObject P × KLRWObject P, normalIndexSet p.1 p.2) :
    ((algBasis θ).matrix ι ι i).map (KLRWAlg.baseChange f θ) =
      (algBasis (θ.map f)).matrix ι ι i := by
  classical
  obtain ⟨b, a, i⟩ := i
  rw [Module.Basis.matrix_apply, Module.Basis.matrix_apply, Matrix.map_single,
    baseChange_algBasis]

variable {f θ}

/-- A matrix over the KLRW algebra vanishes under the base change along `f` if and only if it is
a combination of matrices with coefficients in the kernel of `f`. -/
lemma map_baseChange_eq_zero_iff {x : Matrix ι ι (KLRWAlg θ P)} :
    x.map (KLRWAlg.baseChange f θ) = 0 ↔
      x ∈ RingHom.ker f • (⊤ : Submodule S (Matrix ι ι (KLRWAlg θ P))) :=
  ((algBasis θ).matrix ι ι).semilinear_eq_zero_iff
    (φ := (KLRWAlg.baseChange f θ).toAddMonoidHom.mapMatrix) ((algBasis (θ.map f)).matrix ι ι)
    (map_baseChange_smul f θ) (map_baseChange_matrix_algBasis f θ)

variable [DecidableRel Γ.Adj] {g : ι → KLRWAlg θ P} {deg : ι → ℕ} {s : ι → ℤ} {k : ℕ}

omit [Fintype ι] in
/-- Base change maps graded endomorphisms to graded endomorphisms. -/
lemma map_baseChange_mem_gradedEnd {x : Matrix ι ι (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (KLRWAlg.grading θ P) g deg s k) :
    x.map (KLRWAlg.baseChange f θ) ∈ gradedEnd (KLRWAlg.grading (θ.map f) P)
      (fun a => KLRWAlg.baseChange f θ (g a)) deg s k := by
  intro b a
  obtain ⟨h0, hb, ha, hs⟩ := hx b a
  refine ⟨fun h => ?_, ?_, ?_, KLRWAlg.baseChange_mem_grading hs⟩
  · rw [Matrix.map_apply, h0 h, map_zero]
  · rw [Matrix.map_apply, ← map_mul, hb]
  · rw [Matrix.map_apply, ← map_mul, ha]

omit [Fintype ι] in
/-- The projection onto the graded endomorphisms commutes with base change. -/
lemma map_baseChange_gradedEndProj (x : Matrix ι ι (KLRWAlg θ P)) :
    (gradedEndProj (KLRWAlg.grading θ P) g deg s k x).map (KLRWAlg.baseChange f θ) =
      gradedEndProj (KLRWAlg.grading (θ.map f) P) (fun a => KLRWAlg.baseChange f θ (g a)) deg s k
        (x.map (KLRWAlg.baseChange f θ)) := by
  ext b a
  rw [Matrix.map_apply, gradedEndProj_apply, gradedEndProj_apply,
    apply_ite (KLRWAlg.baseChange f θ), map_mul, map_mul, map_zero, Matrix.map_apply,
    GradedAlgebra.proj_apply, GradedAlgebra.proj_apply, KLRWAlg.coe_decompose_baseChange]

omit [Fintype ι] in
/-- Every graded endomorphism over `T` lifts along a surjective base change. -/
lemma exists_mem_gradedEnd_map_baseChange_eq (hf : Function.Surjective f)
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ KLRWAlg.grading θ P 0)
    {y : Matrix ι ι (KLRWAlg (θ.map f) P)}
    (hy : y ∈ gradedEnd (KLRWAlg.grading (θ.map f) P)
      (fun a => KLRWAlg.baseChange f θ (g a)) deg s k) :
    ∃ x ∈ gradedEnd (KLRWAlg.grading θ P) g deg s k, x.map (KLRWAlg.baseChange f θ) = y := by
  choose x hx using fun b a => KLRWAlg.baseChange_surjective θ hf (y b a)
  obtain rfl : (Matrix.of x).map (KLRWAlg.baseChange f θ) = y := Matrix.ext hx
  exact ⟨_, gradedEndProj_mem hgi hg0 _,
    (map_baseChange_gradedEndProj _).trans (gradedEndProj_eq_self hy)⟩

end BaseChange

/-! ## The main theorem -/

section Polynomial

open MvPolynomial

variable [DecidableRel Γ.Adj] {k σ : Type*} [CommRing k] {θ : KLRWParams (MvPolynomial σ k) Γ}
  {g : ι → KLRWAlg θ P} {deg : ι → ℕ} {s : ι → ℤ} {D : Matrix ι ι (KLRWAlg θ P)}

omit [DecidableRel Γ.Adj] in
/-- A matrix vanishes at the origin if and only if it lies in `I • Matrix`, for the ideal `I` of
the variables. -/
lemma map_baseChange_constantCoeff_eq_zero_iff {x : Matrix ι ι (KLRWAlg θ P)} :
    x.map (KLRWAlg.baseChange constantCoeff θ) = 0 ↔
      x ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) := by
  rw [map_baseChange_eq_zero_iff, ker_constantCoeff_eq_idealOfVars]

omit [Fintype ι] in
/-- A graded endomorphism in `I ^ n • Matrix` is a combination of the monomials of degree `n`
whose coefficients are graded endomorphisms. -/
lemma exists_eq_sum_monomial_smul_gradedEnd (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ KLRWAlg.grading θ P 0) {l n : ℕ} {x : Matrix ι ι (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (KLRWAlg.grading θ P) g deg s l)
    (hxn : x ∈ idealOfVars σ k ^ n •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P)))) :
    ∃ (t : Finset {m : σ →₀ ℕ // m.degree = n}) (z : _ → Matrix ι ι (KLRWAlg θ P)),
      (∀ m, z m ∈ gradedEnd (KLRWAlg.grading θ P) g deg s l) ∧
        x = ∑ m ∈ t, monomial m.1 (1 : k) • z m := by
  obtain ⟨z, hz⟩ := exists_eq_sum_monomial_smul hxn
  refine ⟨z.support, fun m => gradedEndProj (KLRWAlg.grading θ P) g deg s l (z m),
    fun m => gradedEndProj_mem hgi hg0 _, ?_⟩
  simp only [← map_smul, ← map_sum, ← hz, gradedEndProj_eq_self hx]

/-- If the summands are rigid at the origin, a graded
endomorphism `z` that anticommutes with `D` at the origin is, at the origin, the commutator
of `D` with a graded endomorphism over the polynomial ring. -/
lemma IsRigid.exists_sub_mem_smul_top (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ KLRWAlg.grading θ P 0)
    (hrig : IsRigid (KLRWAlg.grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) {z : Matrix ι ι (KLRWAlg θ P)}
    (hz : z ∈ gradedEnd (KLRWAlg.grading θ P) g deg s 1)
    (hDz : D * z + z * D ∈ idealOfVars σ k •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P)))) :
    ∃ h ∈ gradedEnd (KLRWAlg.grading θ P) g deg s 0, z - (D * h - h * D) ∈ idealOfVars σ k •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) := by
  rw [← map_baseChange_constantCoeff_eq_zero_iff, Matrix.map_add _ (map_add _), Matrix.map_mul,
    Matrix.map_mul] at hDz
  obtain ⟨h₀, hh₀, hzh⟩ := hrig _ (map_baseChange_mem_gradedEnd hz) hDz
  obtain ⟨h, hh, rfl⟩ := exists_mem_gradedEnd_map_baseChange_eq
    (fun c => ⟨C c, constantCoeff_C σ c⟩) hgi hg0 hh₀
  refine ⟨h, hh, map_baseChange_constantCoeff_eq_zero_iff.1 ?_⟩
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul,
    hzh, sub_self]

/-- **The inductive step.** If the summands are rigid at the origin, a graded endomorphism `x` in
`I ^ n • Matrix` that anticommutes with `D` modulo `I ^ (n + 1)` is a commutator with `D` modulo
`I ^ (n + 1)`. -/
lemma IsRigid.exists_add_sub_mem_smul_top (hgi : ∀ a, IsIdempotentElem (g a))
    (hg0 : ∀ a, g a ∈ KLRWAlg.grading θ P 0)
    (hrig : IsRigid (KLRWAlg.grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ))) {n : ℕ} {x : Matrix ι ι (KLRWAlg θ P)}
    (hx : x ∈ gradedEnd (KLRWAlg.grading θ P) g deg s 1)
    (hxn : x ∈ idealOfVars σ k ^ n •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))))
    (hDx : D * x + x * D ∈ idealOfVars σ k ^ (n + 1) •
      (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P)))) :
    ∃ c ∈ gradedEnd (KLRWAlg.grading θ P) g deg s 0,
      c ∈ idealOfVars σ k ^ n •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) ∧
      x + D * c - c * D ∈ idealOfVars σ k ^ (n + 1) •
        (⊤ : Submodule (MvPolynomial σ k) (Matrix ι ι (KLRWAlg θ P))) := by
  obtain ⟨t, z, hz, rfl⟩ := exists_eq_sum_monomial_smul_gradedEnd hgi hg0 hx hxn
  have hmon (m : {m : σ →₀ ℕ // m.degree = n}) : monomial m.1 (1 : k) ∈ idealOfVars σ k ^ n :=
    pow_idealOfVars_eq_span (σ := σ) (R := k) n ▸ Ideal.subset_span ⟨m.1, m.2, rfl⟩
  have hDz : ∀ m ∈ t, _ := fun m => ((algBasis θ).matrix ι ι).mem_smul_top_of_sum_monomial_smul_mem
    (z := fun m => D * z m + z m * D) (m := m) (by
      simpa only [smul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc] using hDx)
  choose! h hh hzh using fun m hm => hrig.exists_sub_mem_smul_top hgi hg0 (hz m) (hDz m hm)
  refine ⟨-∑ m ∈ t, monomial m.1 (1 : k) • h m, ?_, ?_, ?_⟩
  · exact neg_mem (sum_mem fun m hm => smul_mem_gradedEnd _ (hh m hm))
  · exact neg_mem (sum_mem fun m _ => Submodule.smul_mem_smul (hmon m) trivial)
  · have hs := sum_mem fun m hm => Submodule.smul_mem_smul (hmon m) (hzh m hm)
    rw [← Submodule.mul_smul, ← pow_succ] at hs
    convert hs using 1
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_neg, neg_mul,
      mul_smul_comm, smul_mul_assoc]
    abel

/-- **Uniqueness of the corrected differential, to every order in the parameters.**
Let `D` and `D'` be graded differentials on the same graded projective module `⊕ₐ A g_a` over the
KLRW algebra `A` with coefficients in a polynomial ring `R = k[x_i]`, with any parameters `θ`. If
`D` and `D'` agree at the origin `x = 0`, and the summands are rigid for the common value of `D`
and `D'` there, then for every `N` there is a gauge transformation `1 + H` that carries `D` to
`D'` modulo the `N`-th power of the ideal of the variables: `D' * (1 + H) - (1 + H) * D` has all
entries in `I ^ N • A`. Here `H` is a graded endomorphism of homological degree `0` that vanishes
at the origin. -/
theorem exists_gauge_of_isRigid [DecidableEq ι]
    (hgi : ∀ a, IsIdempotentElem (g a)) (hg0 : ∀ a, g a ∈ KLRWAlg.grading θ P 0)
    {D' : Matrix ι ι (KLRWAlg θ P)}
    (hD : D ∈ gradedEnd (KLRWAlg.grading θ P) g deg s 1)
    (hD' : D' ∈ gradedEnd (KLRWAlg.grading θ P) g deg s 1)
    (hDD : D * D = 0) (hDD' : D' * D' = 0)
    (h0 : D'.map (KLRWAlg.baseChange constantCoeff θ) =
      D.map (KLRWAlg.baseChange constantCoeff θ))
    (hrig : IsRigid (KLRWAlg.grading (θ.map constantCoeff) P)
      (fun a => KLRWAlg.baseChange constantCoeff θ (g a)) deg s
      (D.map (KLRWAlg.baseChange constantCoeff θ)))
    (N : ℕ) :
    ∃ H ∈ gradedEnd (KLRWAlg.grading θ P) g deg s 0,
      H.map (KLRWAlg.baseChange constantCoeff θ) = 0 ∧
      ∀ b a, (D' * (1 + H) - (1 + H) * D) b a ∈
        (idealOfVars σ k ^ N) • (⊤ : Submodule (MvPolynomial σ k) (KLRWAlg θ P)) := by
  have h1 : (D' - D).map (KLRWAlg.baseChange constantCoeff θ) = 0 := by
    rw [Matrix.map_sub _ (map_sub _), h0, sub_self]
  rw [map_baseChange_constantCoeff_eq_zero_iff, ← pow_one (idealOfVars σ k)] at h1
  obtain ⟨H, hH, hH1, hHN⟩ := TwoSidedIdeal.exists_mul_one_add_sub_mem
    (E₀ := gradedEnd (KLRWAlg.grading θ P) g deg s 0)
    (E₁ := gradedEnd (KLRWAlg.grading θ P) g deg s 1)
    (F := fun n => .smulTop (Matrix ι ι (KLRWAlg θ P)) (idealOfVars σ k ^ n))
    (fun _ _ => mul_mem_gradedEnd) (fun _ _ => mul_mem_gradedEnd)
    (fun _ _ hx hy => mul_mem_gradedEnd hx hy)
    (fun i j _ _ hx hy => pow_add (idealOfVars σ k) i j ▸ TwoSidedIdeal.mul_mem_smulTop hx hy)
    (fun _ _ h => TwoSidedIdeal.smulTop_mono (Ideal.pow_le_pow_right h)) hD hD' hDD hDD'
    (TwoSidedIdeal.mem_smulTop.2 h1) N fun n _ _ x hx hxn hDx => by
      simp only [TwoSidedIdeal.mem_smulTop] at hxn hDx ⊢
      exact hrig.exists_add_sub_mem_smul_top hgi hg0 hx hxn hDx
  rw [TwoSidedIdeal.mem_smulTop] at hH1 hHN
  rw [pow_one, ← map_baseChange_constantCoeff_eq_zero_iff] at hH1
  exact ⟨H, hH, hH1, fun b a =>
    Submodule.smul_top_le_comap_smul_top _ (Matrix.entryLinearMap _ _ b a) hHN⟩

end Polynomial

end KLRW
