/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Free modules under a change of the ring of coefficients

Let `M` be a free module over a commutative ring `R` with basis `b`, let `N` be a free module over
`S` with a basis `c` on the same index type, and let `φ : M → N` be an additive map that is
semilinear over a ring homomorphism `f : R → S` and carries `b` to `c`. So `N` is the base change
of `M` along `f`, without the choice of a tensor product. This file describes the kernel of `φ`
and shows that `φ` is surjective if `f` is.

For a polynomial ring `R`, with the ideal `I` of the variables, it also describes the layers of
the filtration of `M` by the submodules `I ^ n • M`: an element of `I ^ n • M` is a sum of
multiples of the monomials of degree `n`, and the multiples are unique modulo `I`.

## Main statements

* `Module.Basis.mem_ideal_smul_top_iff`: `x ∈ J • M` if and only if the coordinates of `x` lie
  in `J`.
* `Module.Basis.semilinear_eq_zero_iff`: the kernel of `φ` is `ker f • M`.
* `Module.Basis.semilinear_surjective`: `φ` is surjective if `f` is.
* `MvPolynomial.exists_eq_sum_monomial_smul`: an element of `I ^ n • M` is a sum
  `∑ m, x^m • z m` over finitely many monomials `x^m` of degree `n`.
* `Module.Basis.mem_smul_top_of_sum_monomial_smul_mem`: if such a sum lies in `I ^ (n + 1) • M`,
  then every `z m` lies in `I • M`.
-/

public section

namespace Module.Basis

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] (b : Basis ι R M) (c : Basis ι S N) {f : R →+* S} {φ : M →+ N}

/-- An element of a free module lies in `J • M` if and only if its coordinates lie in `J`. -/
lemma mem_ideal_smul_top_iff {J : Ideal R} {x : M} :
    x ∈ J • (⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ J := by
  refine ⟨fun hx i => ?_, fun h => ?_⟩
  · induction hx using Submodule.smul_induction_on' with
    | smul r hr m _ => simpa using J.mul_mem_right _ hr
    | add x _ y _ hx hy => simpa using J.add_mem hx hy
  · rw [← b.linearCombination_repr x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) trivial

/-- A semilinear map that carries a basis to a basis acts on the coordinates by the ring
homomorphism. -/
lemma repr_semilinear_apply (hφ : ∀ (r : R) x, φ (r • x) = f r • φ x) (hb : ∀ i, φ (b i) = c i)
    (x : M) (i : ι) : c.repr (φ x) i = f (b.repr x i) := by
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    classical
    obtain ⟨j, rfl⟩ := hx
    simp [hb, Finsupp.single_apply, apply_ite f]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hφ, hx]

/-- The kernel of a semilinear map that carries a basis to a basis is `ker f • M`. -/
lemma semilinear_eq_zero_iff (hφ : ∀ (r : R) x, φ (r • x) = f r • φ x)
    (hb : ∀ i, φ (b i) = c i) {x : M} :
    φ x = 0 ↔ x ∈ RingHom.ker f • (⊤ : Submodule R M) := by
  simp only [b.mem_ideal_smul_top_iff, RingHom.mem_ker, ← b.repr_semilinear_apply c hφ hb,
    ← c.repr.map_eq_zero_iff, Finsupp.ext_iff, Finsupp.zero_apply]

/-- A semilinear map that carries a basis to a basis is surjective if the ring homomorphism is. -/
lemma semilinear_surjective (hφ : ∀ (r : R) x, φ (r • x) = f r • φ x)
    (hb : ∀ i, φ (b i) = c i) (hf : Function.Surjective f) : Function.Surjective φ := by
  intro y
  induction c.mem_span y using Submodule.span_induction with
  | mem y hy => exact hy.imp' b fun i hi => (hb i).trans hi
  | zero => exact ⟨0, map_zero φ⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := And.intro hx hy
    exact ⟨x + y, map_add φ x y⟩
  | smul r _ _ hx =>
    obtain ⟨⟨x, rfl⟩, ⟨r, rfl⟩⟩ := And.intro hx (hf r)
    exact ⟨r • x, hφ r x⟩

end Module.Basis

namespace MvPolynomial

variable {σ k M : Type*} [CommRing k] [AddCommGroup M] [Module (MvPolynomial σ k) M]

/-- The kernel of the evaluation at the origin is the ideal of the variables. -/
lemma ker_constantCoeff_eq_idealOfVars :
    RingHom.ker (constantCoeff (σ := σ) (R := k)) = idealOfVars σ k := by
  ext p
  rw [← pow_one (idealOfVars σ k), mem_pow_idealOfVars_iff']
  simp [Finsupp.degree_eq_zero_iff, constantCoeff_eq]

/-- An element of `I ^ n • M`, for the ideal `I` of the variables, is a sum of multiples of
finitely many monomials of degree `n`. -/
lemma exists_eq_sum_monomial_smul {n : ℕ} {x : M}
    (hx : x ∈ idealOfVars σ k ^ n • (⊤ : Submodule (MvPolynomial σ k) M)) :
    ∃ z : {m : σ →₀ ℕ // m.degree = n} →₀ M,
      x = ∑ m ∈ z.support, monomial m.1 (1 : k) • z m := by
  rw [pow_idealOfVars_eq_span, Submodule.span_smul_eq, Submodule.image_smul_top_eq_range_lsum] at hx
  exact hx.imp fun z hz => hz.symm

/-- If a combination of distinct monomials of degree `n` lies in `I ^ (n + 1)`, its coefficients
have constant term zero. -/
lemma constantCoeff_eq_zero_of_sum_monomial_mul_mem {n : ℕ}
    {t : Finset {m : σ →₀ ℕ // m.degree = n}} {p : {m : σ →₀ ℕ // m.degree = n} → MvPolynomial σ k}
    (h : ∑ m ∈ t, monomial m.1 (1 : k) * p m ∈ idealOfVars σ k ^ (n + 1))
    {m : {m : σ →₀ ℕ // m.degree = n}} (hm : m ∈ t) : constantCoeff (p m) = 0 := by
  have h0 := (mem_pow_idealOfVars_iff' _ _).1 h m.1 (by rw [m.2]; exact n.lt_succ_self)
  rw [coeff_sum, Finset.sum_eq_single_of_mem m hm fun m' _ hne => ?_] at h0
  · simpa [coeff_monomial_mul', constantCoeff_eq] using h0
  · rw [coeff_monomial_mul', ite_eq_right fun hle => hne (Subtype.ext ?_)]
    obtain ⟨c, hc⟩ := exists_add_of_le hle
    have hd := congrArg Finsupp.degree hc
    rw [map_add, m.2, m'.2, left_eq_add, Finsupp.degree_eq_zero_iff] at hd
    rw [hc, hd, add_zero]

end MvPolynomial

open MvPolynomial in
/-- The coefficients of the monomials of degree `n` of an element of `I ^ n • M` are unique modulo
the ideal `I` of the variables, if `M` is free. -/
lemma Module.Basis.mem_smul_top_of_sum_monomial_smul_mem {ι σ k M : Type*} [CommRing k]
    [AddCommGroup M] [Module (MvPolynomial σ k) M] (b : Basis ι (MvPolynomial σ k) M) {n : ℕ}
    {t : Finset {m : σ →₀ ℕ // m.degree = n}} {z : {m : σ →₀ ℕ // m.degree = n} → M}
    (h : ∑ m ∈ t, monomial m.1 (1 : k) • z m ∈
      idealOfVars σ k ^ (n + 1) • (⊤ : Submodule (MvPolynomial σ k) M))
    {m : {m : σ →₀ ℕ // m.degree = n}} (hm : m ∈ t) :
    z m ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M) := by
  rw [b.mem_ideal_smul_top_iff] at h ⊢
  intro i
  rw [← ker_constantCoeff_eq_idealOfVars, RingHom.mem_ker]
  exact constantCoeff_eq_zero_of_sum_monomial_mul_mem (by simpa using h i) hm
