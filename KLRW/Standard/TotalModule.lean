/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.StandardMap
public import Mathlib.LinearAlgebra.StdBasis

/-! # The total module of a family of standard modules

Let `A` be the KLRW algebra and `N_Y` the left ideal `KLRW.standardIdeal θ Y`. This file is the
module-theoretic frame for a complex of standard modules `A e_Y / N_Y`. A square matrix of elements
that give maps between standard modules (`KLRW.standardMap`) gives an endomorphism of the direct sum
of a finite family of standard modules, the *total module*. The square of the endomorphism is zero
if the entries of the square of the matrix lie in the ideals.

## Main definitions

* `KLRW.totalMap hm hN`: the endomorphism of the total module given by a matrix.
* `KLRW.totalBasis hY ht hu`: the basis of the total module over the ring of coefficients.

## Main statements

* `KLRW.coe_totalMap`: the value of the endomorphism on classes.
* `KLRW.totalMap_comp_totalMap_eq_zero`: the criterion for the square to be zero.
* `KLRW.coe_totalMap_totalBasis`: the value of the endomorphism on the basis.
* `KLRW.idemMorph_smul_mem_span_totalBasis`: the idempotent of a state `Z` projects to the span of
  the basis elements that end at `Z`.
* `KLRW.le_of_forall_mem_span_totalBasis`: an inclusion of submodules of the total module can be
  checked on the elements that end at one state.

## Implementation notes

The total module is the pi type `(i : ι) → standardModule θ (Y i)`, with the componentwise module
structures over `A` and over the ring of coefficients. As in `KLRW.coe_standardMap`, the formulas
for the maps take a representative of an element with a proof that it is one.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## The endomorphism of the total module given by a matrix -/

section TotalMap

variable {ι : Type*} [Fintype ι] {Y : ι → KLRWObject P} {m : ι → ι → KLRWAlg θ P}

/-- Let `m` be a matrix whose entry `m i j` is a morphism from `Y j` to `Y i` such that the right
multiplication with `m i j` maps `N_{Y i}` into `N_{Y j}`. The `A`-linear endomorphism of the
total module, the direct sum of the standard modules of the states `Y i`: the component `j` of the
image of `x` is the sum over `i` of the images of `x i` under the maps given by `m i j`. -/
noncomputable def totalMap (hm : ∀ i j, m i j ∈ klrwHom θ (Y j) (Y i))
    (hN : ∀ i j, standardIdeal θ (Y i) ≤ Submodule.comap
      (LinearMap.toSpanSingleton (KLRWAlg θ P) (KLRWAlg θ P) (m i j)) (standardIdeal θ (Y j))) :
    ((i : ι) → standardModule θ (Y i)) →ₗ[KLRWAlg θ P] (i : ι) → standardModule θ (Y i) :=
  LinearMap.pi fun j => ∑ i, standardMap (hm i j) (hN i j) ∘ₗ LinearMap.proj i

variable (hm : ∀ i j, m i j ∈ klrwHom θ (Y j) (Y i))
  (hN : ∀ i j, standardIdeal θ (Y i) ≤ Submodule.comap
    (LinearMap.toSpanSingleton (KLRWAlg θ P) (KLRWAlg θ P) (m i j)) (standardIdeal θ (Y j)))

/-- The components of the image of an element of the total module. -/
lemma totalMap_apply (x : (i : ι) → standardModule θ (Y i)) (j : ι) :
    totalMap hm hN x j = ∑ i, standardMap (hm i j) (hN i j) (x i) := by
  simp [totalMap]

/-- The endomorphism is the multiplication of a row vector with the matrix: if `x i` is the class
of `a i`, the component `j` of the image of `x` is the class of `∑ i, a i * m i j`. -/
lemma coe_totalMap {x : (i : ι) → standardModule θ (Y i)} {a : ι → KLRWAlg θ P}
    (hx : ∀ i, (x i : KLRWAlg θ P ⧸ standardIdeal θ (Y i)) = Submodule.Quotient.mk (a i))
    (j : ι) :
    (totalMap hm hN x j : KLRWAlg θ P ⧸ standardIdeal θ (Y j)) =
      Submodule.Quotient.mk (∑ i, a i * m i j) := by
  rw [totalMap_apply, Submodule.coe_sum]
  exact (Finset.sum_congr rfl fun i _ => coe_standardMap (hm i j) (hN i j) (hx i)).trans
    (map_sum (Submodule.mkQ _) _ _).symm

/-- The value on an element of one summand. -/
lemma totalMap_single [DecidableEq ι] (i : ι) (v : standardModule θ (Y i)) (j : ι) :
    totalMap hm hN (Pi.single i v) j = standardMap (hm i j) (hN i j) v := by
  rw [totalMap_apply, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero]
  · simp

/-- The value on the class of `x` in the summand `i`: the component `j` is the class of
`x * m i j`. -/
lemma coe_totalMap_single [DecidableEq ι] {i : ι} {v : standardModule θ (Y i)} {x : KLRWAlg θ P}
    (hv : (v : KLRWAlg θ P ⧸ standardIdeal θ (Y i)) = Submodule.Quotient.mk x) (j : ι) :
    (totalMap hm hN (Pi.single i v) j : KLRWAlg θ P ⧸ standardIdeal θ (Y j)) =
      Submodule.Quotient.mk (x * m i j) := by
  rw [totalMap_single, coe_standardMap (hm i j) (hN i j) hv]

/-- **Square zero.** If the entries of the square of the matrix `m` lie in the ideals of the
standard modules, the square of the endomorphism given by `m` is zero. -/
theorem totalMap_comp_totalMap_eq_zero
    (h : ∀ i k, ∑ j, m i j * m j k ∈ standardIdeal θ (Y k)) :
    totalMap hm hN ∘ₗ totalMap hm hN = 0 := by
  refine LinearMap.ext fun x => funext fun k => Subtype.ext ?_
  choose a _ ha using fun i => exists_coe_eq_mk (x i)
  refine (coe_totalMap hm hN (coe_totalMap hm hN ha) k).trans
    ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ (a i) (h i k)

/-- The endomorphism is linear over the ring of coefficients, for the componentwise module
structure on the total module. The bundled map is `(totalMap hm hN).restrictScalars S`. -/
lemma totalMap_smul (s : S) (x : (i : ι) → standardModule θ (Y i)) :
    totalMap hm hN (s • x) = s • totalMap hm hN x :=
  LinearMap.map_smul_of_tower _ s x

end TotalMap

/-! ## The basis over the ring of coefficients -/

section TotalBasis

variable {ι : Type*} [Fintype ι] {Y : ι → KLRWObject P}

/-- Let the states `Y i` be standard and let the parameters `t` and `u` be units. The basis of the
total module over the ring of coefficients: the union of the bases of the summands. -/
noncomputable def totalBasis (hY : ∀ i, (Y i).IsStandard) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) :
    Module.Basis (Σ i, (Y i).standardIndexSet) S ((i : ι) → standardModule θ (Y i)) :=
  Pi.basis fun i => (hY i).standardBasis ht hu

variable (hY : ∀ i, (Y i).IsStandard) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

/-- The members of the basis of the total module are those of the bases of the summands. -/
lemma totalBasis_apply [DecidableEq ι] (k : Σ i, (Y i).standardIndexSet) :
    totalBasis hY ht hu k = Pi.single k.1 ((hY k.1).standardBasis ht hu k.2) :=
  Pi.basis_apply _ k

/-- The components of the members of the basis of the total module. -/
lemma coe_totalBasis_apply [DecidableEq ι] (k : Σ i, (Y i).standardIndexSet) (j : ι) :
    (totalBasis hY ht hu k j : KLRWAlg θ P ⧸ standardIdeal θ (Y j)) =
      if k.1 = j then Submodule.Quotient.mk (standardMorph θ (Y j) k.2.1) else 0 := by
  rw [totalBasis_apply]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, (hY k.1).coe_standardBasis_apply]
  · rw [Pi.single_eq_of_ne' h, Submodule.coe_zero]

/-- An element of the span of the basis elements at `Z` is a combination of those basis elements
in the summands where it has a component that is not zero. -/
lemma mem_span_totalBasis_and_of_apply_ne_zero {Z : KLRWObject P} {p : ι → Prop}
    {x : (i : ι) → standardModule θ (Y i)}
    (hx : x ∈ Submodule.span S (totalBasis hY ht hu '' {k | k.2.1.1 = Z}))
    (hp : ∀ j, x j ≠ 0 → p j) :
    x ∈ Submodule.span S (totalBasis hY ht hu '' {k | k.2.1.1 = Z ∧ p k.1}) := by
  rw [Module.Basis.mem_span_image] at hx ⊢
  refine fun k hk => ⟨hx hk, hp _ fun h0 => Finsupp.mem_support_iff.1 hk ?_⟩
  exact (Pi.basis_repr _ x k).trans (by rw [h0, LinearEquiv.map_zero, Finsupp.zero_apply])

/-- **The endomorphism on the basis.** The component `j` of the image of the basis element of
`c` in the summand `i` is the class of `standardMorph θ (Y i) c * m i j`. -/
theorem coe_totalMap_totalBasis {m : ι → ι → KLRWAlg θ P}
    (hm : ∀ i j, m i j ∈ klrwHom θ (Y j) (Y i))
    (hN : ∀ i j, standardIdeal θ (Y i) ≤ Submodule.comap
      (LinearMap.toSpanSingleton (KLRWAlg θ P) (KLRWAlg θ P) (m i j)) (standardIdeal θ (Y j)))
    (i : ι) (c : (Y i).standardIndexSet) (j : ι) :
    (totalMap hm hN (totalBasis hY ht hu ⟨i, c⟩) j : KLRWAlg θ P ⧸ standardIdeal θ (Y j)) =
      Submodule.Quotient.mk (standardMorph θ (Y i) c.1 * m i j) := by
  classical
  rw [totalBasis_apply]
  exact coe_totalMap_single hm hN ((hY i).coe_standardBasis_apply ht hu c) j

/-- The idempotent of `Z` fixes the elements of the basis of the total module that end at `Z`, and
it kills the other ones. -/
theorem idemMorph_smul_totalBasis (Z : KLRWObject P) (k : Σ i, (Y i).standardIndexSet) :
    idemMorph θ Z • totalBasis hY ht hu k =
      if k.2.1.1 = Z then totalBasis hY ht hu k else 0 := by
  classical
  rw [totalBasis_apply, ← Pi.single_smul, idemMorph_smul_standardBasis]
  split_ifs
  · rfl
  · exact Pi.single_zero _

/-- The idempotent of `Z` maps the total module into the span of the elements of the basis that
end at `Z`. -/
theorem idemMorph_smul_mem_span_totalBasis (Z : KLRWObject P)
    (x : (i : ι) → standardModule θ (Y i)) :
    idemMorph θ Z • x ∈ Submodule.span S (totalBasis hY ht hu '' {k | k.2.1.1 = Z}) := by
  induction (totalBasis hY ht hu).mem_span x using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, rfl⟩ := h
    rw [idemMorph_smul_totalBasis]
    split_ifs with hk
    · exact Submodule.subset_span ⟨k, hk, rfl⟩
    · exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul s _ _ hx => rw [smul_comm]; exact Submodule.smul_mem _ s hx

/-- The span of the elements of the basis that end at `Z` consists of the elements that the
idempotent of `Z` fixes. -/
lemma mem_span_totalBasis_iff (Z : KLRWObject P) (x : (i : ι) → standardModule θ (Y i)) :
    x ∈ Submodule.span S (totalBasis hY ht hu '' {k | k.2.1.1 = Z}) ↔ idemMorph θ Z • x = x := by
  refine ⟨fun hx => ?_, fun hx => hx ▸ idemMorph_smul_mem_span_totalBasis hY ht hu Z x⟩
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k, hk, rfl⟩ := h
    exact (idemMorph_smul_totalBasis hY ht hu Z k).trans (ite_eq_left hk)
  | zero => exact smul_zero _
  | add _ _ _ _ hx hy => rw [smul_add, hx, hy]
  | smul s _ _ hx => rw [smul_comm, hx]

/-- **Reduction to one target state.** Let `K` and `R` be `A`-submodules of the total module. If
`R` contains the elements of `K` that are combinations of basis elements ending at one state `Z`,
for every `Z`, then `R` contains `K`. -/
theorem le_of_forall_mem_span_totalBasis
    {K R : Submodule (KLRWAlg θ P) ((i : ι) → standardModule θ (Y i))}
    (h : ∀ Z, ∀ y ∈ K,
      y ∈ Submodule.span S (totalBasis hY ht hu '' {k | k.2.1.1 = Z}) → y ∈ R) : K ≤ R := by
  intro y hy
  rw [← sum_idemMorph_smul (θ := θ) (P := P) y]
  exact Submodule.sum_mem _ fun Z _ => h Z _ (K.smul_mem _ hy)
    (idemMorph_smul_mem_span_totalBasis hY ht hu Z y)

end TotalBasis

end KLRW
