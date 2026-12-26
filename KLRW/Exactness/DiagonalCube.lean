/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.Koszul

/-! # Cubes with diagonal edges

Let `β` be a finite linearly ordered set. A *cube* of modules has a module `M T` for every subset
`T` of `β` and a map `d b T : M (T ∪ {b}) → M T` for every `b ∉ T`. Its total differential is
`(D ξ) T = ∑_{b ∉ T} ± d b T (ξ (T ∪ {b}))`, with the sign `MvPolynomial.koszulSign b T`.

Suppose that all modules have bases with a common index set `J`, and that `d b T` sends the basis
element `j` to the basis element `j` if `ε j b` holds, and to `0` otherwise. Then the cube is the
direct sum over `j` of Koszul complexes of a sequence of zeros and ones. If every `j` has some `b`
with `ε j b`, all of them are contractible, and the total complex is exact
(`KLRW.exists_cubeDifferential_eq_of_diagonal`).
-/

@[expose] public section

namespace KLRW

open MvPolynomial (koszulSign koszulSign_mul_add koszulSign_mul_self)

variable {β : Type*} [LinearOrder β] [Fintype β]

/-- **Contraction of a Koszul complex of zeros and ones.** If the coefficient at `c` is one, every
cycle `f` is the boundary of the family `T ↦ ± f (T ∖ {c})` for `c ∈ T`, and `0` for `c ∉ T`. -/
lemma sum_koszulSign_smul_insert_eq {R : Type*} [AddCommGroup R] {ε : β → Prop} [DecidablePred ε]
    {c : β} (hc : ε c) {f : Finset β → R}
    (hf : ∀ T, ∑ b ∈ Tᶜ, koszulSign b T • (if ε b then f (insert b T) else 0) = 0)
    (T : Finset β) :
    ∑ b ∈ Tᶜ, koszulSign b T • (if ε b then
      (if c ∈ insert b T then koszulSign c ((insert b T).erase c) • f ((insert b T).erase c)
        else 0) else 0) = f T := by
  by_cases hcT : c ∈ T
  · obtain ⟨T', hcT', rfl⟩ : ∃ T', c ∉ T' ∧ insert c T' = T :=
      ⟨T.erase c, Finset.notMem_erase c T, Finset.insert_erase hcT⟩
    have h := congrArg (koszulSign c T' • ·) (hf T')
    rw [← Finset.insert_erase (Finset.mem_compl.2 hcT'),
      Finset.sum_insert (Finset.notMem_erase _ _), ite_eq_left hc, smul_zero, smul_add,
      smul_smul, koszulSign_mul_self, one_smul,
      ← Finset.compl_insert] at h
    rw [eq_neg_of_add_eq_zero_left h, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hbc, hbT⟩ : b ≠ c ∧ b ∉ T' := by simpa [not_or] using hb
    rw [Finset.insert_comm, ite_eq_left (Finset.mem_insert_self _ _),
      Finset.erase_insert (by simp [hbc.symm, hcT'])]
    split_ifs
    · rw [smul_smul, smul_smul, ← neg_smul]
      exact congrArg (· • _) (eq_neg_of_add_eq_zero_left (koszulSign_mul_add hbT hcT' hbc))
    · simp
  · rw [Finset.sum_eq_single_of_mem c (Finset.mem_compl.2 hcT) fun b _ hbc => ?_]
    · rw [ite_eq_left hc, ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert hcT,
        smul_smul, koszulSign_mul_self, one_smul]
    · rw [ite_eq_right (c := c ∈ insert b T) (by simp [Ne.symm hbc, hcT]),
        ite_self, smul_zero]

variable {S J : Type*} [CommRing S] {M : Finset β → Type*} [∀ T, AddCommGroup (M T)]
  [∀ T, Module S (M T)]

/-- The total differential of a cube of modules: `(D ξ) T = ∑_{b ∉ T} ± d b T (ξ (T ∪ {b}))`, with
the Koszul signs. The maps `d b T` with `b ∈ T` are not used. -/
def cubeDifferential (d : ∀ b T, M (insert b T) →ₗ[S] M T) (ξ : ∀ T, M T) (T : Finset β) : M T :=
  ∑ b ∈ Tᶜ, koszulSign b T • d b T (ξ (insert b T))

section Diagonal

variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] [Module S M] [Module S M']

/-- A coordinate of a linear map that is diagonal with entries zero and one, as a linear form. -/
lemma lapply_comp_repr_comp_of_diagonal (B : Module.Basis J S M) (B' : Module.Basis J S M')
    {φ : M →ₗ[S] M'} {p : J → Prop} [DecidablePred p]
    (h : ∀ j, φ (B j) = if p j then B' j else 0) (j : J) :
    Finsupp.lapply j ∘ₗ B'.repr.toLinearMap ∘ₗ φ =
      if p j then Finsupp.lapply j ∘ₗ B.repr.toLinearMap else 0 := by
  refine B.ext fun i => ?_
  by_cases hij : i = j
  · subst hij
    by_cases hi : p i <;> simp [h, hi]
  · by_cases hi : p i <;> by_cases hj : p j <;> simp [h, hi, hj, hij]

/-- The coordinates of a linear map that is diagonal with entries zero and one. -/
lemma repr_apply_of_diagonal (B : Module.Basis J S M) (B' : Module.Basis J S M') {φ : M →ₗ[S] M'}
    {p : J → Prop} [DecidablePred p] (h : ∀ j, φ (B j) = if p j then B' j else 0) (x : M) (j : J) :
    B'.repr (φ x) j = if p j then B.repr x j else 0 := by
  refine (LinearMap.congr_fun (lapply_comp_repr_comp_of_diagonal B B' h j) x).trans ?_
  split_ifs <;> rfl

omit [LinearOrder β] [Fintype β] in
/-- The coordinate `j` of a sum over `b` of vectors with coordinates in the fibres `c j = b`. -/
lemma repr_sum_smul_symm_filter [DecidableEq β] (B : Module.Basis J S M) (c : J → β) (T : Finset β)
    (z : β → ℤ) (v : β → J →₀ S) (j : J) :
    B.repr (∑ b ∈ T, z b • B.repr.symm ((v b).filter (c · = b))) j =
      if c j ∈ T then z (c j) • v (c j) j else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.filter_apply, Finset.sum_ite_eq]

end Diagonal

/-- The coordinates of the total differential of a cube with diagonal edges. -/
lemma repr_cubeDifferential (B : ∀ T, Module.Basis J S (M T))
    {d : ∀ b T, M (insert b T) →ₗ[S] M T} {ε : J → β → Prop} [∀ j, DecidablePred (ε j)]
    (hd : ∀ b T, b ∉ T → ∀ j, d b T (B (insert b T) j) = if ε j b then B T j else 0)
    (ξ : ∀ T, M T) (T : Finset β) (j : J) :
    (B T).repr (cubeDifferential d ξ T) j =
      ∑ b ∈ Tᶜ, koszulSign b T • if ε j b then (B (insert b T)).repr (ξ (insert b T)) j else 0 := by
  classical
  rw [cubeDifferential, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_zsmul, Finsupp.smul_apply]
  rw [repr_apply_of_diagonal _ _ (hd b T (Finset.mem_compl.1 hb))]

/-- **A cube with diagonal edges is exact**, if every basis index `j` has an edge direction `b`
in which the edges are the identity. -/
theorem exists_cubeDifferential_eq_of_diagonal (B : ∀ T, Module.Basis J S (M T))
    {d : ∀ b T, M (insert b T) →ₗ[S] M T} {ε : J → β → Prop} [∀ j, DecidablePred (ε j)]
    (hd : ∀ b T, b ∉ T → ∀ j, d b T (B (insert b T) j) = if ε j b then B T j else 0)
    (hε : ∀ j, ∃ b, ε j b) {ξ : ∀ T, M T} (hξ : cubeDifferential d ξ = 0) :
    ∃ η : ∀ T, M T, cubeDifferential d η = ξ := by
  classical
  choose c hc using hε
  refine ⟨fun T => ∑ b ∈ T, koszulSign b (T.erase b) • (B T).repr.symm
    (((B (T.erase b)).repr (ξ (T.erase b))).filter (c · = b)),
    funext fun T => (B T).ext_elem fun j => ?_⟩
  rw [repr_cubeDifferential B hd]
  simp only [repr_sum_smul_symm_filter]
  refine sum_koszulSign_smul_insert_eq (hc j) (f := fun T => (B T).repr (ξ T) j) (fun T => ?_) T
  rw [← repr_cubeDifferential B hd, hξ, Pi.zero_apply, map_zero, Finsupp.zero_apply]

end KLRW
