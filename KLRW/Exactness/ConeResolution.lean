/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Exactness.DegreeZero
public import KLRW.Exactness.DirectSumResolution
public import KLRW.Exactness.IntervalResolution

/-! # Resolutions built as iterated cones

Let `T` be an `IdempotentSumComplex` in the KLRW category, with algebra `A = KLRWAlg θ P` and the
complex of projective left modules `P_n = leftModule T n ⊆ T.ι → A`
(`KLRW/Exactness/LeftModule.lean`). Let `rank : T.ι → ℕ` be a function such that every nonzero
component of the differential strictly lowers the rank (`IsTriangular`). Then the summands of rank
less than a given bound form a subcomplex, and the summands with rank in an *interval* `[lo, hi)`
form a subquotient complex, with the differential `leftDOn T rank lo hi`.

The structure `IsResolutionOn T rank lo hi k N` says that this subquotient is a resolution that
starts in degree `k`, with boundaries `N` in degree `k`. For `lo ≤ mid ≤ hi`, the complex on
`[lo, hi)` is the mapping cone of the chain map given by the components from `[mid, hi)` to
`[lo, mid)`. The cone lemma (`IsResolutionOn.cone`) shows that it is a resolution, if the two parts
are and the chain map is injective on the homology of the lowest degree. Iterating it, a complex is
recognized as a resolution from its shape and its lowest components. This file uses no relations of
the KLRW algebra. The subquotient complexes and the structure `IsResolutionOn` are defined in
`KLRW/Exactness/IntervalResolution.lean`.

## Main definitions

* `KLRW.idemQuotientResolution`: the resolution of `A e_X / I` given by a complex with one
  generator.

## Main statements

* `KLRW.IsResolutionOn.cone`: the cone lemma.
* `KLRW.IsResolutionOn.directSum`: the direct sum of two adjacent intervals.
* `KLRW.ker_idemQuotientEval`: the kernel of the augmentation to `A e_X / I`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {lo mid hi n k : ℕ} {x : T.ι → KLRWAlg θ P}
variable {Ns Nt : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}

/-! ### Cones and direct sums -/

namespace IsResolutionOn

/-- Correcting a cycle of `[lo, hi)` by a boundary: if the part of a cycle `x` on `[mid, hi)` is the
boundary of a tuple of `[mid, hi)`, and `[lo, mid)` is a resolution, then `x` is a boundary. -/
lemma exists_leftDOn_eq_of_rankProj (hs : IsResolutionOn T rank lo mid k Ns)
    (hT : IsTriangular T rank) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (hn : k < n)
    (hx : x ∈ leftModuleOn T rank lo hi n) (hd : leftDOn T rank lo hi x = 0)
    (ht : ∃ y ∈ leftModuleOn T rank mid hi (n + 1),
      leftDOn T rank mid hi y = rankProj rank mid hi x) :
    ∃ w ∈ leftModuleOn T rank lo hi (n + 1), leftDOn T rank lo hi w = x := by
  obtain ⟨y, hy, hyx⟩ := ht
  have hyu := leftModuleOn_mono (T := T) h₁ le_rfl hy
  have hz := sub_mem hx (leftDOn_mem_leftModuleOn (rank := rank) (lo := lo) (hi := hi) hyu.1)
  have hzs : x - leftDOn T rank lo hi y ∈ leftModuleOn T rank lo mid n := by
    rw [← rankProj_add_rankProj_of_mem h₁ h₂ hz, map_sub (rankProj rank mid hi),
      rankProj_leftDOn h₁ le_rfl, hyx, sub_self, add_zero]
    exact rankProj_mem_leftModuleOn hz.1
  obtain ⟨w, hw, hwz⟩ := hs.exact n hn _ hzs <| hT.leftDOn_sub_leftDOn_eq_zero h₁ h₂ hzs hd
    fun _ ha => apply_eq_zero_of_mem_leftModuleOn hyu (by omega)
  refine ⟨y + w, add_mem hyu (leftModuleOn_mono le_rfl h₂ hw), ?_⟩
  rw [map_add, hT.leftDOn_eq_of_mem h₁ h₂ hw, hwz, add_sub_cancel]

/-- In the situation of the cone lemma, the part on `[mid, hi)` of a cycle of degree `k + 1` is in
the submodule of the boundaries of `[mid, hi)`. -/
lemma rankProj_mem_of_leftDOn_eq_zero (hs : IsResolutionOn T rank lo mid k Ns)
    (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (hinj : ∀ y ∈ leftModuleOn T rank mid hi (k + 1), leftDOn T rank lo mid y ∈ Ns → y ∈ Nt)
    (hx : x ∈ leftModuleOn T rank lo hi (k + 1)) (hd : leftDOn T rank lo hi x = 0) :
    rankProj rank mid hi x ∈ Nt := by
  refine hinj _ (rankProj_mem_leftModuleOn hx.1) ?_
  have h : leftDOn T rank lo mid x = 0 := by rw [← rankProj_leftDOn le_rfl h₂, hd, map_zero]
  rw [← rankProj_add_rankProj_of_mem h₁ h₂ hx, map_add] at h
  rw [eq_neg_of_add_eq_zero_right h]
  exact neg_mem (hs.leftDOn_mem (rankProj_mem_leftModuleOn hx.1))

/-- The boundaries of degree `k` of the cone. -/
lemma cone_boundary (hs : IsResolutionOn T rank lo mid k Ns)
    (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (ht : ∀ a, mid ≤ rank a → rank a < hi → k + 1 ≤ T.deg a)
    (hx : x ∈ leftModuleOn T rank lo hi k) :
    (∃ w ∈ leftModuleOn T rank lo hi (k + 1), leftDOn T rank lo hi w = x) ↔
      x ∈ Ns ⊔ (leftModuleOn T rank mid hi (k + 1)).map (leftDOn T rank lo mid) := by
  have hzero {y} (hy : y ∈ leftModule T (k + 1)) := leftDOn_eq_of_forall_lt_deg h₁ h₂ ht hy
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hzero hw.1, ← rankProj_add_rankProj_of_mem h₁ h₂ hw, map_add]
    exact Submodule.add_mem_sup (hs.leftDOn_mem (rankProj_mem_leftModuleOn hw.1))
      (Submodule.mem_map_of_mem (rankProj_mem_leftModuleOn hw.1))
  · intro h
    obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    have hzs := mem_leftModuleOn_of_forall_deg_ne ((Submodule.add_mem_iff_left _
      (leftModuleOn_mono le_rfl h₂ (leftDOn_mem_leftModuleOn hy.1))).1 hx)
      fun a ha ha' => (Nat.lt_of_succ_le (ht a ha ha')).ne'
    obtain ⟨w, hw, rfl⟩ := (hs.boundary z hzs).2 hz
    exact ⟨w + y, add_mem (leftModuleOn_mono le_rfl h₂ hw) (leftModuleOn_mono h₁ le_rfl hy), by
      rw [map_add, hzero hw.1, hzero hy.1]⟩

/-- **The cone lemma.** Let the differential of `T` be triangular and `lo ≤ mid ≤ hi`. Suppose that
the subcomplex on `[lo, mid)` is a resolution in the degrees `≥ k` with boundaries `Ns`, and the
quotient on `[mid, hi)` a resolution in the degrees `≥ k + 1` with boundaries `Nt`. The components
from `[mid, hi)` to `[lo, mid)` are a chain map; `hinj` says that it is injective on the homology of
the lowest degree. Then the complex on `[lo, hi)`, the cone of this chain map, is a resolution in
the degrees `≥ k`, and its boundaries are generated by `Ns` and the image of the chain map. -/
theorem cone (hT : IsTriangular T rank) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (hs : IsResolutionOn T rank lo mid k Ns) (ht : IsResolutionOn T rank mid hi (k + 1) Nt)
    (hinj : ∀ y ∈ leftModuleOn T rank mid hi (k + 1), leftDOn T rank lo mid y ∈ Ns → y ∈ Nt) :
    IsResolutionOn T rank lo hi k
      (Ns ⊔ (leftModuleOn T rank mid hi (k + 1)).map (leftDOn T rank lo mid)) where
  le_deg a ha ha' := by
    by_cases h : rank a < mid
    · exact hs.le_deg a ha h
    · exact (Nat.le_succ k).trans (ht.le_deg a (by omega) ha')
  exact n hn x hx hd := by
    refine hs.exists_leftDOn_eq_of_rankProj hT h₁ h₂ hn hx hd ?_
    have hxt := rankProj_mem_leftModuleOn (rank := rank) (lo := mid) (hi := hi) hx.1
    obtain rfl | hn' := eq_or_lt_of_le (Nat.succ_le_of_lt hn)
    · exact (ht.boundary _ hxt).2 (hs.rankProj_mem_of_leftDOn_eq_zero h₁ h₂ hinj hx hd)
    · refine ht.exact n hn' _ hxt ?_
      rw [hT.leftDOn_rankProj_of_mem hx, ← rankProj_leftDOn h₁ le_rfl, hd, map_zero]
  boundary _ hx := hs.cone_boundary h₁ h₂ ht.le_deg hx

/-- **Direct sums.** Suppose that the intervals `[lo, mid)` and `[mid, hi)` are resolutions in the
degrees `≥ k`, and that there are no components from `[mid, hi)` to `[lo, mid)`. Then the complex on
`[lo, hi)` is the direct sum of the two complexes. It is a resolution in the degrees `≥ k`, and a
tuple is a boundary if and only if its two projections are. -/
theorem directSum (hT : IsTriangular T rank) (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (hs : IsResolutionOn T rank lo mid k Ns) (ht : IsResolutionOn T rank mid hi k Nt)
    (h : ∀ a b, mid ≤ rank a → rank a < hi → lo ≤ rank b → rank b < mid →
      leftComponent T a b = 0) :
    IsResolutionOn T rank lo hi k
      (Ns.comap (rankProj rank lo mid) ⊓ Nt.comap (rankProj rank mid hi)) := by
  rw [show Ns.comap (rankProj rank lo mid) ⊓ Nt.comap (rankProj rank mid hi) =
    ⨅ b : Bool, (cond b Ns Nt).comap (rankProj rank (cond b lo mid) (cond b mid hi)) by
      rw [iInf_bool_eq]; rfl]
  refine isResolutionOn_iInf_comap_rankProj (los := fun b => cond b lo mid)
    (his := fun b => cond b mid hi) ?_ ?_ (fun a ha ha' => ?_) ?_ ?_
  · rintro (_ | _) <;> simp [h₁, h₂]
  · rintro (_ | _) (_ | _) hij <;> simp at hij ⊢
  · by_cases ham : rank a < mid
    · exact ⟨true, ha, ham⟩
    · exact ⟨false, not_lt.1 ham, ha'⟩
  · rintro (_ | _) (_ | _) hij a b ha ha' hb hb'
    exacts [(hij rfl).elim, h a b ha ha' hb hb', hT a b (ha'.le.trans hb), (hij rfl).elim]
  · rintro (_ | _)
    exacts [ht, hs]

end IsResolutionOn

/-! ### One generator -/

section OneGenerator

variable {v : T.ι} (hv : T.idem v = 𝟙 _) {I : Ideal (KLRWAlg θ P)}

/-- The kernel of the map from `P_0` to the module `A e_X / I` is the image of the first
differential, if the complex is a resolution whose boundaries of degree `0` are the tuples with
component in `I`. -/
theorem ker_idemQuotientEval {hi : ℕ} (hall : ∀ a, rank a < hi)
    (hres : IsResolutionOn T rank 0 hi 0 (Submodule.comap (LinearMap.proj v) I)) :
    LinearMap.ker (idemQuotientEval T hv I) = LinearMap.range (leftDRestrict T 0) := by
  ext x
  rw [LinearMap.mem_ker, idemQuotientEval_eq_zero_iff, mem_range_leftDRestrict_iff]
  exact (hres.exists_leftD_eq_iff hall x.1 x.2).symm

/-- **The resolution of `A e_X / I`.** Suppose that the summand `v` of `T` has degree `0`, object
`X` and the identity as idempotent, and that `T` is a resolution whose boundaries of degree `0` are
the tuples with component at `v` in the left ideal `I`. Then the complex of projective left modules
of `T` is a projective resolution of the module `A e_X / I`, the submodule of `A / I` generated by
the class of `e_X`. -/
noncomputable def idemQuotientResolution (hdeg : T.deg v = 0) {hi : ℕ} (hall : ∀ a, rank a < hi)
    (hres : IsResolutionOn T rank 0 hi 0 (Submodule.comap (LinearMap.proj v) I)) :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ (T.obj v).toKLRWObject) : KLRWAlg θ P ⧸ I)})) :=
  leftProjectiveResolutionOfSurjective T (idemQuotientEval T hv I) (hres.exists_leftD_eq hall)
    (idemQuotientEval_surjective hv hdeg) (ker_idemQuotientEval hv hall hres)

@[simp]
lemma idemQuotientResolution_complex (hdeg : T.deg v = 0) {hi : ℕ} (hall : ∀ a, rank a < hi)
    (hres : IsResolutionOn T rank 0 hi 0 (Submodule.comap (LinearMap.proj v) I)) :
    (idemQuotientResolution hv hdeg hall hres).complex = leftChainComplex T := rfl

end OneGenerator

end KLRW
