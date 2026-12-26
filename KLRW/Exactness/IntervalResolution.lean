/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule

/-! # Subquotient complexes on intervals of a rank function, and resolutions on them

Let `T` be an `IdempotentSumComplex` in the KLRW category, with algebra `A = KLRWAlg θ P` and the
complex of projective left modules `P_n = leftModule T n ⊆ T.ι → A`
(`KLRW/Exactness/LeftModule.lean`). Let `rank : T.ι → ℕ` be a function such that every nonzero
component of the differential strictly lowers the rank (`IsTriangular`). Then the summands of rank
less than a given bound form a subcomplex, and the summands with rank in an *interval* `[lo, hi)`
form a subquotient complex, with the differential `leftDOn T rank lo hi`. The structure
`IsResolutionOn T rank lo hi k N` says that this subquotient is a resolution that starts in degree
`k`, with boundaries `N` in degree `k`.

Cones and direct sums of such resolutions are in `KLRW/Exactness/ConeResolution.lean`. This file
uses no relations of the KLRW algebra.

## Main definitions

* `KLRW.IsTriangular`: every nonzero component strictly lowers the rank.
* `KLRW.rankProj`: the projection of tuples onto an interval.
* `KLRW.leftModuleOn`, `KLRW.leftDOn`: the terms and the differential of the subquotient complex.
* `KLRW.IsResolutionOn`: the subquotient complex on an interval is a resolution.

## Main statements

* `KLRW.isResolutionOn_bot`: an interval of summands of the same degree.
* `KLRW.IsResolutionOn.comap_of_forall_mem`: transfer along a chain map with a section.
* `KLRW.IsResolutionOn.exists_leftD_eq`, `KLRW.IsResolutionOn.exists_leftD_eq_iff`: a resolution on
  an interval that contains all summands is a resolution by the modules `P_n`.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

/-! ### The projection onto an interval -/

section RankProj

variable {ι A : Type*} [Semiring A] (rank : ι → ℕ) {lo mid hi a b : ℕ}

/-- The projection of the tuples `ι → A` onto the interval `[lo, hi)` of a rank function: the
components at the indices of rank outside the interval are replaced by zero. -/
def rankProj (lo hi : ℕ) : (ι → A) →ₗ[A] (ι → A) where
  toFun x i := if lo ≤ rank i ∧ rank i < hi then x i else 0
  map_add' x y := funext fun i => by by_cases h : lo ≤ rank i ∧ rank i < hi <;> simp [h]
  map_smul' c x := funext fun i => by by_cases h : lo ≤ rank i ∧ rank i < hi <;> simp [h]

variable {rank}

lemma rankProj_apply (x : ι → A) (i : ι) :
    rankProj rank lo hi x i = if lo ≤ rank i ∧ rank i < hi then x i else 0 := rfl

lemma rankProj_apply_of_mem (x : ι → A) {i : ι} (h : lo ≤ rank i ∧ rank i < hi) :
    rankProj rank lo hi x i = x i := ite_eq_left h

lemma rankProj_apply_of_notMem (x : ι → A) {i : ι} (h : ¬(lo ≤ rank i ∧ rank i < hi)) :
    rankProj rank lo hi x i = 0 := ite_eq_right h

/-- A tuple that vanishes outside an interval is its projection onto the interval. -/
lemma rankProj_eq_self {x : ι → A} (hx : ∀ i, ¬(lo ≤ rank i ∧ rank i < hi) → x i = 0) :
    rankProj rank lo hi x = x := by
  ext i
  by_cases h : lo ≤ rank i ∧ rank i < hi
  · exact rankProj_apply_of_mem x h
  · rw [rankProj_apply_of_notMem x h, hx i h]

/-- A tuple that vanishes on an interval has projection zero. -/
lemma rankProj_eq_zero {x : ι → A} (hx : ∀ i, lo ≤ rank i → rank i < hi → x i = 0) :
    rankProj rank lo hi x = 0 := by
  ext i
  by_cases h : lo ≤ rank i ∧ rank i < hi
  · rw [rankProj_apply_of_mem x h, hx i h.1 h.2, Pi.zero_apply]
  · exact rankProj_apply_of_notMem x h

/-- The projection onto a smaller interval factors through the projection onto a larger one. -/
lemma rankProj_rankProj_of_le (h₁ : lo ≤ a) (h₂ : b ≤ hi) (x : ι → A) :
    rankProj rank a b (rankProj rank lo hi x) = rankProj rank a b x := by
  ext i
  by_cases h : a ≤ rank i ∧ rank i < b
  · rw [rankProj_apply_of_mem _ h, rankProj_apply_of_mem _ h, rankProj_apply_of_mem _ (by omega)]
  · rw [rankProj_apply_of_notMem _ h, rankProj_apply_of_notMem _ h]

/-- The projection onto `[lo, hi)` is the sum of the projections onto `[lo, mid)` and
`[mid, hi)`. -/
lemma rankProj_add_rankProj (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (x : ι → A) :
    rankProj rank lo mid x + rankProj rank mid hi x = rankProj rank lo hi x := by
  ext i
  rw [Pi.add_apply, rankProj_apply, rankProj_apply, rankProj_apply]
  split_ifs <;> first | omega | simp

end RankProj

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable (T : IdempotentSumComplex (KLRWCat θ P)) (rank : T.ι → ℕ)

/-! ### The subquotient complex on an interval -/

/-- The differential of `T` is triangular for the function `rank`: every nonzero component strictly
lowers the rank. Then the summands of rank less than a given bound form a subcomplex. -/
def IsTriangular : Prop := ∀ a b, rank a ≤ rank b → leftComponent T a b = 0

/-- The term of degree `n` of the subquotient complex on the interval `[lo, hi)`: the tuples of
`P_n` that vanish outside the interval. -/
def leftModuleOn (lo hi n : ℕ) : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P) :=
  leftModule T n ⊓
    Submodule.pi {a | ¬(lo ≤ rank a ∧ rank a < hi)} fun _ => (⊥ : Submodule (KLRWAlg θ P) _)

/-- The differential of `T` followed by the projection onto the interval `[lo, hi)`. On the tuples
of the interval it is the differential of the subquotient complex; on the tuples of an interval
above, it is the part of the differential that goes into `[lo, hi)`. -/
noncomputable def leftDOn (lo hi : ℕ) :
    (T.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (T.ι → KLRWAlg θ P) :=
  rankProj rank lo hi ∘ₗ leftD T

/-- The summands of `T` with rank in `[lo, hi)` form a resolution: they have degree at least `k`,
the subquotient complex is exact in the degrees above `k`, and its boundaries of degree `k` are the
tuples in `N`. -/
structure IsResolutionOn (lo hi k : ℕ) (N : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)) :
    Prop where
  /-- The summands of the interval have degree at least `k`. -/
  le_deg : ∀ a, lo ≤ rank a → rank a < hi → k ≤ T.deg a
  /-- Every cycle of degree above `k` is a boundary. -/
  exact : ∀ n, k < n → ∀ x ∈ leftModuleOn T rank lo hi n, leftDOn T rank lo hi x = 0 →
    ∃ w ∈ leftModuleOn T rank lo hi (n + 1), leftDOn T rank lo hi w = x
  /-- The boundaries of degree `k` are the elements of `N`. -/
  boundary : ∀ x ∈ leftModuleOn T rank lo hi k,
    (∃ w ∈ leftModuleOn T rank lo hi (k + 1), leftDOn T rank lo hi w = x) ↔ x ∈ N

variable {T rank} {lo mid hi n k : ℕ} {x : T.ι → KLRWAlg θ P}
variable {N N' : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}

lemma mem_leftModuleOn_iff : x ∈ leftModuleOn T rank lo hi n ↔
    x ∈ leftModule T n ∧ ∀ a, ¬(lo ≤ rank a ∧ rank a < hi) → x a = 0 := Iff.rfl

lemma apply_eq_zero_of_mem_leftModuleOn (hx : x ∈ leftModuleOn T rank lo hi n) {a : T.ι}
    (ha : ¬(lo ≤ rank a ∧ rank a < hi)) : x a = 0 := hx.2 a ha

lemma leftDOn_apply (x : T.ι → KLRWAlg θ P) :
    leftDOn T rank lo hi x = rankProj rank lo hi (leftD T x) := rfl

/-- The projection onto an interval preserves the degree. -/
lemma rankProj_mem_leftModule (hx : x ∈ leftModule T n) :
    rankProj rank lo hi x ∈ leftModule T n :=
  ⟨fun a => by rw [rankProj_apply, ite_mul, zero_mul, hx.1 a],
    fun a ha => by rw [rankProj_apply, hx.2 a ha, ite_self]⟩

lemma rankProj_mem_leftModuleOn (hx : x ∈ leftModule T n) :
    rankProj rank lo hi x ∈ leftModuleOn T rank lo hi n :=
  ⟨rankProj_mem_leftModule hx, fun _ ha => rankProj_apply_of_notMem x ha⟩

lemma rankProj_of_mem_leftModuleOn (hx : x ∈ leftModuleOn T rank lo hi n) :
    rankProj rank lo hi x = x := rankProj_eq_self hx.2

/-- The terms on a smaller interval are contained in the terms on a larger one. -/
lemma leftModuleOn_mono {lo' hi' : ℕ} (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    leftModuleOn T rank lo hi n ≤ leftModuleOn T rank lo' hi' n :=
  fun _ hx => ⟨hx.1, fun _ ha =>
    apply_eq_zero_of_mem_leftModuleOn hx fun h => ha (by omega)⟩

/-- A tuple of the term on `[lo, hi)` is the sum of its projections onto `[lo, mid)` and
`[mid, hi)`. -/
lemma rankProj_add_rankProj_of_mem (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (hx : x ∈ leftModuleOn T rank lo hi n) :
    rankProj rank lo mid x + rankProj rank mid hi x = x :=
  (rankProj_add_rankProj h₁ h₂ x).trans (rankProj_of_mem_leftModuleOn hx)

/-- The differential of an interval lowers the degree by one. -/
lemma leftDOn_mem_leftModuleOn (hx : x ∈ leftModule T (n + 1)) :
    leftDOn T rank lo hi x ∈ leftModuleOn T rank lo hi n :=
  rankProj_mem_leftModuleOn (leftD_mem_leftModule hx)

/-- If the interval has no summands of degree `n`, its term of degree `n` is zero. -/
lemma eq_zero_of_mem_leftModuleOn (hx : x ∈ leftModuleOn T rank lo hi n)
    (h : ∀ a, lo ≤ rank a → rank a < hi → T.deg a ≠ n) : x = 0 := by
  ext a
  by_cases ha : lo ≤ rank a ∧ rank a < hi
  · exact hx.1.2 a (h a ha.1 ha.2)
  · exact hx.2 a ha

/-- If the interval `[mid, hi)` has no summands of degree `n`, the tuples of degree `n` on
`[lo, hi)` vanish outside `[lo, mid)`. -/
lemma mem_leftModuleOn_of_forall_deg_ne (hx : x ∈ leftModuleOn T rank lo hi n)
    (h : ∀ a, mid ≤ rank a → rank a < hi → T.deg a ≠ n) : x ∈ leftModuleOn T rank lo mid n := by
  refine ⟨hx.1, fun a (ha : ¬(lo ≤ rank a ∧ rank a < mid)) => ?_⟩
  by_cases ha' : mid ≤ rank a ∧ rank a < hi
  · exact hx.1.2 a (h a ha'.1 ha'.2)
  · exact apply_eq_zero_of_mem_leftModuleOn hx (by omega)

/-- The projection of the differential of `[lo, hi)` onto a smaller interval. -/
lemma rankProj_leftDOn {a b : ℕ} (h₁ : lo ≤ a) (h₂ : b ≤ hi) (x : T.ι → KLRWAlg θ P) :
    rankProj rank a b (leftDOn T rank lo hi x) = leftDOn T rank a b x :=
  rankProj_rankProj_of_le h₁ h₂ _

/-- The two parts of the differential of `[lo, hi)`. -/
lemma leftDOn_add_leftDOn (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (x : T.ι → KLRWAlg θ P) :
    leftDOn T rank lo mid x + leftDOn T rank mid hi x = leftDOn T rank lo hi x :=
  rankProj_add_rankProj h₁ h₂ _

/-- If the summands of `[mid, hi)` have degree above `n`, the differential of `[lo, hi)` from degree
`n + 1` to `n` has only components in `[lo, mid)`. -/
lemma leftDOn_eq_of_forall_lt_deg (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (h : ∀ a, mid ≤ rank a → rank a < hi → n + 1 ≤ T.deg a) (hx : x ∈ leftModule T (n + 1)) :
    leftDOn T rank lo hi x = leftDOn T rank lo mid x := by
  rw [← leftDOn_add_leftDOn h₁ h₂, eq_zero_of_mem_leftModuleOn (leftDOn_mem_leftModuleOn hx)
    fun a ha ha' => (Nat.lt_of_succ_le (h a ha ha')).ne', add_zero]

/-- If there are no components from `[mid, hi)` to `[lo, mid)`, the differential of `[lo, mid)`
vanishes on the tuples of `[mid, hi)`. -/
lemma leftDOn_eq_zero_of_forall_eq_zero
    (h : ∀ a b, mid ≤ rank a → rank a < hi → lo ≤ rank b → rank b < mid → leftComponent T a b = 0)
    (hx : x ∈ leftModuleOn T rank mid hi n) : leftDOn T rank lo mid x = 0 :=
  rankProj_eq_zero fun b hb hb' => Finset.sum_eq_zero fun a _ => by
    by_cases ha : mid ≤ rank a ∧ rank a < hi
    · rw [h a b ha.1 ha.2 hb hb', mul_zero]
    · rw [apply_eq_zero_of_mem_leftModuleOn hx ha, zero_mul]

/-- If there are no components from `[mid, hi)` to `[lo, mid)`, the differential of `[lo, mid)`
only depends on the projection onto `[lo, mid)`. -/
lemma leftDOn_rankProj_of_forall_eq_zero (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (h : ∀ a b, mid ≤ rank a → rank a < hi → lo ≤ rank b → rank b < mid → leftComponent T a b = 0)
    (hx : x ∈ leftModuleOn T rank lo hi n) :
    leftDOn T rank lo mid (rankProj rank lo mid x) = leftDOn T rank lo mid x := by
  conv_rhs => rw [← rankProj_add_rankProj_of_mem h₁ h₂ hx, map_add,
    leftDOn_eq_zero_of_forall_eq_zero h (rankProj_mem_leftModuleOn hx.1), add_zero]

/-- A tuple of degree `n` on the interval `[lo, hi)` vanishes at the summands that are not of degree
`n` in the interval. -/
lemma apply_eq_zero_of_mem_leftModuleOn_of_not_and (hx : x ∈ leftModuleOn T rank lo hi n) {a : T.ι}
    (ha : ¬((lo ≤ rank a ∧ rank a < hi) ∧ T.deg a = n)) : x a = 0 := by
  by_cases h : T.deg a = n
  · exact apply_eq_zero_of_mem_leftModuleOn hx fun h' => ha ⟨h', h⟩
  · exact eq_zero_of_mem_leftModule hx.1 h

/-- The differential of a tuple of the interval `[lo, hi)` is its differential in the interval, if
there are no components from the interval to its complement. -/
lemma leftDOn_eq_leftD_of_forall_eq_zero
    (h : ∀ a b, lo ≤ rank a ∧ rank a < hi → ¬(lo ≤ rank b ∧ rank b < hi) → leftComponent T a b = 0)
    (hx : ∀ a, ¬(lo ≤ rank a ∧ rank a < hi) → x a = 0) : leftDOn T rank lo hi x = leftD T x :=
  rankProj_eq_self fun b hb => Finset.sum_eq_zero fun a _ => by
    by_cases ha : lo ≤ rank a ∧ rank a < hi
    · rw [h a b ha hb, mul_zero]
    · rw [hx a ha, zero_mul]

/-- If the interval contains all summands, its terms are the modules `P_n`. -/
lemma leftModuleOn_eq_leftModule (hall : ∀ a, rank a < hi) (n : ℕ) :
    leftModuleOn T rank 0 hi n = leftModule T n :=
  le_antisymm inf_le_left fun _ hx => ⟨hx, fun a ha => (ha ⟨Nat.zero_le _, hall a⟩).elim⟩

/-- If the interval contains all summands, its differential is the differential of `T`. -/
lemma leftDOn_eq_leftD (hall : ∀ a, rank a < hi) : leftDOn T rank 0 hi = leftD T :=
  LinearMap.ext fun _ => rankProj_eq_self fun a ha => (ha ⟨Nat.zero_le _, hall a⟩).elim

/-! ### Triangular differentials -/

namespace IsTriangular

variable (hT : IsTriangular T rank)
include hT

/-- The differential of a tuple of rank less than `hi` has rank less than `hi - 1`. -/
lemma leftD_apply_eq_zero (hx : ∀ a, hi ≤ rank a → x a = 0) {b : T.ι} (hb : hi ≤ rank b + 1) :
    leftD T x b = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : hi ≤ rank a
  · rw [hx a ha, zero_mul]
  · rw [hT a b (by omega), mul_zero]

/-- The differential of an interval vanishes on the tuples of rank less than the interval. -/
lemma leftDOn_eq_zero (hx : ∀ a, lo ≤ rank a → x a = 0) : leftDOn T rank lo hi x = 0 :=
  rankProj_eq_zero fun _ hb _ => hT.leftD_apply_eq_zero hx (by omega)

/-- The differential of `[mid, hi)` vanishes on the projection onto `[lo, mid)`. -/
lemma leftDOn_rankProj_eq_zero (x : T.ι → KLRWAlg θ P) :
    leftDOn T rank mid hi (rankProj rank lo mid x) = 0 :=
  hT.leftDOn_eq_zero fun _ ha => rankProj_apply_of_notMem x (by omega)

/-- On the tuples of rank less than `hi`, the differential of `[lo, hi)` only depends on the
projection onto `[lo, hi)`. -/
lemma leftDOn_rankProj (hx : ∀ a, hi ≤ rank a → x a = 0) :
    leftDOn T rank lo hi (rankProj rank lo hi x) = leftDOn T rank lo hi x := by
  refine (sub_eq_zero.1 ?_).symm
  rw [← map_sub]
  refine hT.leftDOn_eq_zero fun a ha => ?_
  by_cases h : rank a < hi
  · rw [Pi.sub_apply, rankProj_apply_of_mem x ⟨ha, h⟩, sub_self]
  · rw [Pi.sub_apply, rankProj_apply_of_notMem x (by omega), hx a (by omega), sub_self]

/-- The differential of `[lo, hi)` squares to zero on the tuples of rank less than `hi`. -/
theorem leftDOn_leftDOn (hx : ∀ a, hi ≤ rank a → x a = 0) :
    leftDOn T rank lo hi (leftDOn T rank lo hi x) = 0 := by
  rw [leftDOn_apply x, hT.leftDOn_rankProj fun b hb => hT.leftD_apply_eq_zero hx (by omega),
    leftDOn_apply, leftD_leftD, map_zero]

/-- On the tuples of `[lo, mid)`, the differentials of `[lo, hi)` and of `[lo, mid)` agree. -/
lemma leftDOn_eq_of_mem (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) (hx : x ∈ leftModuleOn T rank lo mid n) :
    leftDOn T rank lo hi x = leftDOn T rank lo mid x := by
  rw [← leftDOn_add_leftDOn h₁ h₂, hT.leftDOn_eq_zero (lo := mid) (hi := hi), add_zero]
  exact fun a ha => apply_eq_zero_of_mem_leftModuleOn hx (by omega)

/-- The differential of `[mid, hi)` only depends on the projection onto `[mid, hi)`. -/
lemma leftDOn_rankProj_of_mem (hx : x ∈ leftModuleOn T rank lo hi n) :
    leftDOn T rank mid hi (rankProj rank mid hi x) = leftDOn T rank mid hi x :=
  hT.leftDOn_rankProj fun _ ha => apply_eq_zero_of_mem_leftModuleOn hx (by omega)

/-- If a cycle `x` of `[lo, hi)` minus a boundary is a tuple of `[lo, mid)`, it is a cycle of
`[lo, mid)`. -/
lemma leftDOn_sub_leftDOn_eq_zero (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) {y : T.ι → KLRWAlg θ P}
    (hxy : x - leftDOn T rank lo hi y ∈ leftModuleOn T rank lo mid n)
    (hd : leftDOn T rank lo hi x = 0) (hy : ∀ a, hi ≤ rank a → y a = 0) :
    leftDOn T rank lo mid (x - leftDOn T rank lo hi y) = 0 := by
  rw [← hT.leftDOn_eq_of_mem h₁ h₂ hxy, map_sub, hd, hT.leftDOn_leftDOn hy, sub_zero]

end IsTriangular

/-! ### Resolutions on intervals -/

/-- **One degree.** If all summands of the interval have degree `k`, the interval is a resolution
with boundaries zero. -/
theorem isResolutionOn_bot (h : ∀ a, lo ≤ rank a → rank a < hi → T.deg a = k) :
    IsResolutionOn T rank lo hi k ⊥ where
  le_deg a ha ha' := (h a ha ha').ge
  exact n hn x hx _ := ⟨0, zero_mem _, by
    rw [map_zero, eq_zero_of_mem_leftModuleOn hx fun a ha ha' => (h a ha ha').trans_ne hn.ne]⟩
  boundary x _ := by
    refine ⟨?_, fun hx => ⟨0, zero_mem _, by rw [map_zero, (Submodule.mem_bot _).1 hx]⟩⟩
    rintro ⟨w, hw, rfl⟩
    rw [eq_zero_of_mem_leftModuleOn hw fun a ha ha' => (h a ha ha').trans_ne (by omega), map_zero]
    exact zero_mem _

namespace IsResolutionOn

/-- **Change of the boundaries.** Only the tuples of degree `k` on the interval matter in the
submodule `N` of boundaries. -/
theorem congr (h : IsResolutionOn T rank lo hi k N)
    (hN : ∀ x ∈ leftModuleOn T rank lo hi k, x ∈ N ↔ x ∈ N') : IsResolutionOn T rank lo hi k N' :=
  ⟨h.le_deg, h.exact, fun x hx => (h.boundary x hx).trans (hN x hx)⟩

/-- The boundaries of degree `k` are in `N`. -/
lemma leftDOn_mem (h : IsResolutionOn T rank lo hi k N)
    (hx : x ∈ leftModuleOn T rank lo hi (k + 1)) :
    leftDOn T rank lo hi x ∈ N :=
  (h.boundary _ (leftDOn_mem_leftModuleOn hx.1)).1 ⟨x, hx, rfl⟩

/-- **Transfer along a chain map with a section.** Let `f` and `g` be linear maps between the tuples
of two complexes that preserve the terms on an interval and commute there with the differentials,
with `f (g x) = x` on the terms of the second complex. If the interval of the first complex is a
resolution with boundaries `N`, then the interval of the second complex is a resolution, whose
boundaries are the tuples that `g` maps to `N`. -/
theorem comap_of_forall_mem {T' : IdempotentSumComplex (KLRWCat θ P)} {rank' : T'.ι → ℕ}
    (H : IsResolutionOn T rank lo hi k N)
    {f : (T.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (T'.ι → KLRWAlg θ P)}
    {g : (T'.ι → KLRWAlg θ P) →ₗ[KLRWAlg θ P] (T.ι → KLRWAlg θ P)}
    (hdeg : ∀ a, lo ≤ rank' a → rank' a < hi → k ≤ T'.deg a)
    (hf : ∀ n, ∀ x ∈ leftModuleOn T rank lo hi n, f x ∈ leftModuleOn T' rank' lo hi n)
    (hg : ∀ n, ∀ x ∈ leftModuleOn T' rank' lo hi n, g x ∈ leftModuleOn T rank lo hi n)
    (hfg : ∀ n, ∀ x ∈ leftModuleOn T' rank' lo hi n, f (g x) = x)
    (hfd : ∀ n, ∀ x ∈ leftModuleOn T rank lo hi n,
      leftDOn T' rank' lo hi (f x) = f (leftDOn T rank lo hi x))
    (hgd : ∀ n, ∀ x ∈ leftModuleOn T' rank' lo hi n,
      leftDOn T rank lo hi (g x) = g (leftDOn T' rank' lo hi x)) :
    IsResolutionOn T' rank' lo hi k (N.comap g) where
  le_deg := hdeg
  exact n hn x hx hd := by
    obtain ⟨w, hw, hwx⟩ := H.exact n hn _ (hg n x hx) (by rw [hgd n x hx, hd, map_zero])
    exact ⟨f w, hf _ w hw, by rw [hfd _ w hw, hwx, hfg n x hx]⟩
  boundary x hx := by
    rw [Submodule.mem_comap, ← H.boundary _ (hg k x hx)]
    exact ⟨fun ⟨w, hw, hwx⟩ => ⟨g w, hg _ w hw, by rw [hgd _ w hw, hwx]⟩,
      fun ⟨w, hw, hwx⟩ => ⟨f w, hf _ w hw, by rw [hfd _ w hw, hwx, hfg k x hx]⟩⟩

/-! ### The complex of all summands -/

section All

variable (hres : IsResolutionOn T rank 0 hi 0 N) (hall : ∀ a, rank a < hi)

include hres hall

/-- **Exactness in positive degrees.** If an interval that contains all summands is a resolution in
the degrees `≥ 0`, every cycle of the module `P_{n+1}` is a boundary. -/
theorem exists_leftD_eq (n : ℕ) (x : T.ι → KLRWAlg θ P) (hx : x ∈ leftModule T (n + 1))
    (hd : leftD T x = 0) : ∃ w ∈ leftModule T (n + 2), leftD T w = x := by
  simpa only [leftModuleOn_eq_leftModule hall, leftDOn_eq_leftD hall] using
    hres.exact (n + 1) n.succ_pos x (by rwa [leftModuleOn_eq_leftModule hall])
      (by rwa [leftDOn_eq_leftD hall])

/-- **Boundaries of degree zero.** If an interval that contains all summands is a resolution in the
degrees `≥ 0` with boundaries `N`, an element of `P_0` is a boundary if and only if it is in
`N`. -/
theorem exists_leftD_eq_iff (x : T.ι → KLRWAlg θ P) (hx : x ∈ leftModule T 0) :
    (∃ w ∈ leftModule T 1, leftD T w = x) ↔ x ∈ N := by
  simpa only [leftModuleOn_eq_leftModule hall, leftDOn_eq_leftD hall] using
    hres.boundary x (by rwa [leftModuleOn_eq_leftModule hall])

end All

end IsResolutionOn

end KLRW
