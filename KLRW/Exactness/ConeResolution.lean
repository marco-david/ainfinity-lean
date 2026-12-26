/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Algebra
public import KLRW.Exactness.DegreeZero

/-!
# Resolutions built as iterated cones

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
the KLRW algebra.

## Main definitions

* `KLRW.IsTriangular`: every nonzero component strictly lowers the rank.
* `KLRW.rankProj`: the projection of tuples onto an interval.
* `KLRW.leftModuleOn`, `KLRW.leftDOn`: the terms and the differential of the subquotient complex.
* `KLRW.IsResolutionOn`: the subquotient complex on an interval is a resolution.
* `KLRW.idemQuotientResolution`: the resolution of `A e_X / I` given by a complex with one
  generator.

## Main statements

* `KLRW.isResolutionOn_bot`: an interval of summands of the same degree.
* `KLRW.IsResolutionOn.cone`: the cone lemma.
* `KLRW.IsResolutionOn.directSum`: direct sums.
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
variable {N N' Ns Nt : Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}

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
  obtain ⟨w, hw, hwz⟩ := hs.exact n hn _ hzs (by
    rw [← hT.leftDOn_eq_of_mem h₁ h₂ hzs, map_sub, hd,
      hT.leftDOn_leftDOn fun _ ha => apply_eq_zero_of_mem_leftModuleOn hyu (by omega), sub_zero])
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
      (Ns.comap (rankProj rank lo mid) ⊓ Nt.comap (rankProj rank mid hi)) where
  le_deg a ha ha' := by
    by_cases h : rank a < mid
    · exact hs.le_deg a ha h
    · exact ht.le_deg a (by omega) ha'
  exact n hn x hx hd := by
    refine hs.exists_leftDOn_eq_of_rankProj hT h₁ h₂ hn hx hd ?_
    refine ht.exact n hn _ (rankProj_mem_leftModuleOn hx.1) ?_
    rw [hT.leftDOn_rankProj_of_mem hx, ← rankProj_leftDOn h₁ le_rfl, hd, map_zero]
  boundary x hx := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap, rankProj_leftDOn le_rfl h₂,
        rankProj_leftDOn h₁ le_rfl, ← leftDOn_rankProj_of_forall_eq_zero h₁ h₂ h hw,
        ← hT.leftDOn_rankProj_of_mem hw]
      exact ⟨hs.leftDOn_mem (rankProj_mem_leftModuleOn hw.1),
        ht.leftDOn_mem (rankProj_mem_leftModuleOn hw.1)⟩
    · rintro ⟨hxs, hxt⟩
      obtain ⟨w, hw, hwx⟩ := (hs.boundary _ (rankProj_mem_leftModuleOn hx.1)).2 hxs
      obtain ⟨y, hy, hyx⟩ := (ht.boundary _ (rankProj_mem_leftModuleOn hx.1)).2 hxt
      refine ⟨w + y, add_mem (leftModuleOn_mono le_rfl h₂ hw) (leftModuleOn_mono h₁ le_rfl hy), ?_⟩
      rw [map_add, hT.leftDOn_eq_of_mem h₁ h₂ hw, hwx, ← leftDOn_add_leftDOn h₁ h₂ y, hyx,
        leftDOn_eq_zero_of_forall_eq_zero h hy, zero_add, rankProj_add_rankProj_of_mem h₁ h₂ hx]

/-! ### The complex of all summands -/

section All

variable (hres : IsResolutionOn T rank 0 hi 0 N) (hall : ∀ a, rank a < hi)

/-- If the interval contains all summands, its terms are the modules `P_n`. -/
lemma _root_.KLRW.leftModuleOn_eq_leftModule (hall : ∀ a, rank a < hi) (n : ℕ) :
    leftModuleOn T rank 0 hi n = leftModule T n :=
  le_antisymm inf_le_left fun _ hx => ⟨hx, fun a ha => (ha ⟨Nat.zero_le _, hall a⟩).elim⟩

/-- If the interval contains all summands, its differential is the differential of `T`. -/
lemma _root_.KLRW.leftDOn_eq_leftD (hall : ∀ a, rank a < hi) : leftDOn T rank 0 hi = leftD T :=
  LinearMap.ext fun _ => rankProj_eq_self fun a ha => (ha ⟨Nat.zero_le _, hall a⟩).elim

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

/-! ### One generator -/

section OneGenerator

variable (T) in
/-- The map `P_0 → A e_X / I` that sends a tuple to the class of its component at the summand `v`,
whose object is `X` and whose idempotent is the identity. -/
noncomputable def idemQuotientEval {v : T.ι} (hv : T.idem v = 𝟙 _) (I : Ideal (KLRWAlg θ P)) :
    leftModule T 0 →ₗ[KLRWAlg θ P] Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ (T.obj v).toKLRWObject) : KLRWAlg θ P ⧸ I)} :=
  (I.mkQ ∘ₗ LinearMap.proj (φ := fun _ => KLRWAlg θ P) v ∘ₗ
    (leftModule T 0).subtype).codRestrict _ fun x =>
      mk_mem_span_mk_idemMorph I (leftIdem_eq_idemMorph hv ▸ x.2.1 v)

variable {v : T.ι} (hv : T.idem v = 𝟙 _) {I : Ideal (KLRWAlg θ P)}

lemma idemQuotientEval_eq_zero_iff (x : leftModule T 0) :
    idemQuotientEval T hv I x = 0 ↔ x.1 v ∈ I :=
  Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero I)

/-- If `v` has degree `0`, the map from `P_0` to the module `A e_X / I` is surjective. -/
theorem idemQuotientEval_surjective (hdeg : T.deg v = 0) :
    Function.Surjective (idemQuotientEval T hv I) := by
  classical
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := (mem_span_mk_idemMorph_iff I).1 hy
  have hmem := single_mem_leftModule (T := T) (a := v) (c := x) (by rwa [leftIdem_eq_idemMorph hv])
  refine ⟨⟨Pi.single v x, hdeg ▸ hmem⟩, Subtype.ext ?_⟩
  exact congrArg I.mkQ (Pi.single_eq_same (M := fun _ => KLRWAlg θ P) v x)

/-- The kernel of the map from `P_0` to the module `A e_X / I` is the image of the first
differential, if the complex is a resolution whose boundaries of degree `0` are the tuples with
component in `I`. -/
theorem ker_idemQuotientEval {hi : ℕ} (hall : ∀ a, rank a < hi)
    (hres : IsResolutionOn T rank 0 hi 0 (Submodule.comap (LinearMap.proj v) I)) :
    LinearMap.ker (idemQuotientEval T hv I) = LinearMap.range (leftDRestrict T 0) := by
  ext x
  rw [LinearMap.mem_ker, idemQuotientEval_eq_zero_iff]
  refine (hres.exists_leftD_eq_iff hall x.1 x.2).symm.trans ⟨?_, ?_⟩
  · exact fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, Subtype.ext h⟩
  · exact fun ⟨w, h⟩ => ⟨w.1, w.2, congrArg Subtype.val h⟩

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
