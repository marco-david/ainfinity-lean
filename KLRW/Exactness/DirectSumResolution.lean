/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.IntervalResolution

/-! # Direct sums of finite families of resolutions

Let `T` be an `IdempotentSumComplex` in the KLRW category with a rank function. Suppose that the
summands with rank in an interval `[lo, hi)` are covered by a finite family of disjoint intervals
`[los i, his i)`, and that there are no components between different intervals of the family. Then
the complex on `[lo, hi)` is the direct sum of the complexes on the intervals of the family. If each
of them is a resolution in the degrees `≥ k` (`KLRW.IsResolutionOn`), so is the complex on
`[lo, hi)`. The members of the family need no order, and the differential need not be triangular.
The case of two adjacent intervals is `KLRW.IsResolutionOn.directSum`
(`KLRW/Exactness/ConeResolution.lean`).

## Main statements

* `KLRW.exists_forall_rankProj_eq`: tuples on the intervals of the family are the projections of one
  tuple.
* `KLRW.isResolutionOn_iInf_comap_rankProj`: the direct sum of a finite family of resolutions.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ}
variable {κ : Type*} {los his : κ → ℕ} {lo hi n k : ℕ} {x y : T.ι → KLRWAlg θ P}

/-- **Gluing tuples.** A family of tuples of degree `n` on the intervals of a finite family of
disjoint intervals in `[lo, hi)` is the family of projections of one tuple on `[lo, hi)`. -/
lemma exists_forall_rankProj_eq [Finite κ] (hle : ∀ i, lo ≤ los i ∧ his i ≤ hi)
    (hdisj : ∀ i j, i ≠ j → his i ≤ los j ∨ his j ≤ los i) {w : κ → T.ι → KLRWAlg θ P}
    (hw : ∀ i, w i ∈ leftModuleOn T rank (los i) (his i) n) :
    ∃ y ∈ leftModuleOn T rank lo hi n, ∀ i, rankProj rank (los i) (his i) y = w i := by
  have := Fintype.ofFinite κ
  refine ⟨∑ i, w i, sum_mem fun i _ => leftModuleOn_mono (hle i).1 (hle i).2 (hw i), fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_) (by simp),
    rankProj_of_mem_leftModuleOn (hw j)]
  refine rankProj_eq_zero fun a ha ha' => apply_eq_zero_of_mem_leftModuleOn (hw i) fun h => ?_
  have := hdisj i j hij
  omega

/-- A tuple on `[lo, hi)` is determined by its projections, if the family covers the summands of
`[lo, hi)`. -/
lemma eq_of_forall_rankProj_eq
    (hcover : ∀ a, lo ≤ rank a → rank a < hi → ∃ i, los i ≤ rank a ∧ rank a < his i)
    (hx : x ∈ leftModuleOn T rank lo hi n) (hy : y ∈ leftModuleOn T rank lo hi n)
    (h : ∀ i, rankProj rank (los i) (his i) x = rankProj rank (los i) (his i) y) : x = y := by
  ext a
  by_cases ha : lo ≤ rank a ∧ rank a < hi
  · obtain ⟨i, hi⟩ := hcover a ha.1 ha.2
    simpa only [rankProj_apply_of_mem _ hi] using congrFun (h i) a
  · rw [hx.2 a ha, hy.2 a ha]

/-- If there are no components between different intervals of the family, the differential of
`[lo, hi)` commutes with the projections onto the intervals of the family. -/
lemma rankProj_leftDOn_eq_leftDOn_rankProj (hle : ∀ i, lo ≤ los i ∧ his i ≤ hi)
    (hcover : ∀ a, lo ≤ rank a → rank a < hi → ∃ i, los i ≤ rank a ∧ rank a < his i)
    (h0 : ∀ i j, i ≠ j → ∀ a b, los i ≤ rank a → rank a < his i → los j ≤ rank b →
      rank b < his j → leftComponent T a b = 0)
    (hx : x ∈ leftModuleOn T rank lo hi n) (i : κ) :
    rankProj rank (los i) (his i) (leftDOn T rank lo hi x) =
      leftDOn T rank (los i) (his i) (rankProj rank (los i) (his i) x) := by
  rw [rankProj_leftDOn (hle i).1 (hle i).2, ← sub_eq_zero, ← map_sub]
  refine rankProj_eq_zero fun b hb hb' => Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : los i ≤ rank a ∧ rank a < his i
  · rw [Pi.sub_apply, rankProj_apply_of_mem x ha, sub_self, zero_mul]
  rw [Pi.sub_apply, rankProj_apply_of_notMem x ha, sub_zero]
  by_cases ha' : lo ≤ rank a ∧ rank a < hi
  · obtain ⟨j, hj⟩ := hcover a ha'.1 ha'.2
    rw [h0 j i (fun h => ha (h ▸ hj)) a b hj.1 hj.2 hb hb', mul_zero]
  · rw [hx.2 a ha', zero_mul]

/-- A tuple on `[lo, hi)` is a boundary if all its projections onto the intervals of the family are
boundaries. -/
lemma exists_leftDOn_eq_of_forall_rankProj [Finite κ] (hle : ∀ i, lo ≤ los i ∧ his i ≤ hi)
    (hdisj : ∀ i j, i ≠ j → his i ≤ los j ∨ his j ≤ los i)
    (hcover : ∀ a, lo ≤ rank a → rank a < hi → ∃ i, los i ≤ rank a ∧ rank a < his i)
    (h0 : ∀ i j, i ≠ j → ∀ a b, los i ≤ rank a → rank a < his i → los j ≤ rank b →
      rank b < his j → leftComponent T a b = 0)
    (hx : x ∈ leftModuleOn T rank lo hi n)
    (h : ∀ i, ∃ w ∈ leftModuleOn T rank (los i) (his i) (n + 1),
      leftDOn T rank (los i) (his i) w = rankProj rank (los i) (his i) x) :
    ∃ w ∈ leftModuleOn T rank lo hi (n + 1), leftDOn T rank lo hi w = x := by
  choose w hw hwx using h
  obtain ⟨y, hy, hyw⟩ := exists_forall_rankProj_eq hle hdisj hw
  refine ⟨y, hy, eq_of_forall_rankProj_eq hcover (leftDOn_mem_leftModuleOn hy.1) hx fun i => ?_⟩
  rw [rankProj_leftDOn_eq_leftDOn_rankProj hle hcover h0 hy, hyw, hwx]

/-- **Direct sums of finite families.** Let the intervals `[los i, his i)` of a finite family be
disjoint, contained in `[lo, hi)`, and cover the summands of `[lo, hi)`. Suppose that there are no
components between different intervals of the family, and that each interval is a resolution in the
degrees `≥ k` with boundaries `N i`. Then `[lo, hi)` is a resolution in the degrees `≥ k`, and a
tuple is a boundary if and only if all its projections are. -/
theorem isResolutionOn_iInf_comap_rankProj [Finite κ] (hle : ∀ i, lo ≤ los i ∧ his i ≤ hi)
    (hdisj : ∀ i j, i ≠ j → his i ≤ los j ∨ his j ≤ los i)
    (hcover : ∀ a, lo ≤ rank a → rank a < hi → ∃ i, los i ≤ rank a ∧ rank a < his i)
    (h0 : ∀ i j, i ≠ j → ∀ a b, los i ≤ rank a → rank a < his i → los j ≤ rank b →
      rank b < his j → leftComponent T a b = 0)
    {N : κ → Submodule (KLRWAlg θ P) (T.ι → KLRWAlg θ P)}
    (h : ∀ i, IsResolutionOn T rank (los i) (his i) k (N i)) :
    IsResolutionOn T rank lo hi k (⨅ i, (N i).comap (rankProj rank (los i) (his i))) := by
  have hglue {n x} (hx : x ∈ leftModuleOn T rank lo hi n) :=
    exists_leftDOn_eq_of_forall_rankProj hle hdisj hcover h0 hx
  refine ⟨fun a ha ha' => ?_, fun n hn x hx hd => hglue hx fun i => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hcover a ha ha'
    exact (h i).le_deg a hi.1 hi.2
  · refine (h i).exact n hn _ (rankProj_mem_leftModuleOn hx.1) ?_
    rw [← rankProj_leftDOn_eq_leftDOn_rankProj hle hcover h0 hx, hd, map_zero]
  · rintro ⟨w, hw, rfl⟩
    refine (Submodule.mem_iInf _).2 fun i => ?_
    rw [Submodule.mem_comap, rankProj_leftDOn_eq_leftDOn_rankProj hle hcover h0 hw]
    exact (h i).leftDOn_mem (rankProj_mem_leftModuleOn hw.1)
  · refine fun hN => hglue hx fun i => ?_
    exact ((h i).boundary _ (rankProj_mem_leftModuleOn hx.1)).2 ((Submodule.mem_iInf _).1 hN i)

end KLRW
