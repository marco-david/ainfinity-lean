/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.LeftModule
public import KLRW.MultiplicityFree.Degree
public import KLRW.SlOmega1.Complex

/-! # The resolution of the cup module for `sl_{n+2}` and `ω₁` is linear

The complex `cupComplex θ c hc` of `KLRW/SlOmega1/Complex.lean` is graded, for the `q`-grading
of the KLRW algebra, with the homological degree as the shift of every summand: every component
of its differential has `q`-degree `1`. By `KLRW/Grading/LeftModule.lean` its projective left
modules `P_k` are then graded modules generated in degree `k`, and the differential has degree
`0`: the resolution of `KLRW/SlOmega1/Resolution.lean` is linear, for all `n`.

A component of the differential joins two objects whose sets of reversed edges differ by one
edge. The diagram between them without double crossings crosses the two strands of this edge,
with degree `1`, and otherwise only pairs of strands whose crossing has degree `0`.

## Main statements

* `KLRW.SlOmega1.crossDegree_pathStrand_castSucc_succ`: the crossing of the two strands of an
  edge has degree `1`.
* `KLRW.SlOmega1.inversionDegree_of_erase`, `KLRW.SlOmega1.inversionDegree_of_insert`: the degree
  of the diagram between two objects that differ by one reversed edge is `1`.
* `KLRW.SlOmega1.isGradedComplex_cupComplex`: the complex is graded with the homological degrees
  as shifts.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial CategoryTheory

variable {n : ℕ} {S : Type*} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1)))

/-- The crossing of the two strands of an edge of the path of strands has degree `1`. -/
lemma crossDegree_pathStrand_castSucc_succ (e : Fin (n + 2)) :
    crossDegree (structureA n) (pathStrand n e.castSucc) (pathStrand n e.succ) = 1 := by
  rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
  · have h : pathStrand n (0 : Fin (n + 2)).succ = .black 0 := pathStrand_succ_castSucc n 0
    rw [h, Fin.castSucc_zero, pathStrand_zero]
    simp [redStrands_structureA_zero]
  rw [pathStrand_succ_castSucc]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · have h : pathStrand n j.castSucc.succ.succ = .black j.succ := pathStrand_succ_castSucc n j.succ
    rw [h, crossDegree_black_black_of_adj _ (adj_castSucc_succ j)]
  · simp [redStrands_structureA_one]

/-- The crossing of two different vertices of the path that are not neighbours has degree `0`. -/
lemma crossDegree_pathStrand_of_not_adjacent {k l : Fin (n + 3)} (hne : k ≠ l)
    (hkl : k.val + 1 ≠ l.val) (hlk : l.val + 1 ≠ k.val) :
    crossDegree (structureA n) (pathStrand n k) (pathStrand n l) = 0 := by
  rw [Ne, Fin.ext_iff] at hne
  unfold pathStrand
  split_ifs <;> try omega
  all_goals simp only [crossDegree, SimpleGraph.pathGraph_adj, redStrands_structureA_zero,
    redStrands_structureA_one, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_last]
  all_goals split_ifs <;> first | rfl | omega

/-- Two vertices of the path in different orders in `M` and `N` whose crossing has a degree other
than `0` are the two ends of an edge that is reversed in exactly one of `M` and `N`. -/
lemma exists_edge_of_crossDegree_ne_zero {M N : KLRWObject (structureA n)} {k l : Fin (n + 3)}
    (hM : M.Before (pathStrand n k) (pathStrand n l))
    (hN : N.Before (pathStrand n l) (pathStrand n k))
    (h : crossDegree (structureA n) (pathStrand n k) (pathStrand n l) ≠ 0) :
    ∃ f ∈ symmDiff (reversedEdges M) (reversedEdges N),
      k = f.castSucc ∧ l = f.succ ∨ k = f.succ ∧ l = f.castSucc := by
  have hP := blackStrands_structureA_le_one n
  have hne : k ≠ l := fun e => M.not_before_self hP _ (e ▸ hM)
  by_cases hkl : k.val + 1 = l.val
  · obtain ⟨f, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt (show k < l by omega))
    obtain rfl : l = f.succ := Fin.ext hkl.symm
    exact ⟨f, Finset.mem_symmDiff.2 (.inr ⟨mem_reversedEdges.2 hN, notMem_reversedEdges.2 hM⟩),
      .inl ⟨rfl, rfl⟩⟩
  by_cases hlk : l.val + 1 = k.val
  · obtain ⟨f, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt (show l < k by omega))
    obtain rfl : k = f.succ := Fin.ext hlk.symm
    exact ⟨f, Finset.mem_symmDiff.2 (.inl ⟨mem_reversedEdges.2 hM, notMem_reversedEdges.2 hN⟩),
      .inr ⟨rfl, rfl⟩⟩
  · exact absurd (crossDegree_pathStrand_of_not_adjacent hne hkl hlk) h

/-- If `e` is the only edge that is reversed in exactly one of `M` and `N`, and its vertices `k`
and `l` are in this order in `M` and in the other order in `N`, then the diagram without double
crossings from `M` to `N` has the degree of the crossing of `k` and `l`. -/
lemma inversionDegree_eq_crossDegree {M N : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (h : symmDiff (reversedEdges M) (reversedEdges N) = {e}) {k l : Fin (n + 3)}
    (hkl : k = e.castSucc ∧ l = e.succ ∨ k = e.succ ∧ l = e.castSucc)
    (hM : M.Before (pathStrand n k) (pathStrand n l))
    (hN : N.Before (pathStrand n l) (pathStrand n k)) :
    inversionDegree M N = crossDegree (structureA n) (pathStrand n k) (pathStrand n l) := by
  classical
  refine Finset.sum_eq_single_of_mem (pathStrand n k, pathStrand n l) (by simp [hM, hN]) ?_
  rintro ⟨d, d'⟩ hx hne
  obtain ⟨k', rfl⟩ := pathStrand_surjective n d
  obtain ⟨l', rfl⟩ := pathStrand_surjective n d'
  obtain ⟨hM', hN'⟩ := (Finset.mem_filter.1 hx).2
  by_contra h0
  obtain ⟨f, hf, hf'⟩ := exists_edge_of_crossDegree_ne_zero hM' hN' h0
  obtain rfl := Finset.mem_singleton.1 (h ▸ hf)
  have hasymm := hM.asymm (blackStrands_structureA_le_one n)
  rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hne rfl, hasymm hM', hasymm hM', hne rfl]

/-- The diagram without double crossings from an object to an object with one reversed edge
less has degree `1`. -/
lemma inversionDegree_of_erase {M N : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (he : e ∈ reversedEdges M) (hN : reversedEdges N = (reversedEdges M).erase e) :
    inversionDegree M N = 1 := by
  have h : symmDiff (reversedEdges M) (reversedEdges N) = {e} := by
    ext f
    by_cases hf : f = e <;> simp [Finset.mem_symmDiff, hN, hf, he]
  rw [inversionDegree_eq_crossDegree h (.inr ⟨rfl, rfl⟩) (mem_reversedEdges.1 he)
    (notMem_reversedEdges.1 (by simp [hN])), crossDegree_comm, crossDegree_pathStrand_castSucc_succ]

/-- The diagram without double crossings from an object to an object with one reversed edge
more has degree `1`. -/
lemma inversionDegree_of_insert {M N : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (he : e ∉ reversedEdges M) (hN : reversedEdges N = insert e (reversedEdges M)) :
    inversionDegree M N = 1 := by
  have h : symmDiff (reversedEdges M) (reversedEdges N) = {e} := by
    ext f
    by_cases hf : f = e <;> simp [Finset.mem_symmDiff, hN, hf, he]
  rw [inversionDegree_eq_crossDegree h (.inl ⟨rfl, rfl⟩) (notMem_reversedEdges.1 he)
    (mem_reversedEdges.1 (by simp [hN])), crossDegree_pathStrand_castSucc_succ]

/-- A component of the differential with a scalar other than `0` removes a reversed edge, or adds
one and lowers the number by one. -/
lemma exists_edge_of_cupScalar_ne_zero {c : Fin (n + 2) → S} {p q : Finset (Fin (n + 2)) × ℕ}
    (h : cupScalar c p q ≠ 0) :
    ∃ e, e ∈ p.1 ∧ q = (p.1.erase e, p.2) ∨ e ∉ p.1 ∧ q.1 = insert e p.1 ∧ q.2 + 1 = p.2 := by
  contrapose! h
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [ite_eq_right fun h' => (h e).1 h'.1 h'.2,
    ite_eq_right fun h' => (h e).2 h'.1 h'.2.1 h'.2.2, add_zero]

/-- The diagram without double crossings between the objects of two summands that are joined by
a component of the differential has degree `1`. -/
lemma inversionDegree_repState {c : Fin (n + 2) → S} {a b : CupIndex n}
    (h : cupScalar c a.1 b.1 ≠ 0) :
    inversionDegree (repState a.1.1) (repState b.1.1) = 1 := by
  have ha := reversedEdges_repState_cupIndex a
  have hb := reversedEdges_repState_cupIndex b
  obtain ⟨e, ⟨he, hq⟩ | ⟨he, hq, -⟩⟩ := exists_edge_of_cupScalar_ne_zero h
  · exact inversionDegree_of_erase (ha.symm ▸ he) (by rw [ha, hb, hq])
  · exact inversionDegree_of_insert (ha.symm ▸ he) (by rw [ha, hb, hq])

/-- The components of the differential have degree `1`. -/
lemma cupDiff_mem_grading (c : Fin (n + 2) → S) (a b : CupIndex n) :
    (cupDiff θ c a b).val ∈ KLRWAlg.grading θ (structureA n)
      (((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ) - ((b.1.1.card + 2 * b.1.2 : ℕ) : ℤ)) := by
  by_cases h : cupScalar c a.1 b.1 = 0
  · rw [cupDiff, h, zero_smul]
    exact zero_mem _
  have hdeg := not_imp_comm.1 (cupScalar_eq_zero c) h
  have hmem := strandMorph_mem_grading θ (blackStrands_structureA n) (repState a.1.1)
    (repState b.1.1)
  rw [inversionDegree_repState h] at hmem
  rw [hdeg, Nat.cast_succ, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ hmem

/-- **The complex is linear.** The complex `cupComplex θ c hc` is graded with the homological
degree as the shift of every summand: every component of the differential has `q`-degree `1`.
So its projective left modules `P_k` are generated in degree `k`, and its differential has
degree `0`. -/
theorem isGradedComplex_cupComplex (c : Fin (n + 2) → S)
    (hc : ∑ e, C (c e) * edgePoly θ e = 0) :
    IsGradedComplex (cupComplex θ c hc) fun a => ((a.1.1.card + 2 * a.1.2 : ℕ) : ℤ) where
  idem_mem_grading _ := KLRWAlg.idemMorph_mem_grading θ _
  d_mem_grading a b := cupDiff_mem_grading θ c a b

end KLRW.SlOmega1
