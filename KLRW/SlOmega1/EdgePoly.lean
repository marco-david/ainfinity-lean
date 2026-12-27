/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.BigOperators
public import KLRW.ForMathlib.Finset
public import KLRW.SlOmega1.Structure

/-! # The polynomials of the edges for `sl_{n+2}` and `ω₁`

The *edge polynomial* `edgePoly θ e` of an edge `e` of the path of strands of
`KLRW/SlOmega1/Structure.lean` is the bigon polynomial of its two vertices: `u_0 X_0` and
`u_n X_n` for the two edges at a red strand, and `t_{i,i+1} X_i + t_{i+1,i} X_{i+1}` for the
edge between the black strands `i` and `i + 1`. All other pairs of strands have bigon polynomial
`1` (or `0`, for the two red strands), so the transition polynomial of three objects
(`KLRW.transitionPoly`) is a product of edge polynomials, determined by the sets of reversed
edges of the three objects.

## Main definitions

* `KLRW.SlOmega1.edgePoly θ e`: the edge polynomial.

## Main statements

* `KLRW.SlOmega1.transitionPoly_eq_prod`: the transition polynomial as a product of edge
  polynomials.
* `KLRW.SlOmega1.transitionPoly_of_erase`, `KLRW.SlOmega1.transitionPoly_of_insert`: the
  transition polynomial of two objects whose sets of reversed edges differ by one edge.
-/

@[expose] public section

namespace KLRW.SlOmega1

open MvPolynomial

variable {n : ℕ} {S : Type*} [CommRing S] (θ : KLRWParams S (SimpleGraph.pathGraph (n + 1)))

/-- The polynomial of an edge of the path of strands: the bigon polynomial of its two
vertices. -/
noncomputable def edgePoly (e : Fin (n + 2)) : MvPolynomial (Fin (n + 1)) S :=
  pairPoly θ (structureA n) (pathStrand n e.castSucc) (pathStrand n e.succ)

/-- The edge between the first red strand and the black strand `0`. -/
lemma edgePoly_zero : edgePoly θ 0 = C (θ.u 0) * X 0 := by
  rw [edgePoly, ← Fin.castSucc_zero, pathStrand_castSucc_succ]
  simp [pairPoly, redStrands_structureA_zero]

/-- The edge between the black strand `n` and the second red strand. -/
lemma edgePoly_last : edgePoly θ (Fin.last (n + 1)) = C (θ.u (Fin.last n)) * X (Fin.last n) := by
  rw [edgePoly, ← Fin.succ_last, pathStrand_succ_castSucc]
  simp [pairPoly, redStrands_structureA_one]

/-- The black strands `i` and `i + 1` have adjacent labels. -/
lemma adj_castSucc_succ (i : Fin n) : (SimpleGraph.pathGraph (n + 1)).Adj i.castSucc i.succ :=
  SimpleGraph.pathGraph_adj.2 (.inl rfl)

/-- The edge between the black strands `i` and `i + 1`. -/
lemma edgePoly_succ_castSucc (i : Fin n) :
    edgePoly θ i.succ.castSucc =
      C (θ.t ⟨(i.castSucc, i.succ), adj_castSucc_succ i⟩) * X i.castSucc +
        C (θ.t ⟨(i.succ, i.castSucc), (adj_castSucc_succ i).symm⟩) * X i.succ := by
  rw [edgePoly, pathStrand_castSucc_succ, ← Fin.succ_castSucc, pathStrand_succ_castSucc]
  exact dite_eq_left (adj_castSucc_succ i)

/-- Two different vertices of the path that are not neighbours and not the two red strands have
bigon polynomial `1`. -/
lemma pairPoly_pathStrand_of_not_adjacent {k l : Fin (n + 3)} (hne : k ≠ l)
    (hkl : k.val + 1 ≠ l.val) (hlk : l.val + 1 ≠ k.val) (hred : ¬ (k.val = 0 ∧ l.val = n + 2))
    (hred' : ¬ (l.val = 0 ∧ k.val = n + 2)) :
    pairPoly θ (structureA n) (pathStrand n k) (pathStrand n l) = 1 := by
  rw [Ne, Fin.ext_iff] at hne
  unfold pathStrand
  split_ifs <;> try omega
  all_goals simp only [pairPoly, SimpleGraph.pathGraph_adj, redStrands_structureA_zero,
    redStrands_structureA_one, Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.val_last,
    pow_ite, pow_one, pow_zero, ite_eq_right_iff, dite_eq_right_iff]
  all_goals omega

/-! ## The transition polynomial -/

open Classical in
/-- The factor of the transition polynomial `transitionPoly θ Y M N` at the pair of the vertices
`k` and `l` of the path. It is the factor `gaugeFactor θ Y.Before M.Before N` at the strands of `k`
and `l`. -/
noncomputable def transitionFactor (Y M N : KLRWObject (structureA n)) (k l : Fin (n + 3)) :
    MvPolynomial (Fin (n + 1)) S :=
  if N.Before (pathStrand n k) (pathStrand n l) ∧ Y.Before (pathStrand n k) (pathStrand n l) ∧
      ¬ M.Before (pathStrand n k) (pathStrand n l) then
    pairPoly θ (structureA n) (pathStrand n k) (pathStrand n l) else 1

/-- The transition polynomial as a product over the pairs of vertices of the path. -/
lemma transitionPoly_eq_prod_prod (Y M N : KLRWObject (structureA n)) :
    transitionPoly θ Y M N = ∏ k, ∏ l, transitionFactor θ Y M N k l := by
  have hb : Function.Bijective (pathStrand n) := ⟨pathStrand_injective n, pathStrand_surjective n⟩
  rw [transitionPoly, orderGauge_eq_prod_gaugeFactor, ← Fintype.prod_prod_type']
  exact (Fintype.prod_bijective _ (hb.prodMap hb) _ _ fun _ => rfl).symm

/-- Two strands in the same order in `M` and `N` do not contribute to the transition
polynomial. -/
lemma transitionFactor_of_before_iff (Y : KLRWObject (structureA n))
    {M N : KLRWObject (structureA n)} {k l : Fin (n + 3)}
    (h : N.Before (pathStrand n k) (pathStrand n l) ↔ M.Before (pathStrand n k) (pathStrand n l)) :
    transitionFactor θ Y M N k l = 1 :=
  ite_eq_right fun h' => h'.2.2 (h.1 h'.1)

/-- Two vertices of the path that are not neighbours do not contribute to the transition
polynomial. -/
lemma transitionFactor_of_not_adjacent (Y M N : KLRWObject (structureA n)) {k l : Fin (n + 3)}
    (hkl : k.val + 1 ≠ l.val) (hlk : l.val + 1 ≠ k.val) : transitionFactor θ Y M N k l = 1 := by
  have hred (m m' : Fin 2) : N.Before (.red m) (.red m') ↔ M.Before (.red m) (.red m') := by
    rw [N.before_red_red_iff, M.before_red_red_iff]
  by_cases h : (k = 0 ∨ k = Fin.last _) ∧ (l = 0 ∨ l = Fin.last _)
  · refine transitionFactor_of_before_iff θ Y ?_
    obtain ⟨rfl | rfl, rfl | rfl⟩ := h <;> simp only [pathStrand_zero, pathStrand_last, hred]
  by_cases hne : k = l
  · subst hne
    exact transitionFactor_of_before_iff θ Y
      (by simp [KLRWObject.not_before_self (blackStrands_structureA_le_one n)])
  · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at h
    rw [transitionFactor, pairPoly_pathStrand_of_not_adjacent θ hne hkl hlk (by tauto)
      (by tauto), ite_self]

/-- The two orders of the two vertices of an edge contribute its edge polynomial if the edge is
reversed in exactly one of `M` and `N`, and in `Y` if and only if in `N`. -/
lemma transitionFactor_mul_transitionFactor (Y M N : KLRWObject (structureA n))
    (e : Fin (n + 2)) :
    transitionFactor θ Y M N e.castSucc e.succ * transitionFactor θ Y M N e.succ e.castSucc =
      if e ∈ symmDiff (reversedEdges M) (reversedEdges N) ∧
        (e ∈ reversedEdges Y ↔ e ∈ reversedEdges N) then edgePoly θ e else 1 := by
  simp only [transitionFactor, ← mem_reversedEdges, ← notMem_reversedEdges, Finset.mem_symmDiff,
    pairPoly_comm θ (pathStrand n e.succ)]
  by_cases hY : e ∈ reversedEdges Y <;> by_cases hM : e ∈ reversedEdges M <;>
    by_cases hN : e ∈ reversedEdges N <;> simp [hY, hM, hN, edgePoly]

/-- **The transition polynomial is a product of edge polynomials**: over the edges that are
reversed in exactly one of `M` and `N`, and are reversed in `Y` if and only if they are in
`N`. -/
theorem transitionPoly_eq_prod (Y M N : KLRWObject (structureA n)) :
    transitionPoly θ Y M N =
      ∏ e ∈ (symmDiff (reversedEdges M) (reversedEdges N)).filter
        (fun e => e ∈ reversedEdges Y ↔ e ∈ reversedEdges N), edgePoly θ e := by
  rw [transitionPoly_eq_prod_prod, Fin.prod_prod_eq_prod_castSucc_succ _ fun k l =>
    transitionFactor_of_not_adjacent θ Y M N]
  simp only [transitionFactor_mul_transitionFactor, ← Finset.prod_filter]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

/-- The transition polynomial of two objects whose sets of reversed edges differ in the edge `e`
only. -/
lemma transitionPoly_of_symmDiff_eq_singleton (Y : KLRWObject (structureA n))
    {M N : KLRWObject (structureA n)} {e : Fin (n + 2)}
    (h : symmDiff (reversedEdges M) (reversedEdges N) = {e}) :
    transitionPoly θ Y M N =
      if e ∈ reversedEdges Y ↔ e ∈ reversedEdges N then edgePoly θ e else 1 := by
  rw [transitionPoly_eq_prod, h, Finset.prod_filter, Finset.prod_singleton]

/-- The transition polynomial from `M` to an object `N` with one reversed edge less. -/
theorem transitionPoly_of_erase (Y : KLRWObject (structureA n)) {M N : KLRWObject (structureA n)}
    {e : Fin (n + 2)} (he : e ∈ reversedEdges M)
    (hN : reversedEdges N = (reversedEdges M).erase e) :
    transitionPoly θ Y M N = if e ∈ reversedEdges Y then 1 else edgePoly θ e := by
  rw [transitionPoly_of_symmDiff_eq_singleton θ Y (e := e)
    (by rw [hN, Finset.symmDiff_erase_self he])]
  by_cases hY : e ∈ reversedEdges Y <;> simp [hN, hY]

/-- The transition polynomial from `M` to an object `N` with one reversed edge more. -/
theorem transitionPoly_of_insert (Y : KLRWObject (structureA n))
    {M N : KLRWObject (structureA n)} {e : Fin (n + 2)} (he : e ∉ reversedEdges M)
    (hN : reversedEdges N = insert e (reversedEdges M)) :
    transitionPoly θ Y M N = if e ∈ reversedEdges Y then edgePoly θ e else 1 := by
  rw [transitionPoly_of_symmDiff_eq_singleton θ Y (e := e)
    (by rw [hN, Finset.symmDiff_insert_self he])]
  simp [hN]

end KLRW.SlOmega1
