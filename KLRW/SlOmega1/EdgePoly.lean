/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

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
  have h : pathStrand n (0 : Fin (n + 2)).succ = .black 0 := pathStrand_succ_castSucc n 0
  rw [edgePoly, h, Fin.castSucc_zero, pathStrand_zero]
  simp [pairPoly, redStrands_structureA_zero]

/-- The edge between the black strand `n` and the second red strand. -/
lemma edgePoly_last : edgePoly θ (Fin.last (n + 1)) = C (θ.u (Fin.last n)) * X (Fin.last n) := by
  have h : pathStrand n (Fin.last (n + 1)).castSucc = .black (Fin.last n) :=
    pathStrand_succ_castSucc n (Fin.last n)
  simp [edgePoly, h, pairPoly, redStrands_structureA_one]

/-- The black strands `i` and `i + 1` have adjacent labels. -/
lemma adj_castSucc_succ (i : Fin n) : (SimpleGraph.pathGraph (n + 1)).Adj i.castSucc i.succ :=
  SimpleGraph.pathGraph_adj.2 (.inl rfl)

/-- The edge between the black strands `i` and `i + 1`. -/
lemma edgePoly_succ_castSucc (i : Fin n) :
    edgePoly θ i.succ.castSucc =
      C (θ.t ⟨(i.castSucc, i.succ), adj_castSucc_succ i⟩) * X i.castSucc +
        C (θ.t ⟨(i.succ, i.castSucc), (adj_castSucc_succ i).symm⟩) * X i.succ := by
  have h : pathStrand n i.succ.castSucc.succ = .black i.succ := pathStrand_succ_castSucc n i.succ
  have h' : pathStrand n i.succ.castSucc.castSucc = .black i.castSucc :=
    pathStrand_succ_castSucc n i.castSucc
  rw [edgePoly, h, h']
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

/-- A double product over the vertices of a path whose factors are `1` except at the pairs of
neighbours is a product over the edges of the path. -/
lemma prod_prod_eq_prod_edges {R : Type*} [CommMonoid R] {m : ℕ}
    (G : Fin (m + 1) → Fin (m + 1) → R)
    (hG : ∀ k l : Fin (m + 1), k.val + 1 ≠ l.val → l.val + 1 ≠ k.val → G k l = 1) :
    ∏ k, ∏ l, G k l = ∏ e : Fin m, G e.castSucc e.succ * G e.succ e.castSucc := by
  induction m with
  | zero => simp [hG]
  | succ m ih =>
    have h₁ : ∏ l : Fin (m + 1), G 0 l.succ = G 0 1 :=
      Fintype.prod_eq_single 0 fun l hl => hG _ _ (by simpa using hl) (by simp)
    have h₂ : ∏ k : Fin (m + 1), G k.succ 0 = G 1 0 :=
      Fintype.prod_eq_single 0 fun k hk => hG _ _ (by simp) (by simpa using hk)
    have h₃ := ih (fun k l => G k.succ l.succ) fun k l h h' => hG _ _ (by simpa) (by simpa)
    trans G 0 1 * (G 1 0 * ∏ k : Fin (m + 1), ∏ l : Fin (m + 1), G k.succ l.succ)
    · simp only [Fin.prod_univ_succ (n := m + 1), Finset.prod_mul_distrib, h₁, h₂]
      rw [hG 0 0 (by simp) (by simp), one_mul]
    · rw [h₃, ← mul_assoc, Fin.prod_univ_succ (n := m)]
      rfl

open Classical in
/-- The factor of the transition polynomial `transitionPoly θ Y M N` at the pair of the vertices
`k` and `l` of the path. -/
noncomputable def transitionFactor (Y M N : KLRWObject (structureA n)) (k l : Fin (n + 3)) :
    MvPolynomial (Fin (n + 1)) S :=
  if N.Before (pathStrand n k) (pathStrand n l) ∧ Y.Before (pathStrand n k) (pathStrand n l) ∧
      ¬ M.Before (pathStrand n k) (pathStrand n l) then
    pairPoly θ (structureA n) (pathStrand n k) (pathStrand n l) else 1

/-- The transition polynomial as a product over the pairs of vertices of the path. -/
lemma transitionPoly_eq_prod_prod (Y M N : KLRWObject (structureA n)) :
    transitionPoly θ Y M N = ∏ k, ∏ l, transitionFactor θ Y M N k l := by
  have hb : Function.Bijective (pathStrand n) := ⟨pathStrand_injective n, pathStrand_surjective n⟩
  rw [transitionPoly, orderGauge, Finset.prod_filter, ← Fintype.prod_prod_type']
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
    have hP (i) : (structureA n).blackStrands i ≤ 1 := (blackStrands_structureA n i).le
    exact transitionFactor_of_before_iff θ Y (by simp [KLRWObject.not_before_self hP])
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
  rw [transitionPoly_eq_prod_prod, prod_prod_eq_prod_edges _ fun k l =>
    transitionFactor_of_not_adjacent θ Y M N]
  simp only [transitionFactor_mul_transitionFactor, ← Finset.prod_filter]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

/-- The transition polynomial from `M` to an object `N` with one reversed edge less. -/
theorem transitionPoly_of_erase (Y : KLRWObject (structureA n)) {M N : KLRWObject (structureA n)}
    {e : Fin (n + 2)} (he : e ∈ reversedEdges M)
    (hN : reversedEdges N = (reversedEdges M).erase e) :
    transitionPoly θ Y M N = if e ∈ reversedEdges Y then 1 else edgePoly θ e := by
  have h : symmDiff (reversedEdges M) (reversedEdges N) = {e} := by
    ext f
    by_cases hf : f = e <;> simp [Finset.mem_symmDiff, hN, hf, he]
  rw [transitionPoly_eq_prod, h, Finset.prod_filter, Finset.prod_singleton]
  by_cases hY : e ∈ reversedEdges Y <;> simp [hN, hY]

/-- The transition polynomial from `M` to an object `N` with one reversed edge more. -/
theorem transitionPoly_of_insert (Y : KLRWObject (structureA n))
    {M N : KLRWObject (structureA n)} {e : Fin (n + 2)} (he : e ∉ reversedEdges M)
    (hN : reversedEdges N = insert e (reversedEdges M)) :
    transitionPoly θ Y M N = if e ∈ reversedEdges Y then edgePoly θ e else 1 := by
  have h : symmDiff (reversedEdges M) (reversedEdges N) = {e} := by
    ext f
    by_cases hf : f = e <;> simp [Finset.mem_symmDiff, hN, hf, he]
  rw [transitionPoly_eq_prod, h, Finset.prod_filter, Finset.prod_singleton]
  simp [hN]

end KLRW.SlOmega1
