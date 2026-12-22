/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.MultiplicityFree.SourceEquiv

/-! # Composition in a KLRW algebra without repeated strands

The representations of two orientations `o`, `o'` (`KLRW.orientedRep`) are intertwined by a
diagonal matrix, the *gauge* `orderGauge θ o o'`: its entry at an object `N` is the product of
the bigon polynomials of the pairs of strands whose order in `N` agrees with `o` and not with
`o'`. For the orders of two objects this compares the equivalences `sourceEquiv` of
`KLRW/MultiplicityFree/SourceEquiv.lean`, and gives the composition of morphisms in terms of
polynomials: the composite of `x : Y ⟶ M` and `g : M ⟶ N` corresponds to the product of the
polynomials of `x` and `g` and of the *transition polynomial* `transitionPoly θ Y M N`, the
product of the bigon polynomials of the pairs of strands that are in the same order in `Y` and
`N` and in the other order in `M`. These are the pairs that cross twice in the composite of the
diagrams without double crossings.

## Main definitions

* `KLRW.orderGauge θ o o' N`: the gauge between two orientations at the object `N`.
* `KLRW.transitionPoly θ Y M N`: the transition polynomial.

## Main statements

* `KLRW.genWeight_mul_orderGauge`, `KLRW.wordWeight_mul_orderGauge`,
  `KLRW.orientedRep_mul_orderGauge`: the gauge intertwines the two representations.
* `KLRW.sourceEquiv_mul`: the composition law.
* `KLRW.sourceEquiv_strandMorph_mul`: composition with a diagram without double crossings
  multiplies by the transition polynomial.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-! ## The order of the strands after a crossing -/

namespace KLRWObject

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)} {d d' : StrandData V numRed}

/-- A crossing keeps the order of every pair of strands other than the two crossed strands. -/
lemma Before.afterCross (hb : ¬ M.BothRed k) (h : M.Before d d')
    (hne : ¬ (d = M.strandSeq (adjLeft k) ∧ d' = M.strandSeq (adjRight k))) :
    (M.afterCross k).Before d d' := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  refine ⟨adjSwap k p, adjSwap k q, adjSwap_lt_adjSwap k hpq ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact hne ⟨rfl, rfl⟩
  all_goals simp [M.afterCross_strandSeq hb, adjSwap]

/-- The order of a pair of strands after a crossing, other than the two crossed strands, is the
order before the crossing. -/
lemma Before.of_afterCross (hb : ¬ M.BothRed k) (h : (M.afterCross k).Before d d')
    (hne : ¬ (d = M.strandSeq (adjRight k) ∧ d' = M.strandSeq (adjLeft k))) :
    M.Before d d' := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  rw [M.afterCross_strandSeq hb] at hne ⊢
  refine ⟨adjSwap k p, adjSwap k q, adjSwap_lt_adjSwap k hpq ?_, rfl, rfl⟩
  rintro ⟨rfl, rfl⟩
  exact hne (by simp)

/-- A crossing does not change the order of the pairs other than the two crossed strands. -/
lemma before_afterCross_iff (hb : ¬ M.BothRed k)
    (h₁ : (d, d') ≠ (M.strandSeq (adjLeft k), M.strandSeq (adjRight k)))
    (h₂ : (d, d') ≠ (M.strandSeq (adjRight k), M.strandSeq (adjLeft k))) :
    (M.afterCross k).Before d d' ↔ M.Before d d' :=
  ⟨fun h => h.of_afterCross hb (by simpa using h₂), fun h => h.afterCross hb (by simpa using h₁)⟩

/-- The strands crossed at `k` are in the order of their positions. -/
lemma before_adjLeft_adjRight (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    M.Before (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) :=
  ⟨_, _, by simp [Fin.lt_def], rfl, rfl⟩

/-- After the crossing at `k`, the two crossed strands are in the other order. -/
lemma afterCross_before (hb : ¬ M.BothRed k) :
    (M.afterCross k).Before (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) := by
  simpa [M.afterCross_strandSeq hb] using (M.afterCross k).before_adjLeft_adjRight k

end KLRWObject

/-- Two products over a finite type whose factors agree outside of `a` and `b` have a common
cofactor of the factors at `a` and `b`. -/
lemma exists_prod_eq_mul_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid R]
    {f g : ι → R} {a b : ι} (hab : a ≠ b) (h : ∀ x, x ≠ a → x ≠ b → f x = g x) :
    ∃ r, ∏ x, f x = f a * f b * r ∧ ∏ x, g x = g a * g b * r := by
  refine ⟨∏ x ∈ Finset.univ \ {a, b}, f x, ?_, ?_⟩
  · rw [← Finset.prod_pair hab, mul_comm, Finset.prod_sdiff (Finset.subset_univ _)]
  · rw [Finset.prod_congr rfl fun x hx => h x (by simp_all) (by simp_all),
      ← Finset.prod_pair hab, mul_comm, Finset.prod_sdiff (Finset.subset_univ _)]

/-! ## The gauge between two orientations -/

section Gauge

variable (o o' : StrandData V numRed → StrandData V numRed → Prop)

open Classical in
/-- The gauge between the orientations `o` and `o'` at the object `N`: the product of the bigon
polynomials of the pairs of strands `d` left of `d'` in `N` with `o d d'` and not `o' d d'`. -/
noncomputable def orderGauge (N : KLRWObject P) : MvPolynomial V S :=
  ∏ x ∈ Finset.univ.filter (fun x : StrandData V numRed × StrandData V numRed =>
    N.Before x.1 x.2 ∧ o x.1 x.2 ∧ ¬ o' x.1 x.2), pairPoly θ P x.1 x.2

open Classical in
/-- The gauges before and after a crossing have a common cofactor, the product over the pairs
other than the two crossed strands `d` (left) and `d'` (right). -/
lemma exists_orderGauge_afterCross (hP : ∀ i, P.blackStrands i ≤ 1) {M : KLRWObject P}
    {k : Fin (P.numStrands - 1)} (hb : ¬ M.BothRed k) {d d' : StrandData V numRed}
    (hd : M.strandSeq (adjLeft k) = d) (hd' : M.strandSeq (adjRight k) = d') :
    ∃ r, orderGauge θ o o' M = (if o d d' ∧ ¬ o' d d' then pairPoly θ P d d' else 1) * r ∧
      orderGauge θ o o' (M.afterCross k) =
        (if o d' d ∧ ¬ o' d' d then pairPoly θ P d' d else 1) * r := by
  subst hd hd'
  have hne := (M.strandSeq_injective hP).ne (adjLeft_ne_adjRight k)
  have h₁ := M.before_adjLeft_adjRight k
  have h₂ := KLRWObject.afterCross_before hb
  simp only [orderGauge, Finset.prod_filter]
  obtain ⟨r, hr, hr'⟩ := exists_prod_eq_mul_mul
    (f := fun x => if M.Before x.1 x.2 ∧ o x.1 x.2 ∧ ¬ o' x.1 x.2 then
      pairPoly θ P x.1 x.2 else 1)
    (g := fun x => if (M.afterCross k).Before x.1 x.2 ∧ o x.1 x.2 ∧ ¬ o' x.1 x.2 then
      pairPoly θ P x.1 x.2 else 1)
    (a := (M.strandSeq (adjLeft k), M.strandSeq (adjRight k)))
    (b := (M.strandSeq (adjRight k), M.strandSeq (adjLeft k)))
    (fun h => hne (congrArg Prod.fst h)) fun x ha hb' => by
      simp only [KLRWObject.before_afterCross_iff hb ha hb']
  refine ⟨r, hr.trans ?_, hr'.trans ?_⟩
  · simp [h₁, h₁.asymm hP]
  · simp [h₂, h₂.asymm hP]

open Classical in
/-- The weight of a crossing of two strands that are not both red. -/
lemma crossWeight_eq_ite_of_not_bothRed {M : KLRWObject P} {k : Fin (P.numStrands - 1)}
    (hb : ¬ M.BothRed k) :
    crossWeight θ P o (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) =
      if o (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) then 1
      else pairPoly θ P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) := by
  unfold KLRWObject.BothRed at hb
  generalize M.strandSeq (adjLeft k) = d at *
  generalize M.strandSeq (adjRight k) = d' at *
  cases d <;> cases d' <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hb

variable {o o'} (hP : ∀ i, P.blackStrands i ≤ 1) (ho : IsOrientation P o)
  (ho' : IsOrientation P o')

include hP ho ho' in
/-- The gauge intertwines the weights of a crossing for the two orientations. -/
lemma crossWeight_mul_orderGauge (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    crossWeight θ P o (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) *
        orderGauge θ o o' M =
      orderGauge θ o o' (M.afterCross k) *
        crossWeight θ P o' (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) := by
  by_cases hb : M.BothRed k
  · simp only [crossWeight_of_bothRed θ _ hb, zero_mul, mul_zero]
  obtain ⟨r, hr, hr'⟩ := exists_orderGauge_afterCross θ o o' hP hb rfl rfl
  rw [hr, hr', crossWeight_eq_ite_of_not_bothRed θ o hb, crossWeight_eq_ite_of_not_bothRed θ o' hb,
    pairPoly_comm θ (M.strandSeq (adjRight k))]
  have h := ho M k
  have h' := ho' M k
  by_cases h₁ : o (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) <;>
    by_cases h₂ : o' (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) <;>
    simp [h, h', h₁, h₂, mul_comm]

include hP ho ho' in
/-- The gauge intertwines the weights of a generator for the two orientations. -/
theorem genWeight_mul_orderGauge (g : StrandGenerator P) :
    genWeight θ o g * orderGauge θ o o' g.domain =
      orderGauge θ o o' g.codomain * genWeight θ o' g := by
  obtain ⟨M, op⟩ := g
  cases op with
  | dot p => exact mul_comm _ _
  | cross k => exact crossWeight_mul_orderGauge θ hP ho ho' M k
  | idem => exact mul_comm _ _

include hP ho ho' in
/-- The gauge intertwines the weights of a word for the two orientations. -/
theorem wordWeight_mul_orderGauge (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    wordWeight θ o M ops * orderGauge θ o o' M =
      orderGauge θ o o' (strandGenSeqEnd M ops) * wordWeight θ o' M ops := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    rw [wordWeight_cons, wordWeight_cons, mul_assoc, ih, ← mul_assoc,
      genWeight_mul_orderGauge θ hP ho ho', mul_assoc]
    rfl

/-- The gauge intertwines the representations of the two orientations. -/
theorem orientedRep_mul_orderGauge (x : KLRWAlg θ P) (N M : KLRWObject P) :
    orientedRep θ hP ho x N M * orderGauge θ o o' M =
      orderGauge θ o o' N * orientedRep θ hP ho' x N M := by
  have hx : x ∈ Submodule.span S _ := span_wordMorph_eq_top θ (P := P) ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M', ops, rfl⟩ := hx
    simp only [orientedRep_wordMorph, Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact wordWeight_mul_orderGauge θ hP ho ho' _ ops
    · rw [zero_mul, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Matrix.add_apply, add_mul, mul_add, hx, hy]
  | smul c x _ hx =>
    simp only [map_smul, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm, hx]

end Gauge

/-! ## The transition polynomial -/

/-- The transition polynomial of three objects: the product of the bigon polynomials of the pairs
of strands that are in the same order in `Y` and in `N`, and in the other order in `M`. -/
noncomputable def transitionPoly (Y M N : KLRWObject P) : MvPolynomial V S :=
  orderGauge θ Y.Before M.Before N

/-- The gauge from any orientation to the order of `M` is `1` at `M`. -/
lemma orderGauge_before_self (o : StrandData V numRed → StrandData V numRed → Prop)
    (M : KLRWObject P) :
    orderGauge θ o M.Before M = 1 := by
  classical
  refine Finset.prod_eq_one fun x hx => ?_
  obtain ⟨h, -, h'⟩ := (Finset.mem_filter.mp hx).2
  exact absurd h h'

variable (hP : ∀ i, P.blackStrands i = 1) {Y M N : KLRWObject P}

/-- The matrix entry of a morphism from `M` to `N` for the order of `Y` is the transition polynomial
times the polynomial of the morphism. -/
lemma sourceRep_apply_eq_transitionPoly_mul (g : klrwHom θ M N) :
    sourceRep θ (fun i => (hP i).le) Y g.val N M =
      transitionPoly θ Y M N * sourceEquiv θ hP M N g := by
  have h := orientedRep_mul_orderGauge θ (fun i => (hP i).le)
    (Y.isOrientation_before fun i => (hP i).le) (M.isOrientation_before fun i => (hP i).le) g N M
  rwa [orderGauge_before_self, mul_one, ← sourceRep, ← sourceRep,
    ← sourceEquiv_apply] at h

/-- **The composition law.** The composite of the morphisms `x` from `Y` to `M` and `g` from `M`
to `N` corresponds to the product of their polynomials and the transition polynomial. -/
theorem sourceEquiv_mul (x : klrwHom θ Y M) (g : klrwHom θ M N) :
    sourceEquiv θ hP Y N ⟨g.val * x.val, mul_mem_klrwHom x.2 g.2⟩ =
      transitionPoly θ Y M N * sourceEquiv θ hP M N g * sourceEquiv θ hP Y M x := by
  rw [sourceEquiv_apply, map_mul, sourceRep_apply_coe θ hP Y M x, Matrix.mul_single_apply_same,
    sourceRep_apply_eq_transitionPoly_mul]

/-- Composition with the diagram from `M` to `N` without double crossings multiplies the
polynomial of a morphism from `Y` to `M` by the transition polynomial. -/
theorem sourceEquiv_strandMorph_mul (x : klrwHom θ Y M) :
    sourceEquiv θ hP Y N
        ⟨(strandMorph θ hP M N).val * x.val, mul_mem_klrwHom x.2 (strandMorph θ hP M N).2⟩ =
      transitionPoly θ Y M N * sourceEquiv θ hP Y M x := by
  rw [sourceEquiv_mul, sourceEquiv_strandMorph, mul_one]

/-- Two diagrams without double crossings compose to the transition polynomial times the diagram
without double crossings. -/
theorem sourceEquiv_strandMorph_mul_strandMorph :
    sourceEquiv θ hP Y N ⟨(strandMorph θ hP M N).val * (strandMorph θ hP Y M).val,
        mul_mem_klrwHom (strandMorph θ hP Y M).2 (strandMorph θ hP M N).2⟩ =
      transitionPoly θ Y M N := by
  rw [sourceEquiv_strandMorph_mul, sourceEquiv_strandMorph, mul_one]

end KLRW
