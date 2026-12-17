/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.PolynomialRep.Operator

/-! # Identities between the operators of dots and crossings

This file proves the identities between the operators `dotOp` and `crossOp` of
`KLRW/PolynomialRep/Operator.lean` behind the defining relations of the KLRW algebra. They are
statements about polynomials in variables indexed by any type `σ`, and do not mention the objects
of the KLRW algebra; `KLRW/PolynomialRep/Relations.lean` specializes them to the positions of a
crossing or a braid.

## Main statements

* `KLRW.crossOp_crossOp_of_ne`: a bigon of distinct strands multiplies by the product of two
  crossing factors, which `KLRW.crossFactor_mul_crossFactor_black_black_of_adj`, ... evaluate.
* `KLRW.dotOp_crossOp_left`, `KLRW.dotOp_crossOp_right`: dots slide through crossings of
  distinct strands; `KLRW.X_mul_crossOp_sub_crossOp_X_mul`,
  `KLRW.crossOp_X_mul_sub_X_mul_crossOp`: the defect `r_i` for two black strands labeled `i`.
* `KLRW.crossOp_comm`, `KLRW.crossOp_dotOp_of_ne`, `KLRW.dotOp_comm`: operators in disjoint
  variables commute.
* `KLRW.crossOp_braid_of_ne_of_ne_of_ne`, `KLRW.crossOp_braid_of_left_eq`,
  `KLRW.crossOp_braid_of_right_eq`, `KLRW.crossOp_braid_sub_of_outer_eq`: the braid relation,
  and its defect when the two outer strands are black with the same label, which
  `KLRW.braid_defect_black_of_adj`, ... evaluate; `KLRW.crossOp_braid` collects the cases without
  defect.

## Notation in docstrings

`s_{pq} = rename (Equiv.swap p q)`, `∂_{pq} = divDiff p q`, and `Q_{d,d'}(p, q)` is
`crossFactor θ P d d' p q`. A braid `[L, R, L]` of the strands `a`, `b`, `c` at the positions
`p`, `q`, `r` acts by `crossOp b c p q ∘ crossOp a c q r ∘ crossOp a b p q`.
-/

@[expose] public section

/-! ## Renaming by swaps in three variables -/

namespace MvPolynomial

variable {σ S : Type*} [CommRing S] [DecidableEq σ] {p q r : σ}

/-- The braid relation `s_{pq} s_{qr} s_{pq} = s_{qr} s_{pq} s_{qr}` for swaps of variables. -/
lemma rename_swap_braid (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (f : MvPolynomial σ S) :
    rename (Equiv.swap p q) (rename (Equiv.swap q r) (rename (Equiv.swap p q) f)) =
      rename (Equiv.swap q r) (rename (Equiv.swap p q) (rename (Equiv.swap q r) f)) := by
  simp only [rename_rename]
  refine congrArg (fun e => rename e f) (_root_.funext fun z => ?_)
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  grind

/-- `∂_{qr} s_{pq} s_{qr} = s_{pq} s_{qr} ∂_{pq}`. -/
lemma divDiff_rename_swap_rename_swap_left (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : MvPolynomial σ S) :
    divDiff q r (rename (Equiv.swap p q) (rename (Equiv.swap q r) f)) =
      rename (Equiv.swap p q) (rename (Equiv.swap q r) (divDiff p q f)) := by
  rw [rename_divDiff (Equiv.injective _), rename_divDiff (Equiv.injective _)]
  simp [Equiv.swap_apply_of_ne_of_ne, hpq, hpr, hpr.symm, hqr.symm]

/-- `∂_{pq} s_{qr} s_{pq} = s_{qr} s_{pq} ∂_{qr}`. -/
lemma divDiff_rename_swap_rename_swap_right (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : MvPolynomial σ S) :
    divDiff p q (rename (Equiv.swap q r) (rename (Equiv.swap p q) f)) =
      rename (Equiv.swap q r) (rename (Equiv.swap p q) (divDiff q r f)) := by
  rw [rename_divDiff (Equiv.injective _), rename_divDiff (Equiv.injective _)]
  simp [Equiv.swap_apply_of_ne_of_ne, hpq, hpr, hpr.symm, hqr.symm]

end MvPolynomial

namespace KLRW

open MvPolynomial

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]
  {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {σ : Type*} [DecidableEq σ]

/-! ## Bigons -/

section Bigon

/-- A crossing of two red strands is zero. -/
lemma crossOp_eq_zero_of_color {d d' : StrandData V numRed} (hd : d.color = .red)
    (hd' : d'.color = .red) (p q : σ) : crossOp θ P d d' p q = 0 := by
  cases d with
  | black => simp at hd
  | red m =>
    cases d' with
    | black => simp at hd'
    | red m' => exact crossOp_red_red m m' p q

/-- A bigon of two distinct strands multiplies by the product of the two crossing factors. -/
lemma crossOp_crossOp_of_ne {d d' : StrandData V numRed} (h : d ≠ d') (p q : σ)
    (f : MvPolynomial σ S) :
    crossOp θ P d' d p q (crossOp θ P d d' p q f) =
      crossFactor θ P d' d p q * crossFactor θ P d d' q p * f := by
  rw [crossOp_of_ne (Ne.symm h), crossOp_of_ne h, map_mul,
    rename_leftInverse (Equiv.swap_apply_self p q) f, rename_crossFactor, Equiv.swap_apply_left,
    Equiv.swap_apply_right, mul_assoc]

omit [DecidableEq σ] in
/-- The bigon factor of two black strands with adjacent labels. -/
lemma crossFactor_mul_crossFactor_black_black_of_adj {i j : V} (h : Γ.Adj i j) (p q : σ) :
    crossFactor θ P (.black j) (.black i) p q * crossFactor θ P (.black i) (.black j) q p =
      C (θ.t ⟨(i, j), h⟩) * X p + C (θ.t ⟨(j, i), h.symm⟩) * X q := by
  rcases lt_or_gt_of_ne h.ne with hij | hij
  · rw [crossFactor_black_black_of_adj_of_lt h.symm hij,
      crossFactor_black_black_of_not (fun h' => (lt_asymm hij h'.2)), mul_one]
  · rw [crossFactor_black_black_of_not (fun h' => (lt_asymm hij h'.2)),
      crossFactor_black_black_of_adj_of_lt h hij, one_mul, add_comm]

omit [DecidableEq σ] in
/-- The bigon factor of two black strands with distinct, non-adjacent labels. -/
lemma crossFactor_mul_crossFactor_black_black_of_not_adj {i j : V} (h : ¬ Γ.Adj i j)
    (p q : σ) :
    crossFactor θ P (.black j) (.black i) p q * crossFactor θ P (.black i) (.black j) q p = 1 := by
  rw [crossFactor_black_black_of_not (fun h' => h h'.1.symm),
    crossFactor_black_black_of_not (fun h' => h h'.1), one_mul]

omit [DecidableEq σ] in
/-- The bigon factor of a red strand (left) and a black strand (right). -/
lemma crossFactor_mul_crossFactor_red_black (m : Fin numRed) (i : V) (p q : σ) :
    crossFactor θ P (.black i) (.red m) p q * crossFactor θ P (.red m) (.black i) q p =
      C (θ.u i ^ P.redStrands m i) * X q ^ P.redStrands m i := by
  rw [crossFactor_black_red, crossFactor_red_black, mul_one, mul_pow, map_pow]

omit [DecidableEq σ] in
/-- The bigon factor of a black strand (left) and a red strand (right). -/
lemma crossFactor_mul_crossFactor_black_red (i : V) (m : Fin numRed) (p q : σ) :
    crossFactor θ P (.red m) (.black i) p q * crossFactor θ P (.black i) (.red m) q p =
      C (θ.u i ^ P.redStrands m i) * X p ^ P.redStrands m i := by
  rw [crossFactor_black_red, crossFactor_red_black, one_mul, mul_pow, map_pow]

/-- A bigon of two black strands with the same label is zero. -/
lemma crossOp_crossOp_black_self (i : V) (p q : σ) (f : MvPolynomial σ S) :
    crossOp θ P (.black i) (.black i) p q (crossOp θ P (.black i) (.black i) p q f) = 0 := by
  simp

end Bigon

/-! ## Dots and crossings -/

section Dot

omit [LinearOrder V] [DecidableEq σ] in
/-- Dots commute. -/
lemma dotOp_comm (d e : StrandData V numRed) (p q : σ) (f : MvPolynomial σ S) :
    dotOp e q (dotOp d p f) = dotOp d p (dotOp e q f) := by
  cases d <;> cases e <;> simp [mul_left_comm]

/-- A crossing is linear over the polynomials symmetric in its two variables. -/
lemma crossOp_mul_of_rename_swap_eq (d d' : StrandData V numRed) {p q : σ}
    {g : MvPolynomial σ S} (hg : rename (Equiv.swap p q) g = g) (f : MvPolynomial σ S) :
    crossOp θ P d d' p q (g * f) = g * crossOp θ P d d' p q f := by
  by_cases hd : d = d'
  · subst hd
    cases d
    · simp [divDiff_mul_of_rename_swap_eq f hg]
    · simp
  · rw [crossOp_of_ne hd, crossOp_of_ne hd, map_mul, hg, mul_left_comm]

/-- A dot commutes with a crossing of two other positions. -/
lemma crossOp_dotOp_of_ne (e : StrandData V numRed) {x p q : σ} (hp : x ≠ p) (hq : x ≠ q)
    (d d' : StrandData V numRed) (f : MvPolynomial σ S) :
    crossOp θ P d d' p q (dotOp e x f) = dotOp e x (crossOp θ P d d' p q f) := by
  cases e
  · exact crossOp_mul_of_rename_swap_eq d d'
      (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hp hq]) f
  · simp

/-- Unless the strands are equal, a dot on the right strand slides through a crossing to the left
strand. -/
lemma dotOp_crossOp_left {d d' : StrandData V numRed} (h : d ≠ d') (p q : σ)
    (f : MvPolynomial σ S) :
    dotOp d' p (crossOp θ P d d' p q f) = crossOp θ P d d' p q (dotOp d' q f) := by
  cases d'
  · rw [dotOp_black, dotOp_black, crossOp_of_ne h, crossOp_of_ne h, map_mul, rename_X,
      Equiv.swap_apply_right, mul_left_comm]
  · simp

/-- Unless the strands are equal, a dot on the left strand slides through a crossing to the right
strand. -/
lemma dotOp_crossOp_right {d d' : StrandData V numRed} (h : d ≠ d') (p q : σ)
    (f : MvPolynomial σ S) :
    dotOp d q (crossOp θ P d d' p q f) = crossOp θ P d d' p q (dotOp d p f) := by
  cases d
  · rw [dotOp_black, dotOp_black, crossOp_of_ne h, crossOp_of_ne h, map_mul, rename_X,
      Equiv.swap_apply_left, mul_left_comm]
  · simp

/-- A crossing of two black strands labeled `i`, then a dot on the left strand, minus a dot on
the right strand, then the crossing, is multiplication by `r_i`. -/
lemma X_mul_crossOp_sub_crossOp_X_mul (i : V) {p q : σ} (h : p ≠ q) (f : MvPolynomial σ S) :
    X p * crossOp θ P (.black i) (.black i) p q f -
      crossOp θ P (.black i) (.black i) p q (X q * f) = θ.r i • f := by
  simp only [crossOp_black_self, divDiff_X_right_mul _ h, smul_eq_C_mul]
  ring

/-- A dot on the left strand, then a crossing of two black strands labeled `i`, minus the
crossing, then a dot on the right strand, is multiplication by `r_i`. -/
lemma crossOp_X_mul_sub_X_mul_crossOp (i : V) {p q : σ} (h : p ≠ q) (f : MvPolynomial σ S) :
    crossOp θ P (.black i) (.black i) p q (X p * f) -
      X q * crossOp θ P (.black i) (.black i) p q f = θ.r i • f := by
  simp only [crossOp_black_self, divDiff_X_left_mul _ h, smul_eq_C_mul]
  ring

end Dot

/-! ## Crossings in disjoint variables -/

section Far

variable {p q x y : σ}

/-- A crossing factor is symmetric in two variables it does not involve. -/
lemma rename_swap_crossFactor_of_ne (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyq : y ≠ q)
    (d d' : StrandData V numRed) :
    rename (Equiv.swap x y) (crossFactor θ P d d' p q) = crossFactor θ P d d' p q := by
  rw [rename_crossFactor, Equiv.swap_apply_of_ne_of_ne hxp.symm hyp.symm,
    Equiv.swap_apply_of_ne_of_ne hxq.symm hyq.symm]

/-- A crossing commutes with swapping two other variables. -/
lemma rename_swap_crossOp (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p) (hyq : y ≠ q)
    (d d' : StrandData V numRed) (f : MvPolynomial σ S) :
    rename (Equiv.swap x y) (crossOp θ P d d' p q f) =
      crossOp θ P d d' p q (rename (Equiv.swap x y) f) := by
  by_cases hd : d = d'
  · subst hd
    cases d
    · simp [rename_divDiff (Equiv.injective _), Equiv.swap_apply_of_ne_of_ne hxp.symm hyp.symm,
        Equiv.swap_apply_of_ne_of_ne hxq.symm hyq.symm]
    · simp
  · rw [crossOp_of_ne hd, crossOp_of_ne hd, map_mul, rename_swap_crossFactor_of_ne hxp hxq hyp hyq,
      rename_swap_rename_swap_comm _ hxp hxq hyp hyq]

/-- A crossing commutes with a divided difference in two other variables. -/
lemma divDiff_crossOp (hpq : p ≠ q) (hxy : x ≠ y) (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p)
    (hyq : y ≠ q) (d d' : StrandData V numRed) (f : MvPolynomial σ S) :
    divDiff x y (crossOp θ P d d' p q f) = crossOp θ P d d' p q (divDiff x y f) := by
  by_cases hd : d = d'
  · subst hd
    cases d
    · simp [divDiff_comm f hxy hpq hxp hxq hyp hyq]
    · simp
  · rw [crossOp_of_ne hd, crossOp_of_ne hd,
      divDiff_mul_of_rename_swap_eq _ (rename_swap_crossFactor_of_ne hxp hxq hyp hyq d d'),
      rename_divDiff (Equiv.injective _), Equiv.swap_apply_of_ne_of_ne hxp hxq,
      Equiv.swap_apply_of_ne_of_ne hyp hyq]

/-- Crossings at disjoint pairs of variables commute. -/
lemma crossOp_comm (hpq : p ≠ q) (hxy : x ≠ y) (hxp : x ≠ p) (hxq : x ≠ q) (hyp : y ≠ p)
    (hyq : y ≠ q) (d d' e e' : StrandData V numRed) (f : MvPolynomial σ S) :
    crossOp θ P d d' p q (crossOp θ P e e' x y f) =
      crossOp θ P e e' x y (crossOp θ P d d' p q f) := by
  by_cases he : e = e'
  · subst he
    cases e
    · simp [divDiff_crossOp hpq hxy hxp hxq hyp hyq]
    · simp
  · rw [crossOp_of_ne he, crossOp_of_ne he,
      crossOp_mul_of_rename_swap_eq _ _
        (rename_swap_crossFactor_of_ne hxp.symm hyp.symm hxq.symm hyq.symm e e'),
      rename_swap_crossOp hxp hxq hyp hyq]

end Far

/-! ## Braids -/

section Braid

variable {p q r : σ}

/-- The braid relation for three pairwise distinct strands: both sides multiply by
`Q_{bc}(p, q) Q_{ac}(p, r) Q_{ab}(q, r)` after the same permutation of the variables. -/
theorem crossOp_braid_of_ne_of_ne_of_ne (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {a b c : StrandData V numRed} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : MvPolynomial σ S) :
    crossOp θ P b c p q (crossOp θ P a c q r (crossOp θ P a b p q f)) =
      crossOp θ P a b q r (crossOp θ P a c p q (crossOp θ P b c q r f)) := by
  simp only [crossOp_of_ne hab, crossOp_of_ne hac, crossOp_of_ne hbc, map_mul, rename_crossFactor,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, hpq, hpr,
    hpr.symm, hqr.symm, not_false_eq_true]
  rw [rename_swap_braid hpq hpr hqr]
  ring

/-- The braid relation when the first two strands are equal. -/
theorem crossOp_braid_of_left_eq (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (a c : StrandData V numRed) (f : MvPolynomial σ S) :
    crossOp θ P a c p q (crossOp θ P a c q r (crossOp θ P a a p q f)) =
      crossOp θ P a a q r (crossOp θ P a c p q (crossOp θ P a c q r f)) := by
  by_cases hac : a = c
  · subst hac
    cases a
    · simp [divDiff_braid f hpq hpr hqr]
    · simp
  cases a with
  | red m => simp
  | black i =>
    have hsym : rename (Equiv.swap q r)
        (crossFactor θ P (.black i) c p q * crossFactor θ P (.black i) c p r) =
          crossFactor θ P (.black i) c p q * crossFactor θ P (.black i) c p r := by
      simp [rename_crossFactor, Equiv.swap_apply_of_ne_of_ne, hpq, hpr, mul_comm]
    simp only [crossOp_black_self, crossOp_of_ne hac, map_mul, map_smul, rename_crossFactor,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, hpr.symm, hqr.symm,
      not_false_eq_true]
    rw [← mul_assoc _ _ (rename (Equiv.swap p q) (rename (Equiv.swap q r) f)),
      divDiff_mul_of_rename_swap_eq _ hsym,
      divDiff_rename_swap_rename_swap_left hpq hpr hqr]
    simp only [smul_eq_C_mul]
    ring

/-- The braid relation when the last two strands are equal. -/
theorem crossOp_braid_of_right_eq (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (a b : StrandData V numRed) (f : MvPolynomial σ S) :
    crossOp θ P b b p q (crossOp θ P a b q r (crossOp θ P a b p q f)) =
      crossOp θ P a b q r (crossOp θ P a b p q (crossOp θ P b b q r f)) := by
  by_cases hab : a = b
  · subst hab
    exact crossOp_braid_of_left_eq hpq hpr hqr a a f
  cases b with
  | red m => simp
  | black i =>
    have hsym : rename (Equiv.swap p q)
        (crossFactor θ P a (.black i) q r * crossFactor θ P a (.black i) p r) =
          crossFactor θ P a (.black i) q r * crossFactor θ P a (.black i) p r := by
      simp [rename_crossFactor, Equiv.swap_apply_of_ne_of_ne, hpr.symm, hqr.symm, mul_comm]
    simp only [crossOp_black_self, crossOp_of_ne hab, map_mul, map_smul, rename_crossFactor,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne, ne_eq, hpq, hpr, not_false_eq_true]
    rw [← mul_assoc, divDiff_mul_of_rename_swap_eq _ hsym,
      divDiff_rename_swap_rename_swap_right hpq hpr hqr]
    simp only [smul_eq_C_mul]
    ring

/-- The braid relation when the outer strands are red with the same label: both sides are
zero. -/
theorem crossOp_braid_of_outer_red (p q r : σ) (m : Fin numRed) (b : StrandData V numRed)
    (f : MvPolynomial σ S) :
    crossOp θ P b (.red m) p q (crossOp θ P (.red m) (.red m) q r (crossOp θ P (.red m) b p q f)) =
      crossOp θ P (.red m) b q r
        (crossOp θ P (.red m) (.red m) p q (crossOp θ P b (.red m) q r f)) := by
  simp

/-- The defect of the braid relation when the outer strands are black with the label `i` and the
middle strand `b` is different: multiplication by `r_i` times
`Q_{b,i}(p, q) ∂_{pr} Q_{i,b}(q, p) - Q_{i,b}(q, r) ∂_{pr} Q_{b,i}(r, q)`. -/
theorem crossOp_braid_sub_of_outer_eq (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (i : V)
    {b : StrandData V numRed} (hb : .black i ≠ b) (f : MvPolynomial σ S) :
    crossOp θ P b (.black i) p q
        (crossOp θ P (.black i) (.black i) q r (crossOp θ P (.black i) b p q f)) -
      crossOp θ P (.black i) b q r
        (crossOp θ P (.black i) (.black i) p q (crossOp θ P b (.black i) q r f)) =
      θ.r i • ((crossFactor θ P b (.black i) p q * divDiff p r (crossFactor θ P (.black i) b q p) -
        crossFactor θ P (.black i) b q r * divDiff p r (crossFactor θ P b (.black i) r q)) *
          f) := by
  simp only [crossOp_black_self, crossOp_of_ne hb, crossOp_of_ne hb.symm, map_mul, map_smul,
    rename_crossFactor, rename_divDiff (Equiv.injective _),
    rename_leftInverse (Equiv.swap_apply_self _ _) _, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, hpq, hpr, hpr.symm, hqr.symm,
    not_false_eq_true]
  simp only [divDiff_mul, rename_crossFactor, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne, ne_eq, hqr, hpq.symm, not_false_eq_true, smul_eq_C_mul]
  ring

/-! ### The defect of a braid with equal outer strands -/

/-- The defect of a braid of black strands `i`, `j`, `i` with `i`, `j` adjacent is `t_{ij}`, in
both orientations of the edge. -/
lemma braid_defect_black_of_adj (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {i j : V}
    (h : Γ.Adj i j) :
    crossFactor θ P (.black j) (.black i) p q *
        divDiff p r (crossFactor θ P (.black i) (.black j) q p) -
      crossFactor θ P (.black i) (.black j) q r *
        divDiff p r (crossFactor θ P (.black j) (.black i) r q) = C (θ.t ⟨(i, j), h⟩) := by
  rcases lt_or_gt_of_ne h.ne with hij | hij
  · simp only [crossFactor_black_black_of_not (fun h' : Γ.Adj i j ∧ j < i => lt_asymm hij h'.2),
      crossFactor_black_black_of_adj_of_lt h.symm hij]
    simp [divDiff_mul, hpr, divDiff_X_of_ne hpq.symm hqr]
  · simp only [crossFactor_black_black_of_not (fun h' : Γ.Adj j i ∧ i < j => lt_asymm hij h'.2),
      crossFactor_black_black_of_adj_of_lt h hij]
    simp [divDiff_mul, hpr, divDiff_X_of_ne hpq.symm hqr]

/-- The defect of a braid of black strands `i`, `j`, `i` with `i ≠ j` not adjacent is zero. -/
lemma braid_defect_black_of_not_adj (p q r : σ) {i j : V} (h : ¬ Γ.Adj i j) :
    crossFactor θ P (.black j) (.black i) p q *
        divDiff p r (crossFactor θ P (.black i) (.black j) q p) -
      crossFactor θ P (.black i) (.black j) q r *
        divDiff p r (crossFactor θ P (.black j) (.black i) r q) = 0 := by
  simp only [crossFactor_black_black_of_not (fun h' : Γ.Adj i j ∧ j < i => h h'.1),
    crossFactor_black_black_of_not (fun h' : Γ.Adj j i ∧ i < j => h h'.1.symm), divDiff_one,
    sub_self]

/-- The defect of a braid of black strands `i` around a red strand `m` is
`u_iⁿ ∑_{a < n} X_p^a X_r^(n - 1 - a)`, where `n = ⟨αᵢ^∨, λₘ⟩`. -/
lemma braid_defect_red (q : σ) (hpr : p ≠ r) (i : V) (m : Fin numRed) :
    crossFactor θ P (.red m) (.black i) p q *
        divDiff p r (crossFactor θ P (.black i) (.red m) q p) -
      crossFactor θ P (.black i) (.red m) q r *
        divDiff p r (crossFactor θ P (.red m) (.black i) r q) =
      C (θ.u i ^ P.redStrands m i) *
        ∑ a ∈ Finset.range (P.redStrands m i), X p ^ a * X r ^ (P.redStrands m i - 1 - a) := by
  rw [crossFactor_red_black, crossFactor_red_black, divDiff_one, mul_zero, sub_zero,
    one_mul, crossFactor_black_red, mul_pow, ← map_pow,
    divDiff_mul_of_rename_swap_eq _ (rename_C _ _), divDiff_X_pow hpr]

/-- The braid relation holds unless the outer strands are black with the same label `i` and the
middle strand is black with a label adjacent to `i` or red. -/
theorem crossOp_braid (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {a b c : StrandData V numRed}
    (hadj : ∀ i j, a = .black i → b = .black j → c = .black i → ¬ Γ.Adj i j)
    (hred : ∀ i m, a = .black i → b = .red m → c = .black i → False) (f : MvPolynomial σ S) :
    crossOp θ P b c p q (crossOp θ P a c q r (crossOp θ P a b p q f)) =
      crossOp θ P a b q r (crossOp θ P a c p q (crossOp θ P b c q r f)) := by
  by_cases hab : a = b
  · subst hab
    exact crossOp_braid_of_left_eq hpq hpr hqr a c f
  by_cases hbc : b = c
  · subst hbc
    exact crossOp_braid_of_right_eq hpq hpr hqr a b f
  by_cases hac : a = c
  swap
  · exact crossOp_braid_of_ne_of_ne_of_ne hpq hpr hqr hab hac hbc f
  subst hac
  cases a with
  | red m => exact crossOp_braid_of_outer_red p q r m b f
  | black i =>
    rw [← sub_eq_zero, crossOp_braid_sub_of_outer_eq hpq hpr hqr i hab]
    cases b with
    | black j =>
      rw [braid_defect_black_of_not_adj p q r (hadj i j rfl rfl rfl), zero_mul, smul_zero]
    | red m => exact (hred i m rfl rfl rfl).elim

end Braid

end KLRW
