/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Basic

/-! # Intertwiners in the KLRW algebra

The intertwiner `φ` at a crossing `k` of a state `N` is a corrected crossing through which every
dot slides without a correction term. If the two strands are black with the same label `i`, it is
`φ = ψ (x_L - x_R) - r_i e_N`, where `ψ` is the crossing and `x_L`, `x_R` are the dots on the left
and on the right strand; otherwise it is the crossing `ψ`. In the polynomial representation it
swaps the two variables and multiplies by a polynomial, in all cases.

## Main definitions

* `KLRW.interMorph θ N k`: the intertwiner at the crossing `k` of `N`.
* `KLRW.interOp θ P d d' p q`: its operator in the polynomial representation.

## Main statements

* `KLRW.wordMorph_dot_mul_interMorph`: a dot slides through an intertwiner, without correction.
* `KLRW.wordMorph_cross_mul_interMorph_of_sameBlack`: `ψ φ = -r_i ψ` for two black strands with the
  label `i`.
* `KLRW.wordMorph_cross_mul_interMorph_of_far`: an intertwiner commutes with a distant crossing.
* `KLRW.polyRep_interMorph`: the intertwiner acts by `KLRW.interOp`.
* `KLRW.wordMorph_cross_mul_interMorph_mul_interMorph`: **the braid identity.** If a black strand
  crosses two strands through intertwiners, then a crossing of these two strands moves from the top
  to the bottom, without a correction term and for all labels.

## Implementation notes

The braid identity is proved in the polynomial representation, which is faithful for the universal
parameters, and then specialized to all parameters.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

/-! ## The intertwiner -/

section Intertwiner

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S]
variable (θ : KLRWParams S Γ) (N : KLRWObject P) {k : Fin (P.numStrands - 1)}

/-- The intertwiner at the crossing `k` of `N`, a morphism from `N` to `N.afterCross k`. For two
black strands with the same label `i` it is `ψ_k (x_L - x_R) - r_i e_N`, where `x_L` and `x_R` are
the dots on the left and on the right strand; for all other strands it is the crossing `ψ_k`. -/
def interMorph (k : Fin (P.numStrands - 1)) : KLRWAlg θ P :=
  match N.strandSeq (adjLeft k), N.strandSeq (adjRight k) with
  | .black i, .black j =>
      if i = j then
        wordMorph θ N [.cross k, .dot (adjLeft k)] - wordMorph θ N [.cross k, .dot (adjRight k)] -
          θ.r i • idemMorph θ N
      else wordMorph θ N [.cross k]
  | _, _ => wordMorph θ N [.cross k]

/-- The product of two moves, one after the other, is a word of length two. -/
lemma wordMorph_singleton_mul_singleton (op op' : StrandGenOp P) :
    wordMorph θ (op'.apply N) [op] * wordMorph θ N [op'] = wordMorph θ N [op, op'] :=
  (wordMorph_cons θ N op [op']).symm

variable {N}

/-- The intertwiner of two black strands with the same label. -/
lemma interMorph_of_sameBlack {i : V} (h : N.SameBlack k i) :
    interMorph θ N k = wordMorph θ N [.cross k, .dot (adjLeft k)] -
      wordMorph θ N [.cross k, .dot (adjRight k)] - θ.r i • idemMorph θ N := by
  simp [interMorph, h.1, h.2]

/-- The intertwiner of two strands that are not black with the same label is the crossing. -/
lemma interMorph_of_not_sameBlack (h : ∀ i, ¬ N.SameBlack k i) :
    interMorph θ N k = wordMorph θ N [.cross k] := by
  unfold interMorph
  split
  · next i j hi hj => exact ite_eq_right fun hij => h i ⟨hi, by rw [hj, hij]⟩
  · rfl

variable (N k) in
/-- The intertwiner at `k` is a morphism from `N` to `N.afterCross k`. -/
lemma interMorph_mem_klrwHom : interMorph θ N k ∈ klrwHom θ N (N.afterCross k) := by
  by_cases h : ∃ i, N.SameBlack k i
  · obtain ⟨i, h⟩ := h
    have hN : idemMorph θ N ∈ klrwHom θ N (N.afterCross k) := by
      rw [N.afterCross_of_sameBlack h]
      exact idemMorph_mem_klrwHom
    rw [interMorph_of_sameBlack θ h]
    exact sub_mem (sub_mem (wordMorph_mem_klrwHom θ N [.cross k, .dot (adjLeft k)])
      (wordMorph_mem_klrwHom θ N [.cross k, .dot (adjRight k)])) (Submodule.smul_mem _ _ hN)
  · rw [interMorph_of_not_sameBlack θ (not_exists.mp h)]
    exact wordMorph_mem_klrwHom θ N [.cross k]

variable (N k) in
/-- Specializing the parameters maps intertwiners to intertwiners. -/
@[simp] lemma baseChange_interMorph {T : Type*} [CommRing T] (f : S →+* T) :
    KLRWAlg.baseChange f θ (interMorph θ N k) = interMorph (θ.map f) N k := by
  by_cases h : ∃ i, N.SameBlack k i
  · obtain ⟨i, h⟩ := h
    simp [interMorph_of_sameBlack _ h]
  · simp [interMorph_of_not_sameBlack _ (not_exists.mp h)]

/-! ## Dots and crossings -/

/-- The intertwiner of two black strands with the same label, as a product: the crossing after the
difference of the dots, minus `r_i`. -/
lemma interMorph_eq_cross_mul {i : V} (h : N.SameBlack k i) :
    interMorph θ N k = wordMorph θ N [.cross k] * wordMorph θ N [.dot (adjLeft k)] -
      wordMorph θ N [.cross k] * wordMorph θ N [.dot (adjRight k)] - θ.r i • idemMorph θ N := by
  rw [interMorph_of_sameBlack θ h, ← wordMorph_singleton_mul_singleton,
    ← wordMorph_singleton_mul_singleton]
  rfl

/-- For two black strands labeled `i`: `x_L ψ = ψ x_R + r_i` and `x_R ψ = ψ x_L - r_i`, as
products. -/
lemma wordMorph_dot_mul_cross_of_sameBlack {i : V} (h : N.SameBlack k i) :
    wordMorph θ N [.dot (adjLeft k)] * wordMorph θ N [.cross k] =
        wordMorph θ N [.cross k] * wordMorph θ N [.dot (adjRight k)] + θ.r i • idemMorph θ N ∧
      wordMorph θ N [.dot (adjRight k)] * wordMorph θ N [.cross k] =
        wordMorph θ N [.cross k] * wordMorph θ N [.dot (adjLeft k)] - θ.r i • idemMorph θ N := by
  have hd (p : Fin P.numStrands) := wordMorph_singleton_mul_singleton θ N (.dot p) (.cross k)
  have hc (p : Fin P.numStrands) := wordMorph_singleton_mul_singleton θ N (.cross k) (.dot p)
  simp only [StrandGenOp.apply_cross, StrandGenOp.apply_dot, N.afterCross_of_sameBlack h] at hd hc
  rw [hd, hd, hc, hc]
  exact ⟨wordMorph_dot_cross_left θ h, wordMorph_dot_cross_right θ h⟩

/-- Two dots at the same state commute, as a product. -/
lemma wordMorph_dot_mul_dot_comm (p q : Fin P.numStrands) :
    wordMorph θ N [.dot p] * wordMorph θ N [.dot q] =
      wordMorph θ N [.dot q] * wordMorph θ N [.dot p] :=
  (wordMorph_singleton_mul_singleton θ N (.dot p) (.dot q)).trans
    ((wordMorph_dot_dot_comm θ N q p).trans
      (wordMorph_singleton_mul_singleton θ N (.dot q) (.dot p)).symm)

/-- A dot commutes with a crossing of two other strands, as a product. -/
lemma wordMorph_dot_mul_cross_of_ne {p : Fin P.numStrands} (hl : p ≠ adjLeft k)
    (hr : p ≠ adjRight k) :
    wordMorph θ (N.afterCross k) [.dot p] * wordMorph θ N [.cross k] =
      wordMorph θ N [.cross k] * wordMorph θ N [.dot p] :=
  (wordMorph_singleton_mul_singleton θ N (.dot p) (.cross k)).trans
    ((wordMorph_cross_dot_far_comm θ hl hr).trans
      (wordMorph_singleton_mul_singleton θ N (.cross k) (.dot p)).symm)

/-- The case of two black strands with the same label of `KLRW.wordMorph_dot_mul_interMorph`. -/
lemma wordMorph_dot_mul_interMorph_of_sameBlack {i : V} (h : N.SameBlack k i)
    (p : Fin P.numStrands) :
    wordMorph θ N [.dot p] * interMorph θ N k =
      interMorph θ N k * wordMorph θ N [.dot (adjSwap k p)] := by
  obtain ⟨hL, hR⟩ := wordMorph_dot_mul_cross_of_sameBlack θ h
  have hc := wordMorph_dot_mul_dot_comm θ (N := N)
  have he (q : Fin P.numStrands) : idemMorph θ N * wordMorph θ N [.dot q] = _ :=
    idemMorph_mul_wordMorph θ N [.dot q]
  simp only [interMorph_eq_cross_mul θ h, mul_sub, sub_mul, ← mul_assoc, mul_smul_comm,
    smul_mul_assoc, wordMorph_mul_idemMorph, he]
  by_cases hl : p = adjLeft k
  · subst hl
    simp only [hL, add_mul, smul_mul_assoc, he, adjSwap_adjLeft, mul_assoc,
      hc (adjRight k) (adjLeft k)]
    abel
  by_cases hr : p = adjRight k
  · subst hr
    simp only [hR, sub_mul, smul_mul_assoc, he, adjSwap_adjRight, mul_assoc,
      hc (adjRight k) (adjLeft k)]
    abel
  have hψ : wordMorph θ N [.dot p] * wordMorph θ N [.cross k] =
      wordMorph θ N [.cross k] * wordMorph θ N [.dot p] := by
    simpa [N.afterCross_of_sameBlack h] using wordMorph_dot_mul_cross_of_ne θ (N := N) hl hr
  simp only [adjSwap_apply_of_ne k hl hr, hψ, mul_assoc, hc _ p]

/-- **Dots slide through an intertwiner without a correction term.** The dot at the position `p`
after the intertwiner at `k` is the dot at the position `adjSwap k p` before it: the positions `k`
and `k + 1` are exchanged, every other position is fixed. -/
theorem wordMorph_dot_mul_interMorph (p : Fin P.numStrands) :
    wordMorph θ (N.afterCross k) [.dot p] * interMorph θ N k =
      interMorph θ N k * wordMorph θ N [.dot (adjSwap k p)] := by
  by_cases h : ∃ i, N.SameBlack k i
  · obtain ⟨i, h⟩ := h
    rw [N.afterCross_of_sameBlack h, wordMorph_dot_mul_interMorph_of_sameBlack θ h]
  replace h := not_exists.mp h
  rw [interMorph_of_not_sameBlack θ h]
  refine (wordMorph_singleton_mul_singleton θ N (.dot p) (.cross k)).trans (Eq.trans ?_
    (wordMorph_singleton_mul_singleton θ N (.cross k) (.dot (adjSwap k p))).symm)
  by_cases hl : p = adjLeft k
  · rw [hl, adjSwap_adjLeft, wordMorph_dot_slide_left θ h]
  by_cases hr : p = adjRight k
  · rw [hr, adjSwap_adjRight, wordMorph_dot_slide_right θ h]
  rw [adjSwap_apply_of_ne k hl hr, wordMorph_cross_dot_far_comm θ hl hr]

variable (N k) in
/-- A dot on the left strand after an intertwiner is the dot on the right strand before it. -/
lemma wordMorph_dot_adjLeft_mul_interMorph :
    wordMorph θ (N.afterCross k) [.dot (adjLeft k)] * interMorph θ N k =
      interMorph θ N k * wordMorph θ N [.dot (adjRight k)] := by
  rw [wordMorph_dot_mul_interMorph, adjSwap_adjLeft]

variable (N k) in
/-- A dot on the right strand after an intertwiner is the dot on the left strand before it. -/
lemma wordMorph_dot_adjRight_mul_interMorph :
    wordMorph θ (N.afterCross k) [.dot (adjRight k)] * interMorph θ N k =
      interMorph θ N k * wordMorph θ N [.dot (adjLeft k)] := by
  rw [wordMorph_dot_mul_interMorph, adjSwap_adjRight]

/-- A dot on another strand commutes with an intertwiner. -/
lemma wordMorph_dot_mul_interMorph_of_ne {p : Fin P.numStrands} (hl : p ≠ adjLeft k)
    (hr : p ≠ adjRight k) :
    wordMorph θ (N.afterCross k) [.dot p] * interMorph θ N k =
      interMorph θ N k * wordMorph θ N [.dot p] := by
  rw [wordMorph_dot_mul_interMorph, adjSwap_apply_of_ne k hl hr]

/-- **A crossing after the intertwiner** of two black strands with the label `i` is `-r_i` times the
crossing: `ψ φ = -r_i ψ`. -/
theorem wordMorph_cross_mul_interMorph_of_sameBlack {i : V} (h : N.SameBlack k i) :
    wordMorph θ N [.cross k] * interMorph θ N k = -(θ.r i • wordMorph θ N [.cross k]) := by
  have h₂ : wordMorph θ N [.cross k] * wordMorph θ N [.cross k] = 0 := by
    simpa [N.afterCross_of_sameBlack h, wordMorph_bigon_same θ h] using
      wordMorph_singleton_mul_singleton θ N (.cross k) (.cross k)
  simp only [interMorph_eq_cross_mul θ h, mul_sub, ← mul_assoc, h₂, zero_mul, sub_zero, zero_sub,
    mul_smul_comm, wordMorph_mul_idemMorph]

/-- **An intertwiner commutes with a distant crossing.** -/
theorem wordMorph_cross_mul_interMorph_of_far {l : Fin (P.numStrands - 1)}
    (hkl : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordMorph θ (N.afterCross k) [.cross l] * interMorph θ N k =
      interMorph θ (N.afterCross l) k * wordMorph θ N [.cross l] := by
  have hs (i : V) : (N.afterCross l).SameBlack k i ↔ N.SameBlack k i := by
    simp only [KLRWObject.SameBlack, KLRWObject.AtCross, KLRWObject.afterCross_strandSeq_apply,
      adjSwap_adjLeft_of_far hkl, adjSwap_adjRight_of_far hkl, ite_self]
  have hψ : wordMorph θ (N.afterCross k) [.cross l] * wordMorph θ N [.cross k] =
      wordMorph θ (N.afterCross l) [.cross k] * wordMorph θ N [.cross l] :=
    (wordMorph_singleton_mul_singleton θ N (.cross l) (.cross k)).trans
      ((wordMorph_cross_cross_comm θ hkl).trans
        (wordMorph_singleton_mul_singleton θ N (.cross k) (.cross l)).symm)
  by_cases h : ∃ i, N.SameBlack k i
  · obtain ⟨i, h⟩ := h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := adj_positions_ne_of_far hkl
    rw [N.afterCross_of_sameBlack h] at hψ ⊢
    have he : idemMorph θ (N.afterCross l) * wordMorph θ N [.cross l] = wordMorph θ N [.cross l] :=
      idemMorph_mul_wordMorph θ N [.cross l]
    simp only [interMorph_eq_cross_mul θ h, interMorph_eq_cross_mul θ ((hs i).mpr h), mul_sub,
      sub_mul, ← mul_assoc, hψ, mul_smul_comm, smul_mul_assoc, wordMorph_mul_idemMorph, he]
    simp only [mul_assoc, wordMorph_dot_mul_cross_of_ne θ h₁ h₂,
      wordMorph_dot_mul_cross_of_ne θ h₃ h₄]
  · replace h := not_exists.mp h
    rw [interMorph_of_not_sameBlack θ h,
      interMorph_of_not_sameBlack θ fun i hi => h i ((hs i).mp hi), hψ]

end Intertwiner

/-! ## The states at a braid whose left strand is black -/

section AtBraid

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed} {N : KLRWObject P} {b : Fin (P.numStrands - 2)}

/-- The black strand at the left position of a braid crosses the middle strand. -/
lemma KLRWObject.atBraid_afterCross_left_of_black
    (hb : (N.strandSeq (braidLeft b)).color = .black) :
    (N.afterCross (braidCrossLeft b)).AtBraid b (N.strandSeq (braidMid b))
      (N.strandSeq (braidLeft b)) (N.strandSeq (braidRight b)) := by
  simp [AtBraid, afterCross_strandSeq_apply, BothRed, hb, adjSwap_braid_apply]

/-- The black strand at the middle position of a braid crosses the right strand. -/
lemma KLRWObject.atBraid_afterCross_right_of_black
    (hb : (N.strandSeq (braidMid b)).color = .black) :
    (N.afterCross (braidCrossRight b)).AtBraid b (N.strandSeq (braidLeft b))
      (N.strandSeq (braidRight b)) (N.strandSeq (braidMid b)) := by
  simp [AtBraid, afterCross_strandSeq_apply, BothRed, hb, adjSwap_braid_apply]

/-- The black strand at the left position of a braid crosses the middle and the right strand. -/
lemma KLRWObject.atBraid_afterCross_afterCross_of_black
    (hb : (N.strandSeq (braidLeft b)).color = .black) :
    ((N.afterCross (braidCrossLeft b)).afterCross (braidCrossRight b)).AtBraid b
      (N.strandSeq (braidMid b)) (N.strandSeq (braidRight b)) (N.strandSeq (braidLeft b)) := by
  obtain ⟨h₁, h₂, h₃⟩ := atBraid_afterCross_left_of_black hb
  simpa only [h₁, h₂, h₃] using atBraid_afterCross_right_of_black
    (N := N.afterCross (braidCrossLeft b)) (b := b) (by rw [h₂, hb])

end AtBraid

/-! ## The operator of an intertwiner -/

section Operator

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]
variable (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) {σ : Type*} [DecidableEq σ]

/-- The scalar in the operator of the intertwiner of the strands `d` and `d'`: `r_i` for two black
strands with the same label `i`, and `1` otherwise. -/
def interScalar (d d' : StrandData V numRed) : S :=
  match d, d' with
  | .black i, .black j => if i = j then θ.r i else 1
  | _, _ => 1

/-- The operator of the intertwiner of the strands `d` (left) and `d'` (right) at the positions `p`
and `q`: it swaps the variables `X_p`, `X_q` and multiplies by the polynomial
`crossFactor θ P d d' p q` and by the scalar `interScalar θ d d'`. -/
noncomputable def interOp (d d' : StrandData V numRed) (p q : σ) :
    MvPolynomial σ S →ₗ[S] MvPolynomial σ S :=
  interScalar θ d d' • (LinearMap.mulLeft S (crossFactor θ P d d' p q) ∘ₗ
    (rename (Equiv.swap p q)).toLinearMap)

variable {θ P}

lemma interOp_apply (d d' : StrandData V numRed) (p q : σ) (f : MvPolynomial σ S) :
    interOp θ P d d' p q f =
      C (interScalar θ d d') * (crossFactor θ P d d' p q * rename (Equiv.swap p q) f) := by
  simp [interOp, smul_eq_C_mul]

/-- The operator of an intertwiner of two black strands with the label `i` is `r_i` times the swap
of the variables: `∂ (X_p - X_q) f - f` is `f` with `X_p` and `X_q` swapped. -/
lemma interOp_black_self (i : V) {p q : σ} (h : p ≠ q) (f : MvPolynomial σ S) :
    interOp θ P (.black i) (.black i) p q f =
      crossOp θ P (.black i) (.black i) p q (X p * f) -
        crossOp θ P (.black i) (.black i) p q (X q * f) - θ.r i • f := by
  rw [interOp_apply, crossFactor_black_black_of_not (fun h => Γ.irrefl h.1), interScalar,
    ite_eq_left rfl, crossOp_black_self, crossOp_black_self, divDiff_X_left_mul _ h,
    divDiff_X_right_mul _ h]
  simp only [smul_eq_C_mul]
  linear_combination C (θ.r i) * X_sub_X_mul_divDiff p q f

/-- The operator of an intertwiner of two strands that are not black with the same label is the
operator of the crossing. -/
lemma interOp_of_forall_ne {d d' : StrandData V numRed}
    (h : ∀ i, d = .black i → d' ≠ .black i) (p q : σ) :
    interOp θ P d d' p q = crossOp θ P d d' p q := by
  refine LinearMap.ext fun f => ?_
  rcases d with i | m <;> rcases d' with j | m'
  · have hij : i ≠ j := fun hij => h i rfl (congrArg _ hij.symm)
    rw [interOp_apply, crossOp_of_ne (by simpa using hij), interScalar, ite_eq_right hij, map_one,
      one_mul]
  · simp [interOp_apply, crossOp_of_ne, interScalar]
  · simp [interOp_apply, crossOp_of_ne, interScalar]
  · simp [interOp_apply]

/-- **The braid identity for the operators.** The crossing of the strands `x`, `y` commutes with the
intertwiners of the strand `a` with `x` and `y`. -/
theorem crossOp_interOp_interOp {p q r : σ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (a x y : StrandData V numRed) (f : MvPolynomial σ S) :
    crossOp θ P x y p q (interOp θ P a y q r (interOp θ P a x p q f)) =
      interOp θ P a x q r (interOp θ P a y p q (crossOp θ P x y q r f)) := by
  by_cases hxy : x = y
  · subst hxy
    cases x with
    | red m => simp
    | black j =>
      have hsym : rename (Equiv.swap p q)
          (crossFactor θ P a (.black j) q r * crossFactor θ P a (.black j) p r) =
            crossFactor θ P a (.black j) q r * crossFactor θ P a (.black j) p r := by
        simp [rename_crossFactor, Equiv.swap_apply_of_ne_of_ne, hpr.symm, hqr.symm, mul_comm]
      have hc : ∀ (c : S) g, divDiff p q (C c * g) = C c * divDiff p q g := fun c g => by
        rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      simp only [crossOp_black_self, interOp_apply, map_mul, rename_C, smul_eq_C_mul,
        rename_crossFactor, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne, ne_eq, hpq, hpr,
        not_false_eq_true, hc, mul_left_comm (crossFactor θ P a (.black j) q r) (C _)]
      rw [← mul_assoc (crossFactor θ P a (.black j) q r), divDiff_mul_of_rename_swap_eq _ hsym,
        divDiff_rename_swap_rename_swap_right hpq hpr hqr]
      ring
  · simp only [crossOp_of_ne hxy, interOp_apply, map_mul, rename_C, rename_crossFactor,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, hpq, hpr,
      hpr.symm, hqr.symm, not_false_eq_true]
    rw [rename_swap_braid hpq hpr hqr]
    ring

end Operator

/-! ## The braid identity -/

section PolyRep

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}
variable {N : KLRWObject P}

/-- **The intertwiner in the polynomial representation** acts from the component of `N` to the
component of `N.afterCross k` by the operator `KLRW.interOp`. -/
theorem polyRep_interMorph (N : KLRWObject P) (k : Fin (P.numStrands - 1))
    (v : KLRWObject P → MvPolynomial (Fin P.numStrands) S) :
    polyRep θ (interMorph θ N k) v = Pi.single (N.afterCross k)
      (interOp θ P (N.strandSeq (adjLeft k)) (N.strandSeq (adjRight k)) (adjLeft k) (adjRight k)
        (v N)) := by
  by_cases h : ∃ i, N.SameBlack k i
  · obtain ⟨i, h⟩ := h
    rw [interMorph_of_sameBlack θ h, h.1, h.2, interOp_black_self i (adjLeft_ne_adjRight k),
      ← wordMorph_nil]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, polyRep_wordMorph,
      wordAction_pair, opAction_cross, opAction_dot, StrandGenOp.apply_dot, h.1, h.2,
      dotOp_black, strandGenSeqEnd_cons, StrandGenOp.apply_cross, strandGenSeqEnd_nil,
      N.afterCross_of_sameBlack h, wordAction_nil, LinearMap.id_apply, Pi.single_sub,
      Pi.single_smul]
  replace h := not_exists.mp h
  rw [interMorph_of_not_sameBlack θ h, polyRep_wordMorph, wordAction_singleton, opAction_cross]
  rw [interOp_of_forall_ne fun i hi hi' => h i ⟨hi, hi'⟩]
  rfl

variable {θ}

/-- The braid identity `KLRW.wordMorph_cross_mul_interMorph_mul_interMorph` over a domain with
nondegenerate parameters, where the polynomial representation is faithful. -/
lemma wordMorph_cross_mul_interMorph_mul_interMorph_of_isNondegenerate [IsDomain S]
    (hθ : θ.IsNondegenerate) {b : Fin (P.numStrands - 2)}
    (hb : (N.strandSeq (braidLeft b)).color = .black) (hr : ¬ N.BothRed (braidCrossRight b)) :
    wordMorph θ ((N.afterCross (braidCrossLeft b)).afterCross (braidCrossRight b))
          [.cross (braidCrossLeft b)] *
        interMorph θ (N.afterCross (braidCrossLeft b)) (braidCrossRight b) *
        interMorph θ N (braidCrossLeft b) =
      interMorph θ ((N.afterCross (braidCrossRight b)).afterCross (braidCrossLeft b))
          (braidCrossRight b) *
        interMorph θ (N.afterCross (braidCrossRight b)) (braidCrossLeft b) *
        wordMorph θ N [.cross (braidCrossRight b)] := by
  obtain ⟨-, h₂, h₃⟩ := N.atBraid_afterCross_left_of_black hb
  obtain ⟨k₁, k₂, -⟩ := N.atBraid_afterCross_afterCross_of_black hb
  have hN : N.AtBraid b _ _ _ := ⟨rfl, rfl, rfl⟩
  obtain ⟨h₁', h₂', h₃'⟩ := atBraid_afterCross_right hN hr
  obtain ⟨-, k₂', k₃'⟩ := KLRWObject.atBraid_afterCross_left_of_black
    (N := N.afterCross (braidCrossRight b)) (b := b) (by rw [h₁', hb])
  obtain ⟨hpq, hpr, hqr⟩ := braid_positions_ne b
  refine polyRepHom_injOn_klrwHom hθ N _ (mul_mem_klrwHom (interMorph_mem_klrwHom θ N _)
    (mul_mem_klrwHom (interMorph_mem_klrwHom θ _ _) (wordMorph_mem_klrwHom θ _ _))) ?_ ?_
  · rw [strandGenSeqEnd_cons, StrandGenOp.apply_cross, strandGenSeqEnd_nil, N.afterCross_braid]
    exact mul_mem_klrwHom (wordMorph_mem_klrwHom θ N [_])
      (mul_mem_klrwHom (interMorph_mem_klrwHom θ _ _) (interMorph_mem_klrwHom θ _ _))
  refine LinearMap.ext fun f => ?_
  simp only [polyRepHom_apply, map_mul, Module.End.mul_apply, polyRep_interMorph,
    polyRep_wordMorph, strandGenSeqEnd_cons, StrandGenOp.apply_cross, strandGenSeqEnd_nil,
    wordAction_singleton, opAction_cross, Pi.single_eq_same, adjLeft_braidCrossLeft,
    adjRight_braidCrossLeft, adjLeft_braidCrossRight, adjRight_braidCrossRight, h₂, h₃, h₁',
    h₂', h₃', k₁, k₂, k₂', k₃', crossOp_interOp_interOp hpq hpr hqr, N.afterCross_braid]

end PolyRep

section Braid

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-- **The braid identity for intertwiners.** Let the strand of `N` at the left position of the braid
`b` be black. This strand crosses the two strands to its right through intertwiners, and then
these two strands cross. This equals: first the two strands cross, and then the black strand
crosses them through intertwiners. There is no correction term, for all labels of the two strands,
red or black. -/
theorem wordMorph_cross_mul_interMorph_mul_interMorph {N : KLRWObject P}
    {b : Fin (P.numStrands - 2)} (hb : (N.strandSeq (braidLeft b)).color = .black) :
    wordMorph θ ((N.afterCross (braidCrossLeft b)).afterCross (braidCrossRight b))
          [.cross (braidCrossLeft b)] *
        interMorph θ (N.afterCross (braidCrossLeft b)) (braidCrossRight b) *
        interMorph θ N (braidCrossLeft b) =
      interMorph θ ((N.afterCross (braidCrossRight b)).afterCross (braidCrossLeft b))
          (braidCrossRight b) *
        interMorph θ (N.afterCross (braidCrossRight b)) (braidCrossLeft b) *
        wordMorph θ N [.cross (braidCrossRight b)] := by
  by_cases hr : N.BothRed (braidCrossRight b)
  · obtain ⟨k₁, k₂, -⟩ := N.atBraid_afterCross_afterCross_of_black hb
    have hr' : ((N.afterCross (braidCrossLeft b)).afterCross (braidCrossRight b)).BothRed
      (braidCrossLeft b) := ⟨(congrArg _ k₁).trans hr.1, (congrArg _ k₂).trans hr.2⟩
    rw [wordMorph_cross_two_red θ hr, wordMorph_cross_two_red θ hr', zero_mul, zero_mul, mul_zero]
  obtain ⟨f, rfl⟩ := exists_map_univParams θ
  have h := congrArg (KLRWAlg.baseChange f (univParams ℤ Γ))
    (@wordMorph_cross_mul_interMorph_mul_interMorph_of_isNondegenerate V (linearOrderOfFintype V)
      _ Γ numRed _ _ (univParams ℤ Γ) P N _ (univParams_isNondegenerate Γ ℤ) b hb hr)
  simpa only [map_mul, KLRWAlg.baseChange_wordMorph, baseChange_interMorph] using h

end Braid

end KLRW
