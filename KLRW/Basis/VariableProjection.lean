/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.LocalReduction
public import KLRW.PolynomialRep.CrossIdentities

/-! # Endomorphisms of the polynomial ring that fix or kill the variables

Let `E` be an endomorphism of the polynomial ring of the polynomial representation that sends each
variable to itself or to zero. If it fixes the two variables of a crossing, it commutes with the
operator of the crossing. So the operator of a word with crossings and dots at positions in a set
`D` commutes with the endomorphism `E` that fixes the variables in `D` and kills the others.

## Main results

* `KLRW.map_crossOp`: `E` commutes with the operator of a crossing whose variables it fixes.
* `KLRW.map_wordAction`: `E` commutes with the operator of a word at positions in `D`.
* `KLRW.wordAction_X_mul`: the operator of a word that does not cross the strand at `p` is linear
  over `X p`.
* `KLRW.linearMap_eq_zero_of_forall_X_mul`: a linear map that is zero on the polynomials fixed by
  `E` and linear over the variables outside `D` is zero.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

/-! ## Homomorphisms that fix the variables of a crossing -/

section Operators

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]
variable {σ : Type*} [DecidableEq σ] {E : MvPolynomial σ S →ₐ[S] MvPolynomial σ S} {p q : σ}

/-- An endomorphism of the polynomial ring that fixes `X p` and `X q`, and that sends the other
variables to themselves or to zero, commutes with the swap of `X p` and `X q`. -/
lemma map_rename_swap (hp : E (X p) = X p) (hq : E (X q) = X q)
    (hE : ∀ i, E (X i) = X i ∨ E (X i) = 0) (f : MvPolynomial σ S) :
    E (rename (Equiv.swap p q) f) = rename (Equiv.swap p q) (E f) := by
  suffices h : E.comp (rename (Equiv.swap p q)) = (rename (Equiv.swap p q)).comp E from
    congr($h f)
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X]
  by_cases hip : i = p
  · rw [hip, Equiv.swap_apply_left, hp, hq, rename_X, Equiv.swap_apply_left]
  by_cases hiq : i = q
  · rw [hiq, Equiv.swap_apply_right, hp, hq, rename_X, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
  rcases hE i with h | h <;> simp [h, Equiv.swap_apply_of_ne_of_ne hip hiq]

/-- Such an endomorphism commutes with the divided difference in `X p` and `X q`. -/
lemma map_divDiff (hp : E (X p) = X p) (hq : E (X q) = X q)
    (hE : ∀ i, E (X i) = X i ∨ E (X i) = 0) (f : MvPolynomial σ S) :
    E (divDiff p q f) = divDiff p q (E f) := by
  rcases eq_or_ne p q with rfl | h
  · simp
  refine ((divDiff_eq_iff h).2 ?_).symm
  have h' := congrArg E (X_sub_X_mul_divDiff p q f)
  rwa [map_mul, map_sub, map_sub, hp, hq, map_rename_swap hp hq hE] at h'

variable [LinearOrder V] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

omit [DecidableEq σ] in
/-- An endomorphism of the polynomial ring that fixes `X p` and `X q` fixes the factor of a
crossing at `p` and `q`. -/
lemma map_crossFactor (hp : E (X p) = X p) (hq : E (X q) = X q) (d d' : StrandData V numRed) :
    E (crossFactor θ P d d' p q) = crossFactor θ P d d' p q := by
  rcases d with i | m <;> rcases d' with j | m'
  · by_cases h : Γ.Adj i j ∧ j < i
    · simp [crossFactor_black_black_of_adj_of_lt h.1 h.2, hp, hq]
    · simp [crossFactor_black_black_of_not h]
  all_goals simp [hq]

/-- An endomorphism of the polynomial ring that fixes `X p` and `X q`, and that sends the other
variables to themselves or to zero, commutes with a crossing at `p` and `q`. -/
lemma map_crossOp (hp : E (X p) = X p) (hq : E (X q) = X q)
    (hE : ∀ i, E (X i) = X i ∨ E (X i) = 0) (d d' : StrandData V numRed)
    (f : MvPolynomial σ S) : E (crossOp θ P d d' p q f) = crossOp θ P d d' p q (E f) := by
  by_cases h : d = d'
  · subst h
    cases d <;> simp [map_divDiff hp hq hE]
  · rw [crossOp_of_ne h, crossOp_of_ne h, map_mul, map_crossFactor hp hq, map_rename_swap hp hq hE]

end Operators

/-! ## The operators of words -/

section WordAction

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {D : Set (Fin P.numStrands)}
variable {E : MvPolynomial (Fin P.numStrands) S →ₐ[S] MvPolynomial (Fin P.numStrands) S}

/-- The operator of a word that does not cross the strand at `p` is linear over `X p`. -/
lemma wordAction_X_mul (M : KLRWObject P) {p : Fin P.numStrands} {ops : List (StrandGenOp P)}
    (h : CrossingsIn {k | p ≠ adjLeft k ∧ p ≠ adjRight k} ops)
    (f : MvPolynomial (Fin P.numStrands) S) :
    wordAction θ M ops (X p * f) = X p * wordAction θ M ops f := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | dot q =>
      rw [wordAction_cons, LinearMap.comp_apply, ih ((crossingsIn_cons_dot q ops).1 h)]
      cases h' : (strandGenSeqEnd M ops).strandSeq q <;> simp [h', mul_left_comm]
    | idem => simpa using ih ((crossingsIn_cons_idem ops).1 h)
    | cross k =>
      obtain ⟨hk, h⟩ := (crossingsIn_cons_cross k ops).1 h
      rw [wordAction_cons, LinearMap.comp_apply, ih h]
      exact crossOp_mul_of_rename_swap_eq _ _
        (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]) _

/-- The operator of a word with crossings and dots at positions in `D` commutes with an
endomorphism of the polynomial ring that fixes the variables in `D` and kills the others. -/
lemma map_wordAction (hE : ∀ p ∈ D, E (X p) = X p) (hE' : ∀ p ∉ D, E (X p) = 0)
    (M : KLRWObject P) {ops : List (StrandGenOp P)}
    (h : CrossingsIn {k | adjLeft k ∈ D ∧ adjRight k ∈ D} ops)
    (hdot : ∀ p, StrandGenOp.dot p ∈ ops → p ∈ D) (f : MvPolynomial (Fin P.numStrands) S) :
    E (wordAction θ M ops f) = wordAction θ M ops (E f) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have hdot' := fun p hp => hdot p (List.mem_cons_of_mem _ hp)
    cases op with
    | dot q =>
      have ih := ih ((crossingsIn_cons_dot q ops).1 h) hdot'
      have hq := hE q (hdot q List.mem_cons_self)
      cases h' : (strandGenSeqEnd M ops).strandSeq q <;> simp [h', ih, hq]
    | idem => simpa using ih ((crossingsIn_cons_idem ops).1 h) hdot'
    | cross k =>
      obtain ⟨hk, h⟩ := (crossingsIn_cons_cross k ops).1 h
      rw [wordAction_cons, LinearMap.comp_apply, LinearMap.comp_apply, ← ih h hdot']
      exact map_crossOp (hE _ hk.1) (hE _ hk.2) (fun i => (em (i ∈ D)).imp (hE i) (hE' i)) _ _ _

/-- An endomorphism of the polynomial ring that kills `X p` kills the values of a word of dots
with a dot at `p`. -/
lemma map_wordAction_map_dot_eq_zero {p : Fin P.numStrands} (hE : E (X p) = 0)
    (M : KLRWObject P) {ds : List (Fin P.numStrands)} (hp : p ∈ ds)
    (f : MvPolynomial (Fin P.numStrands) S) : E (wordAction θ M (ds.map .dot) f) = 0 := by
  induction ds with
  | nil => simp at hp
  | cons q ds ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · cases h : (strandGenSeqEnd M (ds.map .dot)).strandSeq p <;> simp [h, hE]
    · cases h : (strandGenSeqEnd M (ds.map .dot)).strandSeq q <;> simp [h, ih hp]

omit [LinearOrder V] in
/-- A linear endomorphism of the polynomial ring is zero if it is zero on the polynomials that `E`
fixes and linear over the variables outside `D`. -/
lemma linearMap_eq_zero_of_forall_X_mul (hE : ∀ p ∈ D, E (X p) = X p)
    {L : MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S}
    (hL : ∀ g, E g = g → L g = 0) (hX : ∀ p ∉ D, ∀ g, L (X p * g) = X p * L g) : L = 0 := by
  suffices h : ∀ f g, E g = g → L (f * g) = 0 from
    LinearMap.ext fun f => by simpa using h f 1 (map_one E)
  intro f
  induction f using MvPolynomial.induction_on with
  | C a => exact fun g hg => hL _ (by rw [map_mul, hg, algHom_C]; rfl)
  | add f f' hf hf' => exact fun g hg => by rw [add_mul, map_add, hf g hg, hf' g hg, add_zero]
  | mul_X f p hf =>
    intro g hg
    by_cases hp : p ∈ D
    · rw [mul_assoc]
      exact hf _ (by rw [map_mul, hE p hp, hg])
    · rw [mul_comm f, mul_assoc, hX p hp, hf g hg, mul_zero]

end WordAction

end KLRW
