/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.PermutationExpansion
public import KLRW.PolynomialRep.Operator

/-! # Expansions of the operators of crossings in permutations

Every operator of the polynomial representation has an expansion in the permutations of the
variables, in the sense of `KLRW/ForMathlib/PermutationExpansion.lean`. This file proves the local
form of one crossing, from which `MvPolynomial.HasExpansion.comp_of_X_sub_X_mul` gives the
expansions of words. This is the tool that proves that the operators of the normal words are
linearly independent (`KLRW/Basis/Independence.lean`).

## Main results

* `KLRW.exists_X_sub_X_mul_crossOp_eq`: `(X_p - X_q)` times the operator of a crossing is a
  combination of the identity and the swap of `p` and `q`, with a nonzero coefficient of the swap
  unless both strands are red (for nondegenerate parameters over a domain).
-/

@[expose] public section

namespace KLRW

open MvPolynomial

variable {σ S : Type*} [CommRing S]

/-! ## The local form of a crossing -/

section Crossing

variable {V : Type*} [LinearOrder V] {Γ : SimpleGraph V} {numRed : ℕ}
  {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} [DecidableEq σ]

/-- For nondegenerate parameters over a domain, the factor of a crossing that does not cross two
red strands is nonzero. -/
lemma crossFactor_ne_zero [IsDomain S] (hθ : θ.IsNondegenerate) {p q : σ} (hpq : p ≠ q)
    {d d' : StrandData V numRed} (hd : ¬ (d.color = .red ∧ d'.color = .red)) :
    crossFactor θ P d d' p q ≠ 0 := by
  rcases d with i | m <;> rcases d' with j | m'
  · by_cases h : Γ.Adj i j ∧ j < i
    · rw [crossFactor_black_black_of_adj_of_lt h.1 h.2]
      intro h0
      have := congrArg (eval (Pi.single p 1)) h0
      simp [hpq.symm, hθ.t_ne_zero] at this
    · simp [crossFactor_black_black_of_not h]
  · simp [hθ.u_ne_zero, X_ne_zero]
  · simp
  · simp at hd

/-- The local form of a crossing: `(X_p - X_q)` times the operator of a crossing is a combination
of the identity and the swap of `p` and `q`, and the coefficient of the swap is nonzero unless
both strands are red (for nondegenerate parameters over a domain). -/
theorem exists_X_sub_X_mul_crossOp_eq (d d' : StrandData V numRed) {p q : σ} (hpq : p ≠ q) :
    ∃ a b : MvPolynomial σ S,
      (∀ f, (X p - X q) * crossOp θ P d d' p q f = a * f + b * rename (Equiv.swap p q) f) ∧
      (IsDomain S → θ.IsNondegenerate → ¬ (d.color = .red ∧ d'.color = .red) → b ≠ 0) := by
  by_cases hd : d = d'
  · subst hd
    rcases d with i | m
    · refine ⟨C (θ.r i), -C (θ.r i), fun f => ?_, fun _ hθ _ => by simp [hθ.r_ne_zero]⟩
      rw [crossOp_black_self, smul_eq_C_mul, mul_left_comm, X_sub_X_mul_divDiff]
      ring
    · exact ⟨0, 0, fun f => by simp, fun _ _ h => absurd ⟨rfl, rfl⟩ h⟩
  · refine ⟨0, (X p - X q) * crossFactor θ P d d' p q, fun f => ?_, fun _ hθ h => ?_⟩
    · rw [crossOp_of_ne hd]
      ring
    · exact mul_ne_zero (X_sub_X_ne_zero hpq) (crossFactor_ne_zero hθ hpq h)

end Crossing

end KLRW
