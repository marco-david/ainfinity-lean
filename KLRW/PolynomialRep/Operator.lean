/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.PolynomialRep.DividedDifference
public import KLRW.KLRWAlgebra

/-! # Operators of the polynomial representation

The KLRW algebra of `P` acts on one polynomial ring `S[X_p : p a position]` for each object: a
dot multiplies by a variable, and a crossing is a divided difference (two black strands with the
same label) or swaps two variables and multiplies by a polynomial. This file defines the
operators; that they satisfy the relations of the algebra is proved in
`KLRW/PolynomialRep/Relations.lean`.

## Main definitions

* `KLRW.crossFactor θ P d d' p q`: the polynomial by which a crossing of the strands `d` (left)
  and `d'` (right) at the positions `p`, `q` multiplies.
* `KLRW.crossOp θ P d d' p q`, `KLRW.dotOp d p`: the operators of a crossing and of a dot.
* `KLRW.opAction θ M op`: the operator of the move `op` at the object `M`.
* `KLRW.wordAction θ M ops`: the operator of a word, applied right to left starting at `M`.
* `KLRW.KLRWParams.IsNondegenerate`: all parameters are nonzero.

## Design choices

* The labels form a linear order. For two black strands with adjacent labels, the bigon relation
  `ψ² = t_{ij} y_left + t_{ji} y_right` has a linear polynomial on the right, which only one of
  the two crossings can produce: here the crossing in which the *larger* label starts on the left
  multiplies by it, and the other one only swaps the variables. Any orientation of the edges of
  `Γ` would do; different orientations give representations that are in general not isomorphic.
* A red strand has a variable too, on which nothing depends: a dot on a red strand acts by zero.
  A crossing of a black strand `i` (left) with a red strand `m` (right) multiplies by
  `(u_i X)ⁿ`, `n = ⟨αᵢ^∨, λₘ⟩`, where `X` is the variable of the black strand; the crossing in the
  other direction only swaps the variables.
* The operators are stated for strand data and positions in any type `σ` (`crossFactor`,
  `crossOp`, `dotOp`), so that the identities behind the relations are statements about
  polynomials, and then specialized to the objects of `P` (`opAction`, `wordAction`).
-/

@[expose] public section

namespace KLRW

open MvPolynomial

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ} {S : Type*} [CommRing S]

/-- The parameters are nondegenerate: all of them are nonzero. For such parameters over a domain
the polynomial representation is faithful. -/
structure KLRWParams.IsNondegenerate (θ : KLRWParams S Γ) : Prop where
  /-- The parameters `r i` are nonzero. -/
  r_ne_zero : ∀ i, θ.r i ≠ 0
  /-- The parameters `t d` are nonzero. -/
  t_ne_zero : ∀ d, θ.t d ≠ 0
  /-- The parameters `u i` are nonzero. -/
  u_ne_zero : ∀ i, θ.u i ≠ 0

/-- Two objects are equal if they have the same strands, which can be decided. -/
instance [DecidableEq V] [Fintype V] {P : KLRWStructure Γ numRed} : DecidableEq (KLRWObject P) :=
  fun _ _ => decidable_of_iff _ KLRWObject.ext_iff.symm

section Dot

variable {σ : Type*}

/-- The operator of a dot on the strand `d` at the position `p`: multiplication by `X_p` for a
black strand, zero for a red strand. -/
noncomputable def dotOp (d : StrandData V numRed) (p : σ) :
    MvPolynomial σ S →ₗ[S] MvPolynomial σ S :=
  match d with
  | .black _ => LinearMap.mulLeft S (X p)
  | .red _ => 0

@[simp] lemma dotOp_black (i : V) (p : σ) (f : MvPolynomial σ S) :
    dotOp (.black i : StrandData V numRed) p f = X p * f := rfl

@[simp] lemma dotOp_red (m : Fin numRed) (p : σ) :
    dotOp (.red m : StrandData V numRed) p = (0 : MvPolynomial σ S →ₗ[S] MvPolynomial σ S) := rfl

end Dot

section Cross

variable [LinearOrder V] (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) {σ : Type*}

open Classical in
/-- The polynomial by which the crossing of the strands `d` (left) and `d'` (right) multiplies.
After the crossing `d'` is at the position `p` and `d` at the position `q`.

* black `i`, black `j` with `i`, `j` adjacent and `j < i`: `t_{ji} X_p + t_{ij} X_q`;
* black `i`, red `m`: `(u_i X_q)ⁿ` with `n = ⟨αᵢ^∨, λₘ⟩`;
* two red strands: `0`;
* otherwise `1`. -/
noncomputable def crossFactor (d d' : StrandData V numRed) (p q : σ) : MvPolynomial σ S :=
  match d, d' with
  | .black i, .black j =>
      if h : Γ.Adj i j ∧ j < i then
        C (θ.t ⟨(j, i), h.1.symm⟩) * X p + C (θ.t ⟨(i, j), h.1⟩) * X q
      else 1
  | .black i, .red m => (C (θ.u i) * X q) ^ P.redStrands m i
  | .red _, .black _ => 1
  | .red _, .red _ => 0

variable {θ P}

lemma crossFactor_black_black_of_adj_of_lt {i j : V} (h : Γ.Adj i j) (hlt : j < i) (p q : σ) :
    crossFactor θ P (.black i) (.black j) p q =
      C (θ.t ⟨(j, i), h.symm⟩) * X p + C (θ.t ⟨(i, j), h⟩) * X q := by
  simp [crossFactor, h, hlt]

lemma crossFactor_black_black_of_not {i j : V} (h : ¬ (Γ.Adj i j ∧ j < i)) (p q : σ) :
    crossFactor θ P (.black i) (.black j) p q = 1 := by
  simp [crossFactor, h]

@[simp] lemma crossFactor_black_red (i : V) (m : Fin numRed) (p q : σ) :
    crossFactor θ P (.black i) (.red m) p q = (C (θ.u i) * X q) ^ P.redStrands m i := rfl

@[simp] lemma crossFactor_red_black (m : Fin numRed) (i : V) (p q : σ) :
    crossFactor θ P (.red m) (.black i) p q = 1 := rfl

@[simp] lemma crossFactor_red_red (m m' : Fin numRed) (p q : σ) :
    crossFactor θ P (.red m) (.red m') p q = 0 := rfl

/-- Renaming the variables renames the positions of a crossing factor. -/
lemma rename_crossFactor {τ : Type*} (e : σ → τ) (d d' : StrandData V numRed) (p q : σ) :
    rename e (crossFactor θ P d d' p q) = crossFactor θ P d d' (e p) (e q) := by
  rcases d with i | m <;> rcases d' with j | m'
  · by_cases h : Γ.Adj i j ∧ j < i
    · simp only [crossFactor_black_black_of_adj_of_lt h.1 h.2, map_add, map_mul, rename_C,
        rename_X]
    · simp only [crossFactor_black_black_of_not h, map_one]
  all_goals simp

variable (θ P) [DecidableEq σ]

/-- The operator of a crossing of the strands `d` (left) and `d'` (right) at the positions `p`
and `q`: `r_i` times the divided difference for two black strands with the same label `i`, and
otherwise the swap of the variables `X_p`, `X_q` followed by multiplication by
`crossFactor θ P d d' p q`. -/
noncomputable def crossOp (d d' : StrandData V numRed) (p q : σ) :
    MvPolynomial σ S →ₗ[S] MvPolynomial σ S :=
  if d = d' then
    match d with
    | .black i => θ.r i • divDiff p q
    | .red _ => 0
  else LinearMap.mulLeft S (crossFactor θ P d d' p q) ∘ₗ (rename (Equiv.swap p q)).toLinearMap

variable {θ P}

@[simp] lemma crossOp_black_self (i : V) (p q : σ) (f : MvPolynomial σ S) :
    crossOp θ P (.black i) (.black i) p q f = θ.r i • divDiff p q f := by
  simp [crossOp]

lemma crossOp_of_ne {d d' : StrandData V numRed} (h : d ≠ d') (p q : σ) (f : MvPolynomial σ S) :
    crossOp θ P d d' p q f = crossFactor θ P d d' p q * rename (Equiv.swap p q) f := by
  simp [crossOp, h]

@[simp] lemma crossOp_red_red (m m' : Fin numRed) (p q : σ) :
    crossOp θ P (.red m) (.red m') p q = (0 : MvPolynomial σ S →ₗ[S] MvPolynomial σ S) := by
  by_cases h : m = m'
  · simp [crossOp, h]
  · ext f
    simp [crossOp, h]

end Cross

/-! ## The operators of moves and words at an object -/

section Action

variable [LinearOrder V] [Fintype V] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-- The operator of the move `op` at the object `M`, on the polynomial ring in the positions. -/
noncomputable def opAction (M : KLRWObject P) :
    StrandGenOp P → MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S
  | .dot p => dotOp (M.strandSeq p) p
  | .cross k =>
      crossOp θ P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) (adjLeft k) (adjRight k)
  | .idem => LinearMap.id

@[simp] lemma opAction_dot (M : KLRWObject P) (p : Fin P.numStrands) :
    opAction θ M (.dot p) = dotOp (M.strandSeq p) p := rfl

@[simp] lemma opAction_cross (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    opAction θ M (.cross k) =
      crossOp θ P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) (adjLeft k) (adjRight k) :=
  rfl

@[simp] lemma opAction_idem (M : KLRWObject P) : opAction θ M .idem = LinearMap.id := rfl

/-- The operator of the word `ops`, applied right to left starting at the object `M`. -/
noncomputable def wordAction (M : KLRWObject P) :
    List (StrandGenOp P) → MvPolynomial (Fin P.numStrands) S →ₗ[S] MvPolynomial (Fin P.numStrands) S
  | [] => LinearMap.id
  | op :: ops => opAction θ (strandGenSeqEnd M ops) op ∘ₗ wordAction M ops

@[simp] lemma wordAction_nil (M : KLRWObject P) : wordAction θ M [] = LinearMap.id := rfl

@[simp] lemma wordAction_cons (M : KLRWObject P) (op : StrandGenOp P)
    (ops : List (StrandGenOp P)) :
    wordAction θ M (op :: ops) = opAction θ (strandGenSeqEnd M ops) op ∘ₗ wordAction θ M ops :=
  rfl

/-- The operator of `ops₁ ++ ops₂` is the operator of `ops₂` followed by that of `ops₁`. -/
lemma wordAction_append (M : KLRWObject P) (ops₁ ops₂ : List (StrandGenOp P)) :
    wordAction θ M (ops₁ ++ ops₂) =
      wordAction θ (strandGenSeqEnd M ops₂) ops₁ ∘ₗ wordAction θ M ops₂ := by
  induction ops₁ with
  | nil => simp
  | cons op ops₁ ih =>
    rw [List.cons_append, wordAction_cons, ih, wordAction_cons, strandGenSeqEnd_append,
      LinearMap.comp_assoc]

end Action

end KLRW
