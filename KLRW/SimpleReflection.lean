/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.RootLattice

/-!
# Simple reflections and the dual weight

The simple reflections $s_i$ act on the weight lattice. Reflecting a weight at vertices with a
positive Dynkin label until no label is positive gives the greedy reflection word, and for a
dominant weight `λ` of finite type it ends at $w_0 λ$. This gives the dual $λ^* = -w_0 λ$, the
highest weight of the dual representation.

## Main definitions

* `KLRW.simpleReflection i μ`: the simple reflection $s_i μ = μ - ⟨α_i^∨, μ⟩ α_i$.
* `KLRW.greedyReflectionWord μ n`: the word of simple reflections, with exponents, that always
  reflects at the smallest vertex with a positive Dynkin label, with at most `n` letters.
* `KLRW.WeightSpan.dual λ`: the dual $λ^* = -w_0 λ$ of a dominant weight, computed as the negative
  of the weight at which the greedy reflection word ends.

## Main statements

* `KLRW.greedyReflectionWord_apply_nonpos_or_length_eq`: the greedy reflection word ends at an
  antidominant weight, or uses all its letters.

## Implementation notes

* The implementation of dual weights builds on the following theory:
  Eriksson's numbers game on a weight fires, one at a time, vertices `i` with a positive Dynkin
  label `a`: firing applies $s_i$, which lowers the weight by $a α_i$ (the whole `i`-string). In
  finite type (the Cartan matrix is positive definite), every order of firing stops at the same
  antidominant weight after the same number of steps. If the fired vertices are $i_1, …, i_m$,
  then $s_{i_m} ⋯ s_{i_1}$ is a reduced expression (Donnelly, Theorems 1.1 and 2.1 and
  Proposition 3.1). The number of steps is at most the number of positive roots, which is less
  than $3^{|V|}$.
* `greedyReflectionWord μ n` plays this game, firing the smallest possible vertex (which needs
  `[LinearOrder V]`), and stops after at most `n` steps. With $n ≥ 3^{|V|}$, as in
  `WeightSpan.dual`, it plays the whole game in finite type, so the weight at which it ends does
  not depend on the order of firing. With smaller `n` it may stop early, at a weight that does.
* For a dominant weight `μ` the game ends at $w_0 μ$, and the word is Webster's sequence
  $\mathbf{i}^μ_{\mathbf{w}}$ (Definition 7.1) for a suitable reduced expression $\mathbf{w}$ of
  $w_0$, with the letters of exponent `0` dropped. A letter `(i, a)` is the entry $i^{(a)}$: a
  block of `a` black strands labeled `i`. This sequence indexes the divided-power idempotent
  $e(\mathbf{i})$ (Webster, §4.3), used for the construction of $L_λ$ for non-minuscule $λ$. For
  minuscule `μ` every exponent is `1`, and the letters form a complete minuscule word. Only this
  minuscule case is proved, in `KLRW/Minuscule.lean`, and there it needs only that
  `BasisSpan.toWeight` is injective, which is weaker than finite type.

## TODO

* Show that `WeightSpan.dual` is the actual dual: for every dominant weight `λ` of finite type,
  $λ^* = -w_0 λ$ is the highest weight of the dual of the irreducible representation of highest
  weight `λ`. This needs the longest element $w_0$ of the Weyl group, and a proof that
  $3^{|V|}$ letters suffice. So far it is only proved for minuscule `λ`
  (`WeightSpan.map_natCast_dual`).
* Clean up documentation; currently mostly AI written, with some corrections made.

## References

* R. G. Donnelly, *The numbers game, geometric representations of Coxeter groups, and Dynkin
  diagram classification results*, [arXiv:math/0610702](https://arxiv.org/abs/math/0610702).
* B. Webster, *Knot invariants and higher representation theory*,
  [arXiv:1309.3796v3](https://arxiv.org/abs/1309.3796v3), §4.3 and §7.1.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-! ### Simple reflections -/

section SimpleReflection

/-- The simple reflection $s_i μ = μ - ⟨α_i^∨, μ⟩ α_i$ of a weight `μ`. In the basis of
fundamental weights, $⟨α_i^∨, μ⟩$ is the Dynkin label `μ i`. -/
def simpleReflection (i : V) (μ : WeightSpan Γ ℤ) : WeightSpan Γ ℤ :=
  μ - μ i • (simpleRoot Γ i).toWeight

/-- The simple reflection $s_i$ negates the `i`-th Dynkin label: $⟨α_i^∨, s_i μ⟩ = -⟨α_i^∨, μ⟩$. -/
@[simp] lemma simpleReflection_apply_self (i : V) (μ : WeightSpan Γ ℤ) :
    simpleReflection i μ i = -μ i := by
  rw [simpleReflection, BasisSpan.sub_apply, BasisSpan.smul_apply,
    BasisSpan.toWeight_simpleRoot_apply, ite_eq_left rfl, smul_eq_mul]
  ring

/-- If the `i`-th Dynkin label of `μ` is `1`, the simple reflection $s_i$ lowers `μ` by
$α_i$. -/
lemma simpleReflection_of_apply_eq_one {μ : WeightSpan Γ ℤ} {i : V} (h : μ i = 1) :
    simpleReflection i μ = μ - (simpleRoot Γ i).toWeight := by
  simp [simpleReflection, h]

/-- If the `i`-th Dynkin label `a` of `μ` is nonnegative, the simple reflection $s_i$ lowers `μ`
by $a α_i$. -/
lemma simpleReflection_of_apply_nonneg {μ : WeightSpan Γ ℤ} {i : V} (h : 0 ≤ μ i) :
    simpleReflection i μ = μ - ((μ i).toNat • simpleRoot Γ i).toWeight := by
  rw [simpleReflection, map_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg h]

end SimpleReflection

/-! ### The greedy reflection word and the dual weight -/

section Dual

variable [LinearOrder V]

/-- The greedy reflection word for `μ` with at most `n` letters: reflect `μ` by $s_i$ at the
smallest vertex `i` whose Dynkin label `a` is positive, which lowers `μ` by $a α_i$, record the
letter `(i, a)`, and stop when no label is positive or after `n` steps. This is Eriksson's numbers
game, always firing the smallest possible vertex. For a dominant weight `μ` of finite type and
large enough `n`, it ends at $w_0 μ$ and the letters are Webster's divided powers
$\mathbf{i}^μ_{\mathbf{w}}$ (see the implementation notes). -/
def greedyReflectionWord (μ : WeightSpan Γ ℤ) : ℕ → List (V × ℕ)
  | 0 => []
  | n + 1 =>
    if h : (Finset.univ.filter fun i => 0 < μ i).Nonempty then
      let i := (Finset.univ.filter fun i => 0 < μ i).min' h
      (i, (μ i).toNat) :: greedyReflectionWord (simpleReflection i μ) n
    else []

/-- The greedy reflection word with at most `n` letters ends at an antidominant weight, or has
exactly `n` letters. A letter `(i, a)` lowers the weight by $a α_i$. -/
lemma greedyReflectionWord_apply_nonpos_or_length_eq (μ : WeightSpan Γ ℤ) (n : ℕ) :
    (∀ i, (μ - ((greedyReflectionWord μ n).map
      fun p => p.2 • simpleRoot Γ p.1).sum.toWeight) i ≤ 0) ∨
      (greedyReflectionWord μ n).length = n := by
  induction n generalizing μ with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [greedyReflectionWord]
    split_ifs with h
    · have hi := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      simp only [List.map_cons, List.sum_cons, map_add, ← sub_sub,
        ← simpleReflection_of_apply_nonneg hi.le, List.length_cons, Nat.add_right_cancel_iff]
      exact ih _
    · exact .inl (by simpa [Finset.filter_nonempty_iff] using h)

/-- The dual $λ^* = -w_0 λ$ of a dominant weight `λ`, the highest weight of the dual of the
irreducible representation of highest weight `λ`. It is computed as the negative of the weight at
which the greedy reflection word for `λ` (with at most $3^{|V|}$ letters) ends. In finite type this
word ends at $w_0 λ$, because $3^{|V|}$ exceeds the number of positive roots, but this is only
proved for minuscule `λ`: then the dual is the negative of the weight at which any complete
minuscule word ends (`WeightSpan.map_natCast_dual` in `KLRW/Minuscule.lean`). Outside finite type
the value has no meaning. -/
def WeightSpan.dual (lam : DominantWeight Γ) : DominantWeight Γ :=
  (((greedyReflectionWord (lam.map ((↑) : ℕ → ℤ)) (3 ^ Fintype.card V)).map
    fun p => p.2 • simpleRoot Γ p.1).sum.toWeight - lam.map ((↑) : ℕ → ℤ)).map Int.toNat

end Dual

end KLRW
