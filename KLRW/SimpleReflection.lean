/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.RootLattice
public import Mathlib.LinearAlgebra.Reflection

/-!
# Simple reflections and the dual weight

The simple reflections $s_i$ act on the weight lattice. Reflecting a weight at vertices with a
positive Dynkin label until no label is positive gives the greedy reflection word, and for a
dominant weight `λ` of finite type it ends at $w_0 λ$. This gives the dual $λ^* = -w_0 λ$, the
highest weight of the dual representation.

## Main definitions

* `KLRW.simpleReflection i`: the simple reflection $s_i μ = μ - ⟨α_i^∨, μ⟩ α_i$, a linear
  involution of the weight lattice (Mathlib's `Module.reflection`).
* `KLRW.flattenWord l`: the word in which every letter `(i, a)` of `l` is replaced by `a` copies
  of `i`.
* `KLRW.greedyReflectionWord μ n`: the word of simple reflections, with exponents, that always
  reflects at the smallest vertex with a positive Dynkin label, with at most `n` letters.
* `KLRW.BasisSpan.dual λ`: the dual $λ^* = -w_0 λ$ of a dominant weight, computed as the negative
  of the weight at which the greedy reflection word ends.

## Main statements

* `KLRW.simpleReflection_of_apply_nonneg`: if the `i`-th Dynkin label `a` of `μ` is nonnegative,
  then $s_i μ$ is `μ` lowered along the word `[i, …, i]` of length `a`.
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
  `BasisSpan.dual`, it plays the whole game in finite type, so the weight at which it ends does
  not depend on the order of firing. With smaller `n` it may stop early, at a weight that does.
  The weight at which it ends is `μ` lowered along its flattening `flattenWord`.
* For a dominant weight `μ` the game ends at $w_0 μ$, and the word is Webster's sequence
  $\mathbf{i}^μ_{\mathbf{w}}$ (Definition 7.1) for a suitable reduced expression $\mathbf{w}$ of
  $w_0$, with the letters of exponent `0` dropped. A letter `(i, a)` is the entry $i^{(a)}$: a
  block of `a` black strands labeled `i`. This sequence indexes the divided-power idempotent
  $e(\mathbf{i})$ (Webster, §4.3), used for the construction of $L_λ$ for non-minuscule $λ$. For
  minuscule `μ` every exponent is `1`, and the letters form a complete minuscule word. Only this
  minuscule case is proved, in `KLRW/Minuscule.lean`, and there it needs only that the Cartan
  matrix is nondegenerate ($\det C ≠ 0$), which is weaker than finite type.
* `BasisSpan.dual` is defined only for dominant weights, but lives in the namespace `BasisSpan`
  so that dot notation works for every term whose type is a `BasisSpan` (see the implementation
  notes of `KLRW/RootLattice.lean`). Its name refers to the dual representation, not to the
  duality between roots and coroots.

## TODO

* Show that `BasisSpan.dual` is the actual dual: for every dominant weight `λ` of finite type,
  $λ^* = -w_0 λ$ is the highest weight of the dual of the irreducible representation of highest
  weight `λ`. This needs the longest element $w_0$ of the Weyl group, and a proof that
  $3^{|V|}$ letters suffice. So far it is only proved for minuscule `λ`
  (`BasisSpan.toInt_dual`).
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

/-- The simple reflection $s_i μ = μ - ⟨α_i^∨, μ⟩ α_i$ of the weight lattice. It is Mathlib's
reflection `Module.reflection` in the vector $α_i$ along the simple coroot $α_i^∨$, i.e. along the
Dynkin label `μ ↦ μ i` (`BasisSpan.lapply i`), so it is a linear involution. -/
def simpleReflection (i : V) : WeightSpan Γ ℤ ≃ₗ[ℤ] WeightSpan Γ ℤ :=
  Module.reflection (x := (simpleRoot Γ i).toWeight) (f := BasisSpan.lapply i)
    (BasisSpan.toWeight_simpleRoot_apply_self i)

lemma simpleReflection_apply (i : V) (μ : WeightSpan Γ ℤ) :
    simpleReflection i μ = μ - μ i • (simpleRoot Γ i).toWeight :=
  Module.reflection_apply _ _

@[simp] lemma simpleReflection_simpleReflection (i : V) (μ : WeightSpan Γ ℤ) :
    simpleReflection i (simpleReflection i μ) = μ :=
  Module.involutive_reflection _ μ

@[simp] lemma simpleReflection_symm (i : V) :
    (simpleReflection (Γ := Γ) i).symm = simpleReflection i :=
  Module.reflection_symm _

/-- The simple reflection $s_i$ negates the `i`-th Dynkin label: $⟨α_i^∨, s_i μ⟩ = -⟨α_i^∨, μ⟩$. -/
@[simp] lemma simpleReflection_apply_self (i : V) (μ : WeightSpan Γ ℤ) :
    simpleReflection i μ i = -μ i := by
  rw [simpleReflection_apply, BasisSpan.sub_apply, BasisSpan.smul_apply,
    BasisSpan.toWeight_simpleRoot_apply_self, smul_eq_mul]
  ring

/-- If the `i`-th Dynkin label of `μ` is `1`, the simple reflection $s_i$ lowers `μ` by
$α_i$. -/
lemma simpleReflection_of_apply_eq_one {μ : WeightSpan Γ ℤ} {i : V} (h : μ i = 1) :
    simpleReflection i μ = μ - (simpleRoot Γ i).toWeight := by
  rw [simpleReflection_apply, h, one_smul]

/-- If the `i`-th Dynkin label `a` of `μ` is nonnegative, the simple reflection $s_i$ lowers `μ`
along the word `[i, …, i]` of length `a`, i.e. by $a α_i$. -/
lemma simpleReflection_of_apply_nonneg {μ : WeightSpan Γ ℤ} {i : V} (h : 0 ≤ μ i) :
    simpleReflection i μ = μ.lowerAlong (List.replicate (μ i).toNat i) := by
  rw [simpleReflection_apply, BasisSpan.lowerAlong, wordContent_replicate, map_nsmul,
    ← natCast_zsmul, Int.toNat_of_nonneg h]

end SimpleReflection

/-! ### Flattening a word with multiplicities -/

section FlattenWord

variable {α : Type*}

/-- The flattening of a word with multiplicities: every letter `(i, a)` is replaced by `a` copies
of `i`. -/
def flattenWord (l : List (α × ℕ)) : List α :=
  l.flatMap fun p => List.replicate p.2 p.1

@[simp] lemma flattenWord_nil : flattenWord ([] : List (α × ℕ)) = [] :=
  rfl

@[simp] lemma flattenWord_cons (p : α × ℕ) (l : List (α × ℕ)) :
    flattenWord (p :: l) = List.replicate p.2 p.1 ++ flattenWord l :=
  List.flatMap_cons ..

/-- If every multiplicity is `1`, flattening a word only forgets the multiplicities. -/
lemma flattenWord_eq_map_fst {l : List (α × ℕ)} (h : ∀ p ∈ l, p.2 = 1) :
    flattenWord l = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    simp [h.1, ih h.2]

end FlattenWord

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

-- TODO: once there is an ordering on `WeightSpan` (see the TODO in `KLRW/RootLattice.lean`),
-- state the first alternative as an inequality between weights. The order needed here compares
-- Dynkin labels; it is not the dominance order.
/-- The greedy reflection word with at most `n` letters ends at an antidominant weight, or has
exactly `n` letters. It ends at the weight reached along its flattening, since a letter `(i, a)`
lowers the weight by $a α_i$. -/
lemma greedyReflectionWord_apply_nonpos_or_length_eq (μ : WeightSpan Γ ℤ) (n : ℕ) :
    (∀ i, μ.lowerAlong (flattenWord (greedyReflectionWord μ n)) i ≤ 0) ∨
      (greedyReflectionWord μ n).length = n := by
  induction n generalizing μ with
  | zero => exact .inr rfl
  | succ n ih =>
    rw [greedyReflectionWord]
    split_ifs with h
    · have hi := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      simp only [flattenWord_cons, BasisSpan.lowerAlong_append,
        ← simpleReflection_of_apply_nonneg hi.le, List.length_cons, Nat.add_right_cancel_iff]
      exact ih _
    · exact .inl (by simpa [Finset.filter_nonempty_iff] using h)

/-- The dual $λ^* = -w_0 λ$ of a dominant weight `λ`, the highest weight of the dual of the
irreducible representation of highest weight `λ`. It is computed as the negative of the weight at
which the greedy reflection word for `λ` (with at most $3^{|V|}$ letters) ends. In finite type this
word ends at $w_0 λ$, because $3^{|V|}$ exceeds the number of positive roots, but this is only
proved for minuscule `λ`: then the dual is the negative of the weight at which any complete
minuscule word ends (`BasisSpan.toInt_dual` in `KLRW/Minuscule.lean`). Outside finite type the
value has no meaning. -/
def BasisSpan.dual (lam : DominantWeight Γ) : DominantWeight Γ :=
  (-(lam : WeightSpan Γ ℤ).lowerAlong
    (flattenWord (greedyReflectionWord (lam : WeightSpan Γ ℤ) (3 ^ Fintype.card V)))).map Int.toNat

end Dual

end KLRW
