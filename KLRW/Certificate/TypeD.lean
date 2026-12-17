/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Dynkin diagrams of type `D` in certificate checks

The Dynkin diagram of type `Dₙ` in the Bourbaki labelling, with the vertices shifted to
`0, 1, …, n - 1` (the vertex `i` is the simple root `α_{i + 1}`): a path `0 — 1 — ⋯ — (n - 2)`,
and the vertex `n - 1` attached to `n - 3`. For `n = 4` the vertex `1` is the central node,
adjacent to `0`, `2` and `3`.

Checking a certificate evaluates the adjacency of its vertices many times, in the kernel or in
compiled code, so the adjacency is defined by comparisons of the values of the vertices, and is
decided by evaluating them.
-/

@[expose] public section

namespace KLRW.Certificate

/-- The Dynkin diagram of type `Dₙ` on the vertices `0, 1, …, n - 1`: the edges are `i — i + 1`
for `i + 1 ≤ n - 2`, and `n - 3 — n - 1`. (For `n ≤ 3` this is a degenerate graph, which is not
a Dynkin diagram of type `D`.) -/
def dynkinD (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨ (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨
    (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)
  symm := ⟨fun _ _ h => by omega⟩
  loopless := ⟨fun _ h => by omega⟩

lemma dynkinD_adj {n : ℕ} {i j : Fin n} :
    (dynkinD n).Adj i j ↔ (i.val + 1 = j.val ∧ j.val + 2 ≤ n) ∨
      (j.val + 1 = i.val ∧ i.val + 2 ≤ n) ∨ (i.val + 3 = n ∧ j.val + 1 = n) ∨
      (j.val + 3 = n ∧ i.val + 1 = n) :=
  Iff.rfl

/-- Adjacency in the Dynkin diagram of type `D`, decided by comparing the values of the
vertices. -/
instance decidableRelDynkinDAdj (n : ℕ) : DecidableRel (dynkinD n).Adj :=
  fun _ _ => decidable_of_iff' _ dynkinD_adj

/-- The neighbours of the vertex `i` along the path `0 — 1 — ⋯ — (n - 2)`. -/
lemma dynkinD_adj_succ {n : ℕ} (i : Fin n) (hi : i.val + 2 < n) :
    (dynkinD n).Adj i ⟨i.val + 1, by omega⟩ :=
  Or.inl ⟨rfl, show i.val + 1 + 2 ≤ n by omega⟩

/-- The vertex `n - 1` is attached to `n - 3`. -/
lemma dynkinD_adj_last {n : ℕ} (hn : 3 ≤ n) :
    (dynkinD n).Adj ⟨n - 3, by omega⟩ ⟨n - 1, by omega⟩ :=
  Or.inr (Or.inr (Or.inl ⟨show n - 3 + 3 = n by omega, show n - 1 + 1 = n by omega⟩))

/-- In `D₄`, the vertex `1` is adjacent to `0`, `2` and `3`, and these are all the edges. -/
lemma dynkinD_four_adj {i j : Fin 4} :
    (dynkinD 4).Adj i j ↔ i ≠ j ∧ (i = 1 ∨ j = 1) := by
  revert i j
  decide

end KLRW.Certificate
