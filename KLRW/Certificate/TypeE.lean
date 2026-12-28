/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.RootLattice
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # Dynkin diagrams of type `E` in certificate checks

The Dynkin diagram of type `Eₙ`, `n = 6, 7, 8`, in the Bourbaki labelling, with the vertices
shifted to `0, 1, …, n - 1` (the vertex `i` is the simple root `α_{i + 1}`): a path
`0 — 2 — 3 — ⋯ — (n - 1)`, and the vertex `1` attached to `3`. So `3` is the node with three
neighbours, `1`, `2` and `4`.

The graph is the symmetric closure (`SimpleGraph.fromRel`) of the relation that lists each
edge once, so its adjacency is decided by comparing the values of the vertices. Its Cartan
matrix is Mathlib's `CartanMatrix.E n` (`cartanMatrix_dynkinE`).

`KLRW/Certificate/Cases/E6Omega1Presentation.lean` checks a presentation of the cup module of `E₆`,
`ω₁`, on this diagram. No resolution of a cup module of type `E` is checked from data in the
default build; resolutions for `E₆` and `E₇` are proved to exist in `KLRW/FreeStrand/Cases.lean`.
-/

@[expose] public section

namespace KLRW.Certificate

/-- The Dynkin diagram of type `Eₙ` on the vertices `0, 1, …, n - 1`: the edges are `0 — 2`,
`1 — 3`, and `i — i + 1` for `2 ≤ i`. (This is a Dynkin diagram of type `E` for `n = 6, 7, 8`.
For `n ≤ 5` it is a graph of another type.) -/
def dynkinE (n : ℕ) : SimpleGraph (Fin n) :=
  .fromRel fun i j =>
    (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3) ∨ (2 ≤ i.val ∧ i.val + 1 = j.val)

/-- Adjacency in the Dynkin diagram of type `E`, decided by comparing the values of the
vertices. -/
instance decidableRelDynkinEAdj (n : ℕ) : DecidableRel (dynkinE n).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel _).Adj)

/-- The edges of the Dynkin diagram of type `E`, in both directions. -/
lemma dynkinE_adj {n : ℕ} {i j : Fin n} :
    (dynkinE n).Adj i j ↔ (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
      (i.val = 1 ∧ j.val = 3) ∨ (j.val = 1 ∧ i.val = 3) ∨ (2 ≤ i.val ∧ i.val + 1 = j.val) ∨
      (2 ≤ j.val ∧ j.val + 1 = i.val) := by
  simp only [dynkinE, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

/-- The Cartan matrix of the graph `dynkinE n` is Mathlib's Cartan matrix of type `E`. -/
lemma cartanMatrix_dynkinE (n : ℕ) : (dynkinE n).cartanMatrix = CartanMatrix.E n := by
  ext i j
  simp only [SimpleGraph.cartanMatrix_apply, CartanMatrix.E, Matrix.of_apply, dynkinE_adj]

/-- The first vertex is attached to the third one: `α₁ — α₃`. -/
lemma dynkinE_adj_zero_two {n : ℕ} (hn : 3 ≤ n) :
    (dynkinE n).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
  dynkinE_adj.2 (Or.inl ⟨rfl, rfl⟩)

/-- The second vertex is attached to the fourth one: `α₂ — α₄`. -/
lemma dynkinE_adj_one_three {n : ℕ} (hn : 4 ≤ n) :
    (dynkinE n).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ :=
  dynkinE_adj.2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- The neighbours of the vertex `i` along the path `2 — 3 — ⋯ — (n - 1)`. -/
lemma dynkinE_adj_succ {n : ℕ} (i : Fin n) (h2 : 2 ≤ i.val) (hi : i.val + 1 < n) :
    (dynkinE n).Adj i ⟨i.val + 1, hi⟩ :=
  dynkinE_adj.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩)))))

/-- The first two vertices have one neighbour each, so they are not adjacent to each other. -/
lemma not_dynkinE_adj_zero_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ (dynkinE n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  simp [dynkinE_adj]

/-- The five edges of `E₆`: the path `0 — 2 — 3 — 4 — 5`, and `1 — 3`. -/
lemma dynkinE_six_adj {i j : Fin 6} :
    (dynkinE 6).Adj i j ↔
      (i, j) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5)] ∨
      (j, i) ∈ [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5)] := by
  revert i j
  decide

end KLRW.Certificate
