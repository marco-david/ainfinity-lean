/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.TypeD
public import KLRW.Certificate.TypeE
public import KLRW.ForMathlib.SimpleGraph

/-! # The Dynkin diagrams of types `D` and `E` are acyclic

The Dynkin diagrams `dynkinD n` (`KLRW/Certificate/TypeD.lean`) and `dynkinE n`
(`KLRW/Certificate/TypeE.lean`) have no cycles. (For type `A`, the path graph, this is Mathlib's
`SimpleGraph.isAcyclic_pathGraph`.) On an acyclic graph the parameters of the KLRW algebra can be
normalized to `1` when they are units (`KLRW/Rescaling/Normalization.lean`).

Each graph is contained in a graph built from a subgraph of the path graph by joining vertices
without neighbours by an edge: `n - 1` to `n - 3` in type `D`, and `0` to `2` and then `1` to `3`
in type `E`.
-/

@[expose] public section

namespace KLRW.Certificate

open SimpleGraph

/-- The Dynkin diagram of type `Dₙ` is acyclic. -/
theorem isAcyclic_dynkinD {n : ℕ} (hn : 3 ≤ n) : (dynkinD n).IsAcyclic := by
  let H : SimpleGraph (Fin n) := .fromRel fun i j => i.val + 1 = j.val ∧ j.val + 2 ≤ n
  have hH : H.IsAcyclic := (isAcyclic_pathGraph n).anti fun i j h => by
    simp only [H, fromRel_adj, pathGraph_adj] at h ⊢
    omega
  refine (hH.sup_edge_of_forall_not_adj (u := ⟨n - 3, by omega⟩) (v := ⟨n - 1, by omega⟩)
    (by rw [ne_eq, Fin.mk.injEq]; omega) fun w h => ?_).anti fun i j h => ?_
  · simp only [H, fromRel_adj] at h
    omega
  · rw [dynkinD_adj] at h
    simp only [sup_adj, H, fromRel_adj, edge_adj, ne_eq, Fin.ext_iff]
    omega

/-- The Dynkin diagram of type `Eₙ` is acyclic. -/
theorem isAcyclic_dynkinE {n : ℕ} (hn : 4 ≤ n) : (dynkinE n).IsAcyclic := by
  let H : SimpleGraph (Fin n) := .fromRel fun i j => 2 ≤ i.val ∧ i.val + 1 = j.val
  have hH : H.IsAcyclic := (isAcyclic_pathGraph n).anti fun i j h => by
    simp only [H, fromRel_adj, pathGraph_adj] at h ⊢
    omega
  have h₁ := hH.sup_edge_of_forall_not_adj (u := ⟨2, by omega⟩) (v := ⟨0, by omega⟩)
    (by simp [Fin.ext_iff]) fun w h => by simp only [H, fromRel_adj] at h; omega
  refine (h₁.sup_edge_of_forall_not_adj (u := ⟨3, by omega⟩) (v := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) fun w h => ?_).anti fun i j h => ?_
  · simp only [sup_adj, H, fromRel_adj, edge_adj, ne_eq, Fin.ext_iff] at h
    omega
  · rw [dynkinE_adj] at h
    simp only [sup_adj, H, fromRel_adj, edge_adj, ne_eq, Fin.ext_iff]
    omega

end KLRW.Certificate
