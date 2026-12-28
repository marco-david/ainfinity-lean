/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Potentials on acyclic graphs

Let `c` assign an element of a group to every dart of a simple graph, with `c d.symm = (c d)⁻¹`.
On an acyclic graph, there is a *potential* `β` with `β d.snd = β d.fst * c d` for every dart `d`:
fix a root in every connected component, and let `β v` be the product of `c` along the unique path
from the root to `v`. (On a graph with a cycle this fails in general: the product of `c` around a
cycle is an obstruction.)

This does not mention anything specific to KLRW algebras and is a candidate for Mathlib. It is
used to normalize the parameters of KLRW algebras on Dynkin diagrams of finite type
(`KLRW/Rescaling/Normalization.lean`).

## Main statements

* `SimpleGraph.IsAcyclic.prod_darts_path_of_adj`: the products of `c` along the paths from a
  common start to two adjacent vertices differ by `c` of the dart between them.
* `SimpleGraph.IsAcyclic.exists_potential`: the potential exists.
* `SimpleGraph.IsAcyclic.sup_edge_of_forall_not_adj`: attaching a vertex without neighbours to
  an acyclic graph by an edge keeps it acyclic (used to show that the Dynkin diagrams of types `D`
  and `E` are acyclic).
-/

@[expose] public section

namespace SimpleGraph

variable {V G : Type*} [Group G] {Γ : SimpleGraph V}

/-- On an acyclic graph, the products of `c` along the paths from `a` to two adjacent vertices `u`
and `v` differ by `c` of the dart from `u` to `v`. -/
theorem IsAcyclic.prod_darts_path_of_adj (hΓ : Γ.IsAcyclic) (c : Γ.Dart → G)
    (hc : ∀ d, c d.symm = (c d)⁻¹) {a u v : V} (q : Γ.Path a u) (q' : Γ.Path a v)
    (h : Γ.Adj u v) :
    (q'.1.darts.map c).prod = (q.1.darts.map c).prod * c ⟨(u, v), h⟩ := by
  classical
  by_cases hv : v ∈ q.1.support
  · have h₁ := (hΓ.subsingleton_path a v).elim ⟨_, q.2.takeUntil hv⟩ q'
    have h₂ := (hΓ.subsingleton_path v u).elim ⟨_, q.2.dropUntil hv⟩ (Path.singleton h.symm)
    have hq := congrArg (fun w : Γ.Walk a u => (w.darts.map c).prod) (q.1.take_spec hv)
    simp only [Walk.darts_append, List.map_append, List.prod_append] at hq
    have h₃ : q.1.dropUntil v hv = (Path.singleton h.symm).1 := congrArg Subtype.val h₂
    rw [← hq, ← h₁, h₃]
    have hs : c ⟨(v, u), h.symm⟩ = (c ⟨(u, v), h⟩)⁻¹ := hc ⟨(u, v), h⟩
    simp [Path.singleton, hs]
  · have h₁ := (hΓ.subsingleton_path a v).elim ⟨_, q.2.concat hv h⟩ q'
    rw [← h₁]
    simp

/-- **Potentials on acyclic graphs.** Let `c` assign an element of a group to every dart of an
acyclic graph, with `c d.symm = (c d)⁻¹`. Then there is a function `β` on the vertices with
`β d.snd = β d.fst * c d` for every dart `d`. -/
theorem IsAcyclic.exists_potential (hΓ : Γ.IsAcyclic) (c : Γ.Dart → G)
    (hc : ∀ d, c d.symm = (c d)⁻¹) : ∃ β : V → G, ∀ d : Γ.Dart, β d.snd = β d.fst * c d := by
  classical
  have hr (v : V) : Γ.Reachable (Γ.connectedComponentMk v).out v :=
    ConnectedComponent.eq.1 (Quot.out_eq _)
  refine ⟨fun v => (((hr v).some.toPath).1.darts.map c).prod, fun d => ?_⟩
  have e : (Γ.connectedComponentMk d.snd).out = (Γ.connectedComponentMk d.fst).out := by
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj d.adj.symm]
  have key := hΓ.prod_darts_path_of_adj c hc (hr d.fst).some.toPath
    ⟨_, (Walk.isPath_copy _ e rfl).2 ((hr d.snd).some.toPath).2⟩ d.adj
  simpa using key

/-- Joining a vertex `v` without neighbours to a vertex `u` by an edge keeps a graph acyclic. (For
`u = v` the graph does not change.) -/
theorem IsAcyclic.sup_edge_of_forall_not_adj (hΓ : Γ.IsAcyclic) {u v : V}
    (hv : ∀ w, ¬ Γ.Adj v w) : (Γ ⊔ edge u v).IsAcyclic := by
  obtain rfl | huv := eq_or_ne u v
  · simpa using hΓ
  refine hΓ.sup_edge_of_not_reachable fun h => ?_
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => exact huv rfl
  | cons h' _ => exact hv _ h'

end SimpleGraph
