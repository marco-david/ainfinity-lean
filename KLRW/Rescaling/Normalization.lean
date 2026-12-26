/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.SimpleGraph
public import KLRW.Rescaling.Category

/-! # Normalizing the parameters of the KLRW algebra

If all parameters `θ.r i`, `θ.t d`, `θ.u i` are units and the graph `Γ` is acyclic, a rescaling
of the generators carries the parameters `θ` to the parameters `1` (`KLRWParams.one`). So the
KLRW algebra with parameters `θ` is isomorphic to the one with all parameters `1`
(`KLRWRescaling.algEquiv`), and `KLRWCat.rescaleEquiv` gives an equivalence of the KLRW
categories.

## The rescaling

The compatibility conditions of `KLRWRescaling.IsCompatible` for `θ' = 1` are
`θ.r i = β i γ i i`, `β i θ.t (i, j) = γ i j γ j i` for adjacent `i` and `j`,
`β i θ.u i = δ i`, and `γ i j γ j i = 1` for distinct non-adjacent `i` and `j`. The second
condition for `(i, j)` and `(j, i)` forces `β i θ.t (i, j) = β j θ.t (j, i)`: the scalars of the
dots must form a potential for the ratios `θ.t (i, j) / θ.t (j, i)` along the edges. This is
where the graph must have no cycle: the product of these ratios around a cycle is invariant under
rescaling, so on a graph with a cycle the parameters can be normalized only if it is `1`.

Given such `β`, the rescaling takes `γ i i = θ.r i / β i`; for an edge `{i, j}`, `γ i j` is
`β i θ.t (i, j)` on one of the two darts (chosen by an auxiliary linear order of the vertices)
and `1` on the other; `γ i j = 1` for distinct non-adjacent `i` and `j`; and `δ i = β i θ.u i`.

## Main statements

* `KLRW.KLRWRescaling.exists_isCompatible_one_of_potential`: the rescaling to the parameters `1`,
  given units `β` with `β i θ.t (i, j) = β j θ.t (j, i)` along every edge.
* `KLRW.KLRWRescaling.exists_isCompatible_one`: the same on every acyclic graph, where `β`
  exists (`SimpleGraph.IsAcyclic.exists_potential`).
* `KLRW.KLRWRescaling.nonempty_algEquiv_one`: the KLRW algebra with unit parameters on an
  acyclic graph is isomorphic to the one with the parameters `1`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} {Γ : SimpleGraph V} {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

namespace KLRWRescaling

/-- **Normalization of the parameters, given a potential.** If the parameters `θ` are units and
there are units `β` with `β i θ.t (i, j) = β j θ.t (j, i)` along every edge, then there is a
rescaling, with inverse scalars, that carries the parameters `θ` to the parameters `1`. -/
theorem exists_isCompatible_one_of_potential (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (β : V → Sˣ)
    (hβ : ∀ d : Γ.Dart, (β d.fst : S) * θ.t d = β d.snd * θ.t d.symm) :
    ∃ ρ ρ' : KLRWRescaling S Γ, ρ.IsCompatible θ (KLRWParams.one S Γ) ∧ ρ.IsInverse ρ' := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let γ : V → V → Sˣ := fun i j => if i = j then (hr i).unit * (β i)⁻¹ else
    if h : Γ.Adj i j ∧ i < j then β i * (ht ⟨(i, j), h.1⟩).unit else 1
  refine ⟨⟨fun i => β i, fun i j => γ i j, fun i => β i * (hu i).unit⟩,
    ⟨fun i => ↑(β i)⁻¹, fun i j => ↑(γ i j)⁻¹, fun i => ↑(β i * (hu i).unit)⁻¹⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun i => (β i).mul_inv, fun i j => (γ i j).mul_inv, fun i => (β i * (hu i).unit).mul_inv⟩⟩
  · intro i
    simp [γ, mul_left_comm (β i : S)]
  · rintro ⟨⟨i, j⟩, h⟩
    rcases lt_or_gt_of_ne h.ne with hij | hij
    · simp [γ, h.ne, h.ne.symm, h, hij, hij.not_gt]
    · have e := hβ ⟨(i, j), h⟩
      simp only [SimpleGraph.Dart.symm, Prod.swap_prod_mk] at e
      simp [γ, h.ne, h.ne.symm, h.symm, hij, hij.not_gt, e]
  · intro i
    simp
  · intro i j hij hadj
    have hadj' : ¬ Γ.Adj j i := fun h => hadj h.symm
    simp [γ, hij, Ne.symm hij, hadj, hadj']

/-- **Normalization of the parameters on an acyclic graph.** On an acyclic graph (for example a
Dynkin diagram of finite type), if the parameters `θ` are units, there is a rescaling, with
inverse scalars, that carries the parameters `θ` to the parameters `1`. -/
theorem exists_isCompatible_one (hΓ : Γ.IsAcyclic) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    ∃ ρ ρ' : KLRWRescaling S Γ, ρ.IsCompatible θ (KLRWParams.one S Γ) ∧ ρ.IsInverse ρ' := by
  obtain ⟨β, hβ⟩ := hΓ.exists_potential (fun d => (ht d).unit * (ht d.symm).unit⁻¹)
    (fun d => by simp only [SimpleGraph.Dart.symm_symm, mul_inv_rev, inv_inv])
  refine exists_isCompatible_one_of_potential hr ht hu β fun d => ?_
  have e := congrArg (fun x : Sˣ => (x : S) * θ.t d.symm) (hβ d)
  simpa [mul_assoc] using e.symm

variable [DecidableEq V] [Fintype V] {numRed : ℕ} (P : KLRWStructure Γ numRed)

/-- On an acyclic graph, the KLRW algebra whose parameters are units is isomorphic, as an
`S`-algebra, to the KLRW algebra with all parameters `1`. (The isomorphism is a rescaling of the
generators: `exists_isCompatible_one` with `KLRWRescaling.algEquiv` keeps this information.) -/
theorem nonempty_algEquiv_one (hΓ : Γ.IsAcyclic) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Nonempty (KLRWAlg θ P ≃ₐ[S] KLRWAlg (KLRWParams.one S Γ) P) :=
  let ⟨_, _, hρ, hinv⟩ := exists_isCompatible_one hΓ hr ht hu
  ⟨algEquiv hρ hinv⟩

end KLRWRescaling

end KLRW
