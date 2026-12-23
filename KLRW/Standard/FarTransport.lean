/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Independence

/-! # Transport of a standard module along a far morphism

Let `Y'` and `Y₂` be two states of one far class. The right multiplication with the far morphism
`KLRW.farMorph θ Y' Y₂` from `Y₂` to `Y'` maps the left ideal `KLRW.standardIdeal θ Y'` into the
left ideal `KLRW.standardIdeal θ Y₂`, and the morphism `KLRW.standardMorph θ Y' c` to
`KLRW.standardMorph θ Y₂ c`. The far morphism in the other direction gives the inverse. So the
standard modules of `Y'` and `Y₂` are isomorphic, and the isomorphism identifies their bases.

## Main statements

* `KLRW.farMorph_mul_farMorph`: the composite of two far morphisms is a far morphism;
  `KLRW.farMorph_mul_farMorph_symm`: the far morphisms in the two directions are inverse to each
  other.
* `KLRW.KLRWObject.IsFarReachable.standardIndexSet_eq`: the states of a far class have the same
  index set.
* `KLRW.standardMorph_mul_farMorph`: the transport of the morphisms `KLRW.standardMorph`.
* `KLRW.mul_farMorph_mem_standardIdeal`, `KLRW.standardIdeal_le_comap_farMorph`: the transport of
  the ideals.

## Proof

A word of far crossings from `Y₂` to `Y'`, followed by one from `Y'` to `U`, is a word of far
crossings from `Y₂` to `U`. The other statements follow, because the index set, the exits and the
morphisms of the exits depend on the state only through its far class, its blocks and the far
morphisms from it.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {U Y' Y₂ : KLRWObject P}

/-! ## Composites of far morphisms -/

section FarMorph

variable (θ : KLRWParams S Γ)

/-- **Far morphisms compose**: the far morphism from `Y₂` to `Y'`, followed by the far morphism
from `Y'` to `U`, is the far morphism from `Y₂` to `U`. -/
theorem farMorph_mul_farMorph (hU : U.IsFarReachable Y') (h : Y'.IsFarReachable Y₂) :
    farMorph θ U Y' * farMorph θ Y' Y₂ = farMorph θ U Y₂ := by
  obtain ⟨w, hw, rfl⟩ := hU
  rw [farMorph_eq_wordMorph θ hw rfl, wordMorph_mul_farMorph θ h hw]

/-- **Far morphisms are invertible**: the far morphisms between two states of a far class, in the
two directions, are inverse to each other. -/
theorem farMorph_mul_farMorph_symm (h : Y'.IsFarReachable Y₂) :
    farMorph θ Y' Y₂ * farMorph θ Y₂ Y' = idemMorph θ Y' := by
  rw [farMorph_mul_farMorph θ h h.symm, farMorph_self]

end FarMorph

/-! ## The index set and the morphisms -/

/-- The states of a far class have the same index set. -/
theorem KLRWObject.IsFarReachable.standardIndexSet_eq (h : Y'.IsFarReachable Y₂) :
    Y'.standardIndexSet = Y₂.standardIndexSet := by
  ext c
  rw [standardIndexSet, standardIndexSet, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h.redBlock_eq]
  exact and_congr_right fun _ => ⟨fun hc => hc.trans h, fun hc => hc.trans h.symm⟩

variable {θ : KLRWParams S Γ}

/-- **The transport of the morphisms** `KLRW.standardMorph` along a far morphism. The hypothesis
on the source of the shuffle holds for all elements of the index set. -/
theorem standardMorph_mul_farMorph (h : Y'.IsFarReachable Y₂)
    {c : KLRWObject P × Equiv.Perm (Fin P.numStrands)}
    (hc : (shuffleSource c.1 c.2).IsFarReachable Y') :
    standardMorph θ Y' c * farMorph θ Y' Y₂ = standardMorph θ Y₂ c := by
  rw [standardMorph, mul_assoc, farMorph_mul_farMorph θ hc h, standardMorph]

/-! ## The ideals -/

/-- The morphism of an exit of `Y'` with a black right strand, after a far morphism, lies in the
ideal of `Y₂`: the same crossing is an exit of `Y₂`. -/
lemma KLRWObject.Exit.comorph_mul_farMorph_mem (h : Y'.IsFarReachable Y₂) (e : Y'.Exit)
    (he : (e.state.strandSeq (adjRight e.crossing)).color = .black) :
    e.comorph θ * farMorph θ Y' Y₂ ∈ standardIdeal θ Y₂ := by
  rw [comorph, mul_assoc, farMorph_mul_farMorph θ e.isFarReachable.symm h]
  exact comorph_mem_standardIdeal
    ⟨e.state, e.crossing, h.symm.trans e.isFarReachable, e.not_isFarCross, e.not_bothRed⟩ he

/-- **The transport of the ideals**: the right multiplication with the far morphism from `Y₂` to
`Y'` maps the ideal of `Y'` into the ideal of `Y₂`. -/
theorem standardIdeal_le_comap_farMorph (h : Y'.IsFarReachable Y₂) :
    standardIdeal θ Y' ≤ Submodule.comap
      (LinearMap.toSpanSingleton (KLRWAlg θ P) (KLRWAlg θ P) (farMorph θ Y' Y₂))
      (standardIdeal θ Y₂) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, he, rfl⟩
  exact e.comorph_mul_farMorph_mem h he

/-- The transport of the ideals, for one element. -/
theorem mul_farMorph_mem_standardIdeal (h : Y'.IsFarReachable Y₂) {x : KLRWAlg θ P}
    (hx : x ∈ standardIdeal θ Y') : x * farMorph θ Y' Y₂ ∈ standardIdeal θ Y₂ :=
  standardIdeal_le_comap_farMorph h hx

end KLRW
