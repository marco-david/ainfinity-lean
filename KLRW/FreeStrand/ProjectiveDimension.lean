/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.FreeStrand.BindStrandExact
public import KLRW.FreeStrand.BindStrandInjective
public import KLRW.FreeStrand.GluedBlock
public import KLRW.FreeStrand.StandardIdeal
public import KLRW.Standard.ProjectiveDimension

/-! # The projective dimension of the standard modules and of the cup modules

Let the parameters `r`, `t`, `u` be units. This file bounds the projective dimension of the
standard module of a state whose blocks are minuscule words, and with it the projective dimension
of the cup modules of a structure with two red strands and weight zero.

A set `B` of glued crossings cuts the positions into blocks (`KLRW.gluedBlock`), and the module
`A e_Y / J_B(Y)` is the quotient of `A e_Y` by the cyclotomic ideal of these blocks. Without glued
crossings it is the projective module `A e_Y`. If the glued crossings are the crossings with a black
right strand, it is the standard module of `Y`. Cutting the last glued crossing of the last block
`[ρ, q]`, or moving the strand at `q` to `ρ` and cutting the first one, gives the short exact
sequence

`0 → A e_Ȳ / J_{B - k₁}(Ȳ) → A e_Y / J_{B - k₀}(Y) → A e_Y / J_B(Y) → 0`

of Kang and Kashiwara (`KLRW/FreeStrand/BindStrand.lean`, `BindStrandInjective.lean`,
`BindStrandExact.lean`). So the projective dimension of `A e_Y / J_B(Y)` is at most the number of
glued crossings, by induction.

## Main statements

* `KLRW.KLRWObject.IsGluedMinuscule.hasProjectiveDimensionLT_idemQuotient`: the module
  `A e_Y / J_B(Y)` has projective dimension less than `B.card + 1`.
* `KLRW.KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_standardModule`: the standard module
  of a state whose blocks are minuscule words has projective dimension at most the number of black
  strands.
* `KLRW.KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph`: for two red
  strands and weight zero, the cup module `A e_X / A f A e_X` of such a state has projective
  dimension less than twice the number of strands.

The bounds say that the modules have finite projective resolutions. They do not give a resolution,
and the last bound is not sharp.
-/

public section

universe u v

namespace KLRW

open CategoryTheory KLRWObject

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type v} [CommRing S] {θ : KLRWParams S Γ}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hr ht hu

/-! ## The standard modules -/

section Standard

variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {Y : KLRWObject P}

/-- **The quotients by the cyclotomic ideals have finite projective dimension.** Let the blocks of
the set `B` of glued crossings be minuscule words of `Y`, and let the parameters be units. Then the
quotient of `A e_Y` by the cyclotomic ideal of these blocks has projective dimension less than
`B.card + 1`: one more than the number of black strands that are not free. -/
theorem KLRWObject.IsGluedMinuscule.hasProjectiveDimensionLT_idemQuotient
    {B : Finset (Fin (P.numStrands - 1))} (h : Y.IsGluedMinuscule B) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ Y) :
        KLRWAlg θ P ⧸ cyclotomicIdeal θ (gluedBlock B) Y)})) (B.card + 1) := by
  induction hn : B.card generalizing Y B with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    rw [cyclotomicIdeal_gluedBlock_empty]
    exact hasProjectiveDimensionLT_idemQuotient_bot θ Y
  | succ n ih =>
    obtain ⟨k₁, hk₁, k₀, hk₀, ρ, q, hρq, hblock, hF, hB, hred, hblack, hmin, h₀, h₁⟩ :=
      h.exists_lastBlock (Finset.card_pos.1 (by omega))
    have mB := gluedBlock_monotone B
    have mF := gluedBlock_monotone (B.erase k₀)
    have mB' := gluedBlock_monotone (B.erase k₁)
    have hq := hblack q hρq le_rfl
    have := ih h₀ (by rw [Finset.card_erase_of_mem hk₀]; omega)
    exact hasProjectiveDimensionLT_idemQuotient_of_exact (blockHom_le_klrwHom θ _ _ _
        (pullLeftMorph_mem_blockHom θ mB Y ((hblock ρ).2 ⟨le_rfl, hρq.le⟩)))
      (fun x hx => mul_pullLeftMorph_mem_cyclotomicIdeal mB mF hρq hblock hF hB hq hx)
      (cyclotomicIdeal_eq_sup_span_pullLeftMorph mB mF mB' hρq hblock hF hB hred hblack)
      (fun x => mem_cyclotomicIdeal_of_mul_pullLeftMorph_mem hr ht hu mB' hρq hblock hF hB hmin hq)
      (ih h₁ (by rw [Finset.card_erase_of_mem hk₁]; omega))
      (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by omega))

/-- **A standard module has finite projective dimension.** Let the blocks of `Y` be minuscule
words, and let the parameters be units. Then the standard module of `Y` has projective dimension at
most the number of black strands. -/
theorem KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_standardModule
    (hY : Y.IsBlockMinuscule) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRWAlg θ P) (standardModule θ Y))
      (P.numStrands - numRed + 1) := by
  have h := hY.isGluedMinuscule.hasProjectiveDimensionLT_idemQuotient hr ht hu
  rw [cyclotomicIdeal_congr θ Y.gluedBlock_blackCrossings_eq_iff Y,
    cyclotomicIdeal_redBlock_eq_standardIdeal hY hr ht hu] at h
  have := Y.card_blackCrossings_add_le
  exact hasProjectiveDimensionLT_of_ge _ (Y.blackCrossings.card + 1) _ (by omega)

end Standard

/-! ## The cup modules -/

section Cup

variable {P : KLRWStructure Γ 2} [LinearOrder V] (hw : P.weight = 0) {X : KLRWObject P}

include hw

/-- **A cup module has finite projective dimension.** Let `P` have two red strands and weight zero,
and let the parameters be units. For a state `X` whose blocks are minuscule words, for example a
minuscule state, the cup module `A e_X / A f A e_X` has projective dimension less than twice the
number of strands. Here `f` is the violated idempotent. -/
theorem KLRWObject.IsBlockMinuscule.hasProjectiveDimensionLT_span_mk_idemMorph
    (hX : X.IsBlockMinuscule) :
    HasProjectiveDimensionLT (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) (2 * P.numStrands) := by
  obtain ⟨i, hi, -⟩ := hX.existsUnique_blockRep
  have := KLRW.hasProjectiveDimensionLT_span_mk_idemMorph hr ht hu hw
    (fun j => j.2.2.hasProjectiveDimensionLT_standardModule hr ht hu) i
  have h2 : 2 ≤ P.numStrands := Nat.le_add_left 2 _
  have hI (m x : KLRWAlg θ P) (hx : x ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) :
      x * m ∈ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal :=
    TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mem_asIdeal.1 hx))
  exact hasProjectiveDimensionLT_idemQuotient_of_mul_eq (farMorph_mem_klrwHom θ X i.1)
    (farMorph_mem_klrwHom θ i.1 X) (hI _) (hI _) (farMorph_mul_farMorph_symm θ hi.symm)
    (hasProjectiveDimensionLT_of_ge _ (P.numStrands - 2 + 1 + P.numStrands + 1) _ (by omega))

end Cup

end KLRW
