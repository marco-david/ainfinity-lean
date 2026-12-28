/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.ConeComponents
public import KLRW.FreeStrand.Cube
public import KLRW.FreeStrand.GluedBlockIdeal
public import KLRW.Standard.StandardMap

/-! # The cube is a projective resolution

Let the blocks of a set `B` of glued crossings be minuscule words of a state `Y`, and let the
parameters `r`, `t`, `u` be units. Let `T` be a complex with a triangular differential, whose
summands have the shape of the cube of `(Y, B)` and whose leading components are the maps of the
short exact sequences (`KLRW/FreeStrand/GluedBlockIdeal.lean`). This file proves that `T` is a
projective resolution of `A e_Y / J_B(Y)`, the quotient of `A e_Y` by the cyclotomic ideal of the
blocks of `B`. If `B` is the set of all crossings with a black right strand, this is the standard
module of `Y`.

So a finite check of the shape and of the leading components replaces a proof of exactness. The
other components of `T` do not matter, as long as the differential is triangular and squares to
zero.

## Main definitions

* `KLRW.cubeResolution`: the projective resolution of `A e_Y / J_B(Y)`.
* `KLRW.standardModuleResolution`: the projective resolution of the standard module of `Y`.

## Main statements

* `KLRW.HasCubeMaps.isResolutionOn`: a complex with the shape and the leading maps of the cube is a
  resolution.

## Proof sketch

The proof is an induction on the cube. The two halves are resolutions of
`A e_Y / J_{B - k₀}(Y)` and `A e_{Y'} / J_{B - k₁}(Y')`. Each of them has one summand of lowest
degree, and the component between these two summands is the map of the short exact sequence. The
cone lemma `KLRW.IsResolutionOn.cone` needs that this map is injective, which is
`KLRW.KLRWObject.IsGluedMinuscule.mem_cyclotomicIdeal_of_mul_mem`. Its cokernel is
`A e_Y / J_B(Y)`, by `KLRW.KLRWObject.IsGluedMinuscule.cyclotomicIdeal_eq_sup_span`.
-/

@[expose] public section

universe u v

namespace KLRW

open CategoryTheory KLRWObject

/-! ## A complex with the shape and the maps of the cube is a resolution -/

section Soundness

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {lo k : ℕ} {v w : T.ι}
variable {Y : KLRWObject P} {B : Finset (Fin (P.numStrands - 1))}

/-- Without glued crossings, the cube is the single module `A e_Y`, a resolution of itself. -/
lemma IsCubeShape.isResolutionOn_empty (hs : IsCubeShape T rank lo k Y ∅) (hv : rank v = lo) :
    IsResolutionOn T rank lo (lo + 2 ^ (∅ : Finset (Fin (P.numStrands - 1))).card) k
      (Submodule.comap (LinearMap.proj v) (cyclotomicIdeal θ (gluedBlock ∅) Y)) := by
  rw [Finset.card_empty, pow_zero]
  have hr (a : T.ι) (h₁ : lo ≤ rank a) (h₂ : rank a < lo + 1) : rank a = lo := by omega
  refine (isResolutionOn_bot fun a h₁ h₂ => hs.deg_of_rank_eq (hr a h₁ h₂)).congr fun x hx => ?_
  rw [cyclotomicIdeal_gluedBlock_empty, Submodule.mem_bot, Submodule.mem_comap, Submodule.mem_bot]
  refine ⟨fun h => h ▸ rfl, fun h => funext fun a => ?_⟩
  by_cases ha : lo ≤ rank a ∧ rank a < lo + 1
  · rw [hs.existsUnique_rank_eq.unique (hr a ha.1 ha.2) hv]
    exact h
  · exact apply_eq_zero_of_mem_leftModuleOn hx ha

/-- The first summand of a cube is its only summand of lowest degree. -/
lemma IsCubeShape.eq_of_deg_eq (hs : IsCubeShape T rank lo k Y B) (hw : rank w = lo) {a : T.ι}
    (h₁ : lo ≤ rank a) (h₂ : rank a < lo + 2 ^ B.card) (hd : T.deg a = k) : a = w :=
  hs.existsUnique_rank_eq.unique ((hs.deg_eq_iff h₁ h₂).1 hd) hw

variable [DecidableRel Γ.Adj]
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hr ht hu in
/-- **The cube is a resolution.** Let the blocks of `B` be minuscule words of `Y`, and let the
parameters be units. Let `T` have a triangular differential, and let its summands with ranks in
`[lo, lo + 2 ^ B.card)` have the shape and the leading maps of the cube of `(Y, B)`. Then this
part of `T` is a resolution that starts in degree `k`. Its boundaries of degree `k` are the tuples
whose component at the first summand `v` is in the cyclotomic ideal of the blocks of `B`, so it
resolves `A e_Y / J_B(Y)`. -/
theorem HasCubeMaps.isResolutionOn (hc : HasCubeMaps T rank lo Y B) (hT : IsTriangular T rank)
    (h : Y.IsGluedMinuscule B) (hs : IsCubeShape T rank lo k Y B) (hv : rank v = lo) :
    IsResolutionOn T rank lo (lo + 2 ^ B.card) k
      (Submodule.comap (LinearMap.proj v) (cyclotomicIdeal θ (gluedBlock B) Y)) := by
  induction hc generalizing k v with
  | nil lo Y => exact hs.isResolutionOn_empty hv
  | cone lo Y B hB _ _ hc ih₀ ih₁ =>
    have h2 := Finset.two_pow_card_eq hB
    have hpos : 0 < 2 ^ (B.card - 1) := by positivity
    have hs₁ := hs.pullLeft_erase_lastBlockFirst hB
    obtain ⟨w, hw, -⟩ := hs₁.existsUnique_rank_eq
    have h₀ := ih₀ (h.erase_max' hB) (hs.erase_max' hB) hv
    have h₁ := ih₁ (h.pullLeft_erase_lastBlockFirst hB) hs₁ hw
    have huniq := fun a => hs₁.eq_of_deg_eq hw (a := a)
    rw [Finset.card_erase_max'] at h₀
    rw [card_erase_lastBlockFirst, add_assoc, ← h2] at h₁ huniq
    have hvr : lo ≤ rank v ∧ rank v < lo + 2 ^ (B.card - 1) := by omega
    rw [h.cyclotomicIdeal_eq_sup_span hB, ← hc v w hv hw, ← comap_proj_sup_map_leftDOn hvr
      (hi := lo + 2 ^ B.card) (by omega) (hs₁.deg_of_rank_eq hw) huniq]
    refine .cone hT (by omega) (by omega) h₀ h₁ fun y hy hmem => ?_
    rw [Submodule.mem_comap, LinearMap.proj_apply,
      leftDOn_apply_eq_mul_leftComponent hvr huniq hy, hc v w hv hw] at hmem
    refine h.mem_cyclotomicIdeal_of_mul_mem hr ht hu hB ?_ hmem
    rw [← hs₁.leftIdem_of_rank_eq hw]
    exact hy.1.1 w

end Soundness

/-! ## The projective resolutions -/

section Resolution

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type v} [CommRing S] {θ : KLRWParams S Γ} {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)} {rank : T.ι → ℕ} {Y : KLRWObject P}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

section Cube

variable {B : Finset (Fin (P.numStrands - 1))}
variable (h : Y.IsGluedMinuscule B) (hT : IsTriangular T rank) (hs : IsCubeShape T rank 0 0 Y B)
  (hc : HasCubeMaps T rank 0 Y B) (hall : ∀ a, rank a < 2 ^ B.card)

/-- **The cube as a projective resolution.** Let the blocks of `B` be minuscule words of `Y`, and
let the parameters be units. If `T` has a triangular differential, and all its summands together
have the shape and the leading maps of the cube of `(Y, B)`, then the complex of projective left
modules of `T` is a projective resolution of `A e_Y / J_B(Y)`, the quotient of `A e_Y` by the
cyclotomic ideal of the blocks of `B`. -/
noncomputable def cubeResolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ Y) :
        KLRWAlg θ P ⧸ cyclotomicIdeal θ (gluedBlock B) Y)})) :=
  have hv := hs.existsUnique_rank_eq.exists.choose_spec
  (idemQuotientResolution (hs.idem_eq _ (Nat.zero_le _) ((hall _).trans_eq (Nat.zero_add _).symm))
    (hs.deg_of_rank_eq hv) (fun a => (hall a).trans_eq (Nat.zero_add _).symm)
    (hc.isResolutionOn hr ht hu hT h hs hv)).ofIso
      (eqToIso (by rw [hs.obj_of_rank_eq hv]))

/-- The complex of `cubeResolution` is the complex of projective left modules of `T`. -/
@[simp] lemma cubeResolution_complex :
    (cubeResolution hr ht hu h hT hs hc hall).complex = leftChainComplex T := rfl

end Cube

variable (hY : Y.IsBlockMinuscule) (hT : IsTriangular T rank)
  (hs : IsCubeShape T rank 0 0 Y Y.blackCrossings) (hc : HasCubeMaps T rank 0 Y Y.blackCrossings)
  (hall : ∀ a, rank a < 2 ^ Y.blackCrossings.card)

/-- **The projective resolution of a standard module.** Let the blocks of `Y` be minuscule words,
and let the parameters be units. If `T` has a triangular differential, and all its summands together
have the shape and the leading maps of the cube of `Y` and all crossings with a black right strand,
then the complex of projective left modules of `T` is a projective resolution of the standard module
of `Y`. -/
noncomputable def standardModuleResolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (standardModule θ Y)) :=
  (cubeResolution hr ht hu hY.isGluedMinuscule hT hs hc hall).ofIso
    (eqToIso (congrArg (fun I : Ideal (KLRWAlg θ P) => ModuleCat.of (KLRWAlg θ P)
      (Submodule.span (KLRWAlg θ P) {(Submodule.Quotient.mk (idemMorph θ Y) : KLRWAlg θ P ⧸ I)}))
      (cyclotomicIdeal_gluedBlock_blackCrossings hr ht hu hY)))

/-- The complex of `standardModuleResolution` is the complex of projective left modules of `T`. -/
@[simp] lemma standardModuleResolution_complex :
    (standardModuleResolution hr ht hu hY hT hs hc hall).complex = leftChainComplex T := rfl

end Resolution

end KLRW
