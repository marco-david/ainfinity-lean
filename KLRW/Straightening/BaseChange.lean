/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange
public import KLRW.Straightening.Interpretation

/-! # Interpretation of raw words under base change

The interpretation of raw words and raw elements in the KLRW algebra commutes with base change
along a ring homomorphism `f : S →+* T` (`KLRWAlg.baseChange`): interpreting with the parameters
`θ.map f` the raw element whose coefficients are mapped by `f` is the base change of the
interpretation with the parameters `θ` (`RawElt.interp_mapCoeff`).

This lets an identity of raw elements checked over one ring (for instance `ℤ`, with all
parameters `1`) be transferred to the KLRW algebra over any ring it maps to.
-/

@[expose] public section

namespace KLRW.Straightening

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed} {S T : Type*} [CommRing S] [CommRing T]
variable (f : S →+* T) (θ : KLRWParams S Γ)

/-- Interpreting raw generators commutes with base change. -/
lemma interpGens_baseChange (M : KLRWObject P) (gens : List RawGen) :
    interpGens (θ.map f) M gens = KLRWAlg.baseChange f θ (interpGens θ M gens) := by
  cases h : toOps? P gens with
  | none => rw [interpGens_of_toOps?_eq_none _ h, interpGens_of_toOps?_eq_none _ h, map_zero]
  | some ops =>
    rw [interpGens_of_toOps?_eq_some _ h, interpGens_of_toOps?_eq_some _ h,
      KLRWAlg.baseChange_wordMorph]

/-- Interpreting a raw word commutes with base change. -/
lemma RawWord.interp_baseChange (w : RawWord V numRed) :
    w.interp (θ.map f) P = KLRWAlg.baseChange f θ (w.interp θ P) := by
  by_cases hex : ∃ M : KLRWObject P, M.toList = w.src
  · obtain ⟨M, hM⟩ := hex
    rw [RawWord.interp_of_src_eq _ hM.symm, RawWord.interp_of_src_eq _ hM.symm,
      interpGens_baseChange]
  · have h : ∀ M : KLRWObject P, M.toList ≠ w.src := fun M hM => hex ⟨M, hM⟩
    rw [RawWord.interp_of_forall_ne _ h, RawWord.interp_of_forall_ne _ h, map_zero]

/-- **Interpreting a raw element commutes with base change**: interpreting with the parameters
`θ.map f` the raw element with coefficients mapped by `f` is the base change of the
interpretation with the parameters `θ`. -/
theorem RawElt.interp_mapCoeff (x : RawElt S V numRed) :
    RawElt.interp (θ.map f) P (RawElt.mapCoeff f x) =
      KLRWAlg.baseChange f θ (RawElt.interp θ P x) := by
  induction x with
  | nil => exact (map_zero _).symm
  | cons t x ih =>
    simp only [RawElt.mapCoeff, List.map_cons, RawElt.interp_cons] at ih ⊢
    rw [ih, map_add, KLRWAlg.baseChange_smul, RawWord.interp_baseChange]

end KLRW.Straightening
