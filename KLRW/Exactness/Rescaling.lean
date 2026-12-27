/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.BaseChange
public import KLRW.Exactness.ExactAt
public import KLRW.Rescaling.Category

/-! # Exactness under a rescaling of the generators

A rescaling of the generators with inverse scalars is an equivalence of KLRW categories that is the
identity on objects (`KLRW/Rescaling/Category.lean`). A fully faithful linear functor preserves
exactness of the complexes of morphisms into a complex of formal direct summands
(`KLRW/Exactness/BaseChange.lean`), so the rescaling preserves exactness at an object
(`KLRW.IsExactAt`).

## Main statements

* `KLRW.IsExactAt.map_rescale`: the rescaling equivalence preserves exactness at an object.
-/

@[expose] public section

namespace KLRW

open CategoryTheory CategoryTheory.IdempotentSumComplex

variable {T V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable [CommRing T] {P : KLRWStructure Γ numRed}

/-- The rescaling equivalence preserves exactness at an object: if the complexes of morphisms
from `Y` into a complex of formal direct summands of the KLRW category with parameters `θ` are
exact (`IsExactAt`), so are those into its image under the rescaling. -/
theorem IsExactAt.map_rescale {θ θ' : KLRWParams T Γ} {ρ ρ' : KLRWRescaling T Γ}
    (hρ : ρ.IsCompatible θ θ') (hinv : ρ.IsInverse ρ') {𝕋 : IdempotentSumComplex (KLRWCat θ P)}
    {Y : KLRWObject P} (h : IsExactAt 𝕋 Y) : IsExactAt (𝕋.map (KLRWCat.rescale hρ)) Y := by
  have := KLRWCat.full_rescale (P := P) hρ hinv
  have := KLRWCat.faithful_rescale (P := P) hρ hinv
  exact ⟨fun n => (h.1 n).map_of_full_of_faithful _,
    fun hY => (h.2 hY).map_of_full_of_faithful _⟩

end KLRW
