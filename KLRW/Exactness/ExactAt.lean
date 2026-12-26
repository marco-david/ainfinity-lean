/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.KoszulComparison
public import KLRW.KLRWCategory
public import KLRW.ViolatedIdempotents

/-! # Exactness of the complex of morphisms from one object

Let `T` be an `IdempotentSumComplex` in the KLRW category. The projective resolution of
`KLRW/Exactness/DegreeZero.lean` needs, for every object `Y`, that the complex of morphisms from
`Y` into `T` is exact in positive degrees, and also in degree `0` if `Y` is violated. This file
names this condition, and the witnesses for it that a certificate gives.

## Main definitions

* `KLRW.IsExactAt`: the condition at one object.
* `KLRW.HasExactnessWitness`: a contracting homotopy, or a comparison with a Koszul complex.

## Main statements

* `KLRW.HasExactnessWitness.isExactAt`: a witness shows the condition.
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {T : IdempotentSumComplex (KLRWCat θ P)}

variable (T) in
/-- The complex of the morphisms from the object `Y` into `T` is exact in positive degrees, and
also in degree `0` if `Y` is violated. Exactness is stated for the families in the image of the
idempotent (`IdempotentSumComplex.IsExactInDegree`). These are the hypotheses on exactness of
`leftProjectiveResolutionOfViolated`, at one object. -/
def IsExactAt (Y : KLRWObject P) : Prop :=
  (∀ n : ℕ, T.IsExactInDegree S (KLRWCat.of θ Y) (n + 1)) ∧
    (IsViolated Y → T.IsExactInDegree S (KLRWCat.of θ Y) 0)

/-- A contracting homotopy of the complex of morphisms from `Y` shows exactness at `Y`. -/
theorem IsExactAt.of_hasContractingHomotopy {Y : KLRWObject P}
    (h : T.HasContractingHomotopy S (KLRWCat.of θ Y)) : IsExactAt T Y :=
  ⟨fun n => h.isExactInDegree (n + 1), fun _ => h.isExactInDegree 0⟩

/-- A comparison with a Koszul complex of the complex of morphisms from an object `Y` that is
not violated shows exactness at `Y`. -/
theorem IsExactAt.of_hasKoszulComparison {σ : Type*} [LinearOrder σ] [Fintype σ]
    {Y : KLRWObject P} (hY : ¬IsViolated Y)
    (h : T.HasKoszulComparison S (KLRWCat.of θ Y) σ) : IsExactAt T Y :=
  ⟨h.isExactInDegree_succ, fun hv => absurd hv hY⟩

variable (T) in
/-- A witness of exactness at the object `Y`: the complex of morphisms from `Y` into `T` has a
contracting homotopy, or `Y` is not violated and it has a comparison with the Koszul complex of
the black dots of `Y`. A witness shows exactness at `Y`. Unlike exactness, it has a base change
along a homomorphism of the rings of coefficients
(`KLRW/Certificate/ResolutionBaseChange.lean`). -/
def HasExactnessWitness (Y : KLRWObject P) : Prop :=
  T.HasContractingHomotopy S (KLRWCat.of θ Y) ∨ ¬IsViolated Y ∧
    T.HasKoszulComparison S (KLRWCat.of θ Y)
      {p : Fin P.numStrands // (Y.strandSeq p).color = .black}

/-- A witness of exactness at `Y` shows exactness at `Y`. -/
theorem HasExactnessWitness.isExactAt {Y : KLRWObject P} (h : HasExactnessWitness T Y) :
    IsExactAt T Y :=
  h.elim .of_hasContractingHomotopy fun hc => .of_hasKoszulComparison hc.1 hc.2

end KLRW
