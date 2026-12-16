/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.CupModule
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# The functor $F_λ$

For a cup object $∪_λ$ with cup module $L_λ$ (`KLRW/CupModule.lean`), the functor
$$F_λ = \mathrm{RHom}_A(-, L_λ)$$
sends an $A$-module $M$ to the groups $\mathrm{Ext}^n_A(M, L_λ)$. Here $A$ is the full KLRW
algebra, as in LePage–Shende, not the cyclotomic quotient. On the projective module $A e_Y$ of an
object `Y`, $F_λ$ is the delta function: $S$ in degree `0` if `Y` is a cup object, and `0`
otherwise.

This file is a sketch: the definitions are complete, and the target theorems are stated with
`sorry` proofs.

## Main definitions

* `KLRW.projModule Y`: the projective $A$-module $A e_Y$ of an object `Y`.
* `KLRW.cupFunctor X n`: $F_λ$ in degree `n`, the functor $M ↦ \mathrm{Ext}^n_A(M, L)$ for the cup
  module $L$ of `X`.

## Main statements

* `KLRW.nonempty_ext_projModule_linearEquiv`,
  `KLRW.subsingleton_ext_zero_projModule_of_not_isCupObject`,
  `KLRW.subsingleton_ext_projModule_of_ne_zero`: on the projective modules, $F_λ$ is the delta
  function.
* `KLRW.exists_sum_finrank_ext_cupModuleCat_eq`: the expected final computation (the unknot): the
  total rank of $\mathrm{Ext}^*_A(L_λ, L_λ)$ is the size of the Weyl group orbit of `λ`, i.e. the
  dimension of the irreducible representation of highest weight `λ`.

## Implementation notes

* `cupFunctor` uses Mathlib's `Abelian.Ext` (through `Abelian.extFunctor`). It takes values in
  abelian groups. Over a field $S$, the Ext groups are $S$-modules: Mathlib provides the
  instance `Linear S (ModuleCat A)` for a field $S$ only.
* $F_λ$ is contravariant: `cupFunctor X n` is a functor on $(\mathrm{Mod}\,A)^{op}$.
* Both cup modules in the final computation come from the same cup object `X`.

## TODO

* The computable $F_λ$ on complexes of projectives (via `CMat_` of the KLRW category), and the
  comparison $\mathrm{Ext}^n_A(M, L_λ) ≅ H^n(F_λ P_•)$ for a projective resolution $P_•$ of $M$
  (`ProjectiveResolution.extEquivCohomologyClass`). Its naturality in $P_•$ is postponed.
* `projModule` belongs with the KLRW category; move it once modules over $A$ get a file.
* Check the hypotheses of the final computation against Webster and LePage–Shende.

## References

* B. Webster, *Knot invariants and higher representation theory*,
  [arXiv:1309.3796v3](https://arxiv.org/abs/1309.3796v3).
* E. LePage and V. Shende, *Aganagic's invariant is Khovanov homology*,
  [arXiv:2505.00327v1](https://arxiv.org/abs/2505.00327v1).
-/

@[expose] public section

namespace KLRW

open CategoryTheory

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

section Definitions

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- The projective module $A e_Y$ of the object `Y`: the left ideal of the KLRW algebra generated
by the idempotent $e_Y$. Maps out of it to a module $M$ correspond to elements of $e_Y M$. -/
noncomputable def projModule (Y : KLRWCat θ P) : ModuleCat (KLRWAlg θ P) :=
  ModuleCat.of _ (Submodule.span (KLRWAlg θ P) {idemMorph θ Y.toKLRWObject})

/-- The functor $F_λ$ in degree `n`: $M ↦ \mathrm{Ext}^n_A(M, L)$, for the cup module $L$ of the
object `X` viewed as an $A$-module. -/
noncomputable def cupFunctor (X : KLRWCat θ P) (n : ℕ) :
    (ModuleCat (KLRWAlg θ P))ᵒᵖ ⥤ AddCommGrpCat :=
  (Abelian.extFunctor n).flip.obj (cupModuleCat X)

@[simp] lemma cupFunctor_obj (X : KLRWCat θ P) (n : ℕ) (M : ModuleCat (KLRWAlg θ P)) :
    (cupFunctor X n).obj (.op M) = AddCommGrpCat.of (Abelian.Ext M (cupModuleCat X) n) :=
  rfl

/-- $F_λ$ vanishes in positive degrees on projective modules: $\mathrm{Ext}^n_A(A e_Y, M) = 0$ for
`n ≠ 0`. -/
theorem subsingleton_ext_projModule_of_ne_zero (Y : KLRWCat θ P) (M : ModuleCat (KLRWAlg θ P))
    {n : ℕ} (hn : n ≠ 0) : Subsingleton (Abelian.Ext (projModule Y) M n) := by
  sorry

end Definitions

section Field

variable [DecidableRel Γ.Adj] [LinearOrder V]
variable {S : Type*} [Field S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2}
variable {lam : DominantWeight Γ}

/-- $F_λ$ on the projective module of a cup object `Y` is $S$, in degree `0`. -/
theorem nonempty_ext_projModule_linearEquiv (hlam : IsMinuscule (lam : WeightSpan Γ ℤ))
    (hP : P.redStrands = ![lam, lam.dual]) (hu : ∀ i, IsUnit (θ.u i)) {X Y : KLRWCat θ P}
    (hX : IsCupObject lam X.toKLRWObject) (hY : IsCupObject lam Y.toKLRWObject) :
    Nonempty (Abelian.Ext (projModule Y) (cupModuleCat X) 0 ≃ₗ[S] S) := by
  sorry

/-- $F_λ$ on the projective module of an object `Y` that is not a cup object is zero, in
degree `0` (and in all degrees, by `subsingleton_ext_projModule_of_ne_zero`). -/
theorem subsingleton_ext_zero_projModule_of_not_isCupObject
    (hlam : IsMinuscule (lam : WeightSpan Γ ℤ)) (hP : P.redStrands = ![lam, lam.dual])
    (hu : ∀ i, IsUnit (θ.u i)) {X Y : KLRWCat θ P} (hX : IsCupObject lam X.toKLRWObject)
    (hY : ¬IsCupObject lam Y.toKLRWObject) :
    Subsingleton (Abelian.Ext (projModule Y) (cupModuleCat X) 0) := by
  sorry

/-- The expected final computation, $F_λ(L_λ)$ for the unknot: in finite type, the total rank of
$\mathrm{Ext}^*_A(L_λ, L_λ)$ is the size of the Weyl group orbit of `λ`, i.e. the dimension of the
irreducible representation of highest weight `λ`. The hypotheses are provisional. -/
theorem exists_sum_finrank_ext_cupModuleCat_eq (hΓ : Γ.cartanMatrix.PosDef)
    (hlam : IsMinuscule (lam : WeightSpan Γ ℤ)) (hP : P.redStrands = ![lam, lam.dual])
    (hu : ∀ i, IsUnit (θ.u i)) {X : KLRWCat θ P} (hX : IsCupObject lam X.toKLRWObject) :
    ∃ N, (∀ n ≥ N, Subsingleton (Abelian.Ext (cupModuleCat X) (cupModuleCat X) n)) ∧
      ∑ n ∈ Finset.range N, Module.finrank S (Abelian.Ext (cupModuleCat X) (cupModuleCat X) n) =
        {μ : WeightSpan Γ ℤ |
          ∃ l : List V, l.foldr (simpleReflection · ·) (lam : WeightSpan Γ ℤ) = μ}.ncard := by
  sorry

end Field

end KLRW
