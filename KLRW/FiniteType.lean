/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/
module

public import KLRW.RootLattice
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

/-!
# Graphs of finite type and their positive roots

A graph `Γ` is of finite type if its Cartan matrix $C$ is positive definite. This is the standing
assumption for everything that needs the Weyl group to be finite, such as the dual of a dominant
weight. This file bounds the number of positive roots of such a graph.

## Main definitions

* `KLRW.IsFiniteType Γ`: the class of graphs of finite type.
* `KLRW.positiveRoots Γ`: the set of positive roots, i.e. the $β ≥ 0$ in the root lattice with
  $(β, β) = β^T C β = 2$.

## Main statements

* `KLRW.IsFiniteType.isFiniteCartan`: the Cartan matrix of a graph of finite type is a finite-type
  Cartan matrix in the sense of Mathlib (`Matrix.IsFiniteCartan`).
* `KLRW.ncard_positiveRoots_lt`: a graph of finite type has fewer than $2^{|V|}$ positive roots.

## Implementation notes

* The roots are usually defined as the Weyl group translates of the simple roots. In finite type
  they are exactly the vectors of the root lattice with $(β, β) = 2$ (Kleshchev, Proposition
  5.2.2). `positiveRoots` takes this as the definition, as in Crawley-Boevey, §4, because it needs
  no Weyl group. The equivalence is not formalized, and it fails outside finite type.

## References

* W. Crawley-Boevey, *Lectures on representations of quivers*, 1992,
  <https://www.math.uni-bielefeld.de/~wcrawley/quivlecs.pdf>.
* A. Kleshchev, *Lectures on infinite dimensional Lie algebras*,
  <https://darkwing.uoregon.edu/~klesh/teaching/IDLALN1.pdf>.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-! ### Graphs of finite type -/

section IsFiniteType

/-- A graph is of *finite type* if its Cartan matrix is positive definite. For a finite graph, this
means that all its connected components are Dynkin diagrams of type A, D or E (Crawley-Boevey, §4;
not formalized). -/
class IsFiniteType (Γ : SimpleGraph V) [DecidableRel Γ.Adj] : Prop where
  posDef : Γ.cartanMatrix.PosDef

variable [Fintype V] [IsFiniteType Γ]

/-- The Cartan matrix of a graph of finite type is a finite-type Cartan matrix in the sense of
Mathlib. -/
lemma IsFiniteType.isFiniteCartan : Γ.cartanMatrix.IsFiniteCartan where
  diag i := by simp [SimpleGraph.cartanMatrix_apply]
  offDiag_nonpos i j hij := by rw [SimpleGraph.cartanMatrix_apply]; split_ifs <;> simp_all
  zero_comm i j := by rw [Γ.isSymm_cartanMatrix.apply]
  exists_posDef := ⟨fun _ => 1, by simp, by simpa using IsFiniteType.posDef⟩

/-- The Cartan matrix of a graph of finite type is nondegenerate. -/
lemma IsFiniteType.det_ne_zero : Γ.cartanMatrix.det ≠ 0 :=
  IsFiniteType.isFiniteCartan.det_pos.ne'

end IsFiniteType

/-! ### Values of the bilinear form -/

namespace BasisSpan

section Form

variable [Fintype V]

/-- If $β ≥ 0$ and the coefficient of $α_i$ in $β$ is `0`, then $⟨α_i^∨, β⟩ ≤ 0$. -/
lemma toWeight_apply_nonpos {β : RootSpan Γ ℤ} (hβ : ∀ j, 0 ≤ β j) {i : V} (hi : β i = 0) :
    β.toWeight i ≤ 0 := by
  simp only [toWeight_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonpos fun j _ => ?_
  rw [SimpleGraph.cartanMatrix_apply]
  split_ifs with h
  · simp [← h, hi]
  · simpa using hβ j
  · simp

/-- The form is even: $(β, β)$ is even for every $β$ in the root lattice. -/
lemma even_form_self (β : RootSpan Γ ℤ) : Even (β.form β) := by
  rw [← sum_smul_single β]
  refine Finset.sum_induction _ (fun γ : RootSpan Γ ℤ => Even (γ.form γ))
    (fun γ δ hγ hδ => ?_) (by simp) fun i _ => ?_
  · rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, isSymm_form.eq δ γ]
    grind
  · rw [map_smul, map_smul, LinearMap.smul_apply, form_simpleRoot_self]
    exact (even_two.mul_left _).mul_left _

variable [IsFiniteType Γ]

/-- In finite type, $(β, β) ≥ 2$ for every $β ≠ 0$ in the root lattice. -/
lemma two_le_form_self {β : RootSpan Γ ℤ} (hβ : β ≠ 0) : 2 ≤ β.form β := by
  have hpos : 0 < β.form β := by
    simpa [form_apply, pairing_apply] using
      IsFiniteType.posDef.dotProduct_mulVec_pos (DFunLike.coe_injective.ne hβ)
  obtain ⟨m, hm⟩ := even_form_self β
  omega

/-- In finite type, $(β, β) ≥ 8$ for every $β ≠ 0$ in the root lattice with even coefficients. -/
lemma eight_le_form_self {β : RootSpan Γ ℤ} (hβ : β ≠ 0) (h : ∀ i, 2 ∣ β i) :
    8 ≤ β.form β := by
  choose c hc using h
  obtain rfl : β = (2 : ℤ) • ⟨c⟩ := ext hc
  have := two_le_form_self (right_ne_zero_of_smul hβ)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  omega

end Form

end BasisSpan

/-! ### Positive roots -/

section PositiveRoots

open BasisSpan

variable [Fintype V]

variable (Γ) in
/-- The positive roots of a graph of finite type: the elements $β$ of the root lattice with
nonnegative coefficients and $(β, β) = β^T C β = 2$ (see the implementation notes). -/
def positiveRoots : Set (RootSpan Γ ℤ) :=
  {β | (∀ i, 0 ≤ β i) ∧ β.form β = 2}

/-- The simple roots are positive roots. -/
lemma simpleRoot_mem_positiveRoots (i : V) : simpleRoot Γ i ∈ positiveRoots Γ :=
  ⟨fun j => by rw [single_apply]; split_ifs <;> simp, form_simpleRoot_self i⟩

lemma ne_zero_of_mem_positiveRoots {β : RootSpan Γ ℤ} (hβ : β ∈ positiveRoots Γ) : β ≠ 0 := by
  rintro rfl
  simpa using hβ.2

/-- The sum of two positive roots is not zero. -/
lemma add_ne_zero_of_mem_positiveRoots {β γ : RootSpan Γ ℤ} (hβ : β ∈ positiveRoots Γ)
    (hγ : γ ∈ positiveRoots Γ) : β + γ ≠ 0 := fun h =>
  ne_zero_of_mem_positiveRoots hβ <| BasisSpan.ext fun i =>
    ((add_eq_zero_iff_of_nonneg (hβ.1 i) (hγ.1 i)).mp (DFunLike.congr_fun h i)).1

variable [IsFiniteType Γ]

/-- In finite type, $⟨α_i^∨, β⟩$ is at most the coefficient of $α_i$ in $β$, for every positive root
$β ≠ α_i$. In other words, $s_i β = β - ⟨α_i^∨, β⟩ α_i$ is again nonnegative. -/
lemma toWeight_apply_le_of_mem_positiveRoots {β : RootSpan Γ ℤ} (hβ : β ∈ positiveRoots Γ) {i : V}
    (hi : β ≠ simpleRoot Γ i) : β.toWeight i ≤ β i := by
  obtain h | h := (hβ.1 i).eq_or_lt
  · exact h ▸ toWeight_apply_nonpos hβ.1 h.symm
  by_contra! hlt
  have hq : (β + -β i • simpleRoot Γ i).form (β + -β i • simpleRoot Γ i) =
      β.form β - 2 * β i * β.toWeight i + 2 * β i ^ 2 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      form_simpleRoot, form_simpleRoot_right, toWeight_simpleRoot_apply_self]
    ring
  have h0 : β + -β i • (simpleRoot Γ i : RootSpan Γ ℤ) = 0 := by
    by_contra h0
    nlinarith [two_le_form_self h0, hβ.2]
  have hβi : β = β i • simpleRoot Γ i := by rwa [neg_smul, add_neg_eq_zero] at h0
  have h2 := hβ.2
  rw [hβi, map_smul, map_smul, LinearMap.smul_apply, form_simpleRoot_self, smul_eq_mul,
    smul_eq_mul] at h2
  exact hi (by rw [hβi, show β i = 1 by nlinarith, one_smul])

/-- In finite type, distinct positive roots are distinct mod 2: if $β ≡ γ$ and $β ≠ γ$, then
$(β - γ, β - γ) ≥ 8$, but $(β - γ, β - γ) = 8 - (β + γ, β + γ) < 8$. -/
lemma injOn_positiveRoots :
    Set.InjOn (fun (β : RootSpan Γ ℤ) (i : V) => (β i : ZMod 2)) (positiveRoots Γ) := by
  intro β hβ γ hγ h
  by_contra hne
  have hsub := eight_le_form_self (sub_ne_zero.mpr hne) fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub (γ i) (β i) 2).mp (congrFun h i).symm
  have hadd := two_le_form_self (add_ne_zero_of_mem_positiveRoots hβ hγ)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hβ.2, hγ.2] at hsub hadd
  omega

/-- No positive root is zero mod 2. -/
lemma mapsTo_positiveRoots :
    Set.MapsTo (fun (β : RootSpan Γ ℤ) (i : V) => (β i : ZMod 2)) (positiveRoots Γ) {0}ᶜ := by
  intro β hβ h
  have := eight_le_form_self (ne_zero_of_mem_positiveRoots hβ) fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (β i) 2).mp (congrFun h i)
  rw [hβ.2] at this
  omega

/-- A graph of finite type has finitely many positive roots. -/
lemma finite_positiveRoots : (positiveRoots Γ).Finite :=
  .of_injOn mapsTo_positiveRoots injOn_positiveRoots (Set.toFinite _)

/-- A graph of finite type has fewer than $2^{|V|}$ positive roots: they are distinct and nonzero
mod 2. -/
theorem ncard_positiveRoots_lt : (positiveRoots Γ).ncard < 2 ^ Fintype.card V := by
  refine (Set.ncard_le_ncard_of_injOn _ mapsTo_positiveRoots injOn_positiveRoots).trans_lt ?_
  simp

end PositiveRoots

end KLRW
