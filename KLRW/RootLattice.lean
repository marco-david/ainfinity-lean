/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide, Lillian Liu
-/
module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Root and weight lattices

Coordinate vectors for the root lattice and the weight lattice of the simply-laced Kac–Moody
algebra whose Dynkin diagram is `Γ`, written in the basis of simple roots $α_i$ or of
fundamental weights $ω_i$.

## Main definitions

* `SimpleGraph.cartanMatrix`: the Cartan matrix $2I - A$ of a simply-laced graph.
* `KLRW.RootSpan`, `KLRW.WeightSpan`, `KLRW.DominantWeight`: the root lattice, the weight
  lattice and the dominant integral weights.
* `KLRW.simpleRoot Γ i`, `KLRW.fundamentalWeight Γ i`: the simple root $α_i$ and the
  fundamental weight $ω_i$, i.e. `single i 1` in the root and in the weight lattice.
* `KLRW.BasisSpan.toInt`: the coercion from natural to integer coefficients, e.g. from dominant
  weights to weights.
* `KLRW.BasisSpan.toDominant`: a weight with nonnegative Dynkin labels as a dominant weight.
* `KLRW.BasisSpan.lapply i`: the `i`-th coefficient as a linear map; on weights, the pairing with
  the simple coroot $α_i^∨$.
* `KLRW.BasisSpan.toWeight`: the linear map sending an element $β$ of the root lattice to its
  Dynkin labels $Cβ$.
* `KLRW.BasisSpan.pairing`: the pairing $⟨β^∨, μ⟩ = ∑_i β_i μ_i$ of the root lattice with the weight
  lattice, as a bilinear map.
* `KLRW.BasisSpan.form`: the symmetric bilinear form $(β, γ) = β^T C γ$ on the root lattice.
* `KLRW.BasisSpan.height`: the height of an element of the root lattice, i.e. the sum of its
  coefficients.
* `KLRW.wordContent Γ w`: the content $α_{i_1} + ⋯ + α_{i_n}$ of a word `[i₁, …, iₙ]`.
* `KLRW.BasisSpan.lowerAlong μ w`: the weight $μ - α_{i_1} - ⋯ - α_{i_n}$.

## Main statements

* `KLRW.BasisSpan.toMatrix_toWeight`: in the bases of simple roots and of fundamental weights, the
  matrix of `toWeight` is the Cartan matrix.
* `KLRW.BasisSpan.toWeight_simpleRoot`: $α_i = 2ω_i - ∑_{j ∼ i} ω_j$.

## Notation

We use the standard notation $α_i$ and $ω_i$ for the simple roots and the fundamental
weights, and $C$ for the Cartan matrix. In the terms of Lusztig (see References):
* `V` is the index set $I$, and `Γ` is the graph of a simply laced Cartan datum $(I, ⋅)$
  (§2.1.3, §14.1.3); `Γ.cartanMatrix i j` is $i ⋅ j$.
* If $I$ is finite, then `RootSpan Γ ℤ` is $ℤ[I]$ and `RootSpan Γ ℕ` is $ℕ[I]$ (§1.2.1);
  `simpleRoot Γ i` is $i$.
* `WeightSpan Γ ℤ` is $X = \mathrm{Hom}(ℤ[I], ℤ)$ of the simply connected
  root datum (§2.2.2): for a weight `x : WeightSpan Γ ℤ`, the coefficient `x i` is
  $⟨i, x⟩$, `fundamentalWeight Γ i` is the dual basis vector, and `DominantWeight Γ` is
  $X^+$ (§3.5.5).
* `toWeight` is the map $ℤ[I] → X$ induced by $i ↦ i'$ (§2.2.1).

## Implementation notes

* `BasisSpan k Γ R` is a structure wrapping a function `V → R`: the coefficients in a basis indexed
  by the vertices of `Γ`. Its parameters `k` and `Γ` are tags that no field uses. `k` records the
  basis, so that coordinates in the basis of simple roots and in that of fundamental weights
  cannot be confused; they are compared through `toWeight`. `Γ` keeps vectors for different
  graphs on `V` apart, and lets `toWeight` infer the graph from its argument.
* The `i`-th coefficient of `x` is written `x i`, and the additive and module structures are
  transferred from `V → R` along `BasisSpan.equiv`.
* Operations defined only on roots or only on weights, such as `toWeight` and `lowerAlong`, live
  in the namespace `BasisSpan` rather than `RootSpan` or `WeightSpan`. Dot notation finds
  `BasisSpan.f` for a term of type `WeightSpan Γ ℤ`, but it does not find `WeightSpan.f` for a
  term of type `BasisSpan .weight Γ ℤ`, the type of e.g. `x.map f` and `↑x`.
* For infinite `V`, `RootSpan Γ R` contains all functions `V → R`, not only the finitely
  supported ones, so `RootSpan Γ ℤ` and `RootSpan Γ ℕ` are larger than $ℤ[I]$ and $ℕ[I]$
  (Lusztig's $I$ is finite). The declarations that need `V` to be finite, such as `basis`,
  `sum_smul_single` and `toWeight`, assume it.
* A weight is recorded by its Dynkin labels, i.e. its coordinates in the basis of fundamental
  weights. This is faithful when $\det C ≠ 0$, which includes all types A, D and E. When
  $\det C = 0$, as for the affine types, it is not: different weights of the Kac–Moody algebra
  can have the same labels, and `toWeight` sends some nonzero elements of the root lattice to
  $0$, e.g. the null root $δ = 2α_{\mathrm{centre}} + ∑ α_{\mathrm{leaf}}$ of
  $\tilde D_4$.
* $C$ is symmetric (`SimpleGraph.isSymm_cartanMatrix`), so the conventions
  $a_{ij} = ⟨α_i^∨, α_j⟩$ and its transpose (used by Mathlib) give the
  same `toWeight`.
* `BasisSpan.basis` is noncomputable, like every Mathlib basis. It is meant for statements and
  proofs; computations should use `single`, `simpleRoot` and `fundamentalWeight`. `coe_basis`
  identifies the basis vectors with them.

## TODO
* Orderings on `RootSpan` and `WeightSpan`. Retroactively simplify where appropriate, as in
 `toDominant`
* Compatibility with mathlib's ADE Cartans
* Consider upstreaming to Mathlib

## References

* G. Lusztig, *Introduction to quantum groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §§1.1–1.2, 2.1–2.2, 3.5 and 14.1.
-/

@[expose] public section

namespace KLRW

/-- Which basis a coordinate vector is written in. -/
inductive RootOrWeight
  /-- The simple roots $α_i$. -/
  | root
  /-- The fundamental weights $ω_i$. -/
  | weight

variable {V : Type*}

/-! ### The Cartan matrix -/

section CartanMatrix

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Cartan matrix $2I - A$ of a simply-laced graph. -/
def _root_.SimpleGraph.cartanMatrix : Matrix V V ℤ :=
  2 - G.adjMatrix ℤ

/-- The entries of the Cartan matrix: `2` on the diagonal, `-1` between adjacent vertices and `0`
between distinct non-adjacent vertices. -/
lemma _root_.SimpleGraph.cartanMatrix_apply (i j : V) :
    G.cartanMatrix i j = if i = j then 2 else if G.Adj i j then -1 else 0 := by
  by_cases h : i = j <;> by_cases hA : G.Adj i j <;>
    simp_all [SimpleGraph.cartanMatrix, Matrix.ofNat_apply]

/-- The Cartan matrix of a simply-laced graph is symmetric. -/
lemma _root_.SimpleGraph.isSymm_cartanMatrix : G.cartanMatrix.IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp only [G.cartanMatrix_apply, eq_comm, G.adj_comm]

end CartanMatrix

/-! ### Coordinate vectors -/

/-- Coordinate vectors for `Γ` in the basis selected by `k`. -/
structure BasisSpan (k : RootOrWeight) (Γ : SimpleGraph V) (R : Type*) where
  /-- The coefficient of the `i`-th basis vector. -/
  coeff : V → R

/-- `RootSpan Γ ℤ` is the root lattice; `RootSpan Γ ℕ` consists of the $ℕ$-sums of simple
roots. -/
abbrev RootSpan (Γ : SimpleGraph V) (R : Type*) := BasisSpan .root Γ R
/-- `WeightSpan Γ ℤ` is the weight lattice, recorded by Dynkin labels (see the module docstring
when the Cartan matrix is singular); `WeightSpan Γ ℕ` consists of the dominant weights. -/
abbrev WeightSpan (Γ : SimpleGraph V) (R : Type*) := BasisSpan .weight Γ R
/-- Dominant integral weights of `Γ`. -/
abbrev DominantWeight (Γ : SimpleGraph V) := WeightSpan Γ ℕ

namespace BasisSpan
variable {k : RootOrWeight} {Γ : SimpleGraph V} {R : Type*}

/-- A coordinate vector coerces to the function sending `i` to its `i`-th coefficient. -/
instance : FunLike (BasisSpan k Γ R) V R where
  coe := coeff
  coe_injective := fun ⟨_⟩ ⟨_⟩ h => congrArg mk h

@[ext] lemma ext {x y : BasisSpan k Γ R} (h : ∀ i, x i = y i) : x = y :=
  DFunLike.ext _ _ h

@[simp] lemma coeff_eq_coe (x : BasisSpan k Γ R) : x.coeff = ⇑x := rfl
@[simp] lemma coe_mk (f : V → R) : ⇑(mk f : BasisSpan k Γ R) = f := rfl

/-- The bijection between coordinate vectors and their coefficient functions `V → R`, which
forgets the basis. The additive and module structures of `BasisSpan k Γ R` are transferred from
`V → R` along it. -/
protected def equiv : BasisSpan k Γ R ≃ (V → R) := ⟨coeff, mk, fun _ => rfl, fun _ => rfl⟩

instance [AddCommMonoid R] : AddCommMonoid (BasisSpan k Γ R) := Equiv.addCommMonoid BasisSpan.equiv
instance [AddCommGroup R] : AddCommGroup (BasisSpan k Γ R) := Equiv.addCommGroup BasisSpan.equiv

/-- `BasisSpan.equiv` as an additive equivalence.

It is an `abbrev` so that, for `R = ℕ` and `R = ℤ`, the module structure transferred along it
agrees with the multiples coming from the additive structure. With a plain `def` it does not. -/
protected abbrev addEquiv [AddCommMonoid R] : BasisSpan k Γ R ≃+ (V → R) :=
  { BasisSpan.equiv with map_add' := fun _ _ => rfl }

/-- Coordinate vectors with coefficients in a semiring `R` form an `R`-module. -/
instance [Semiring R] : Module R (BasisSpan k Γ R) := AddEquiv.module R BasisSpan.addEquiv

/-- `BasisSpan.equiv` as an `R`-linear equivalence. -/
protected def linearEquiv [Semiring R] : BasisSpan k Γ R ≃ₗ[R] (V → R) :=
  { BasisSpan.addEquiv with map_smul' := fun _ _ => rfl }

/-- The `i`-th coefficient, as a linear map. On weights it is the Dynkin label
$μ ↦ ⟨α_i^∨, μ⟩$, i.e. the pairing with the simple coroot $α_i^∨$. -/
def lapply [Semiring R] (i : V) : BasisSpan k Γ R →ₗ[R] R :=
  (LinearMap.proj i).comp BasisSpan.linearEquiv.toLinearMap

@[simp] lemma lapply_apply [Semiring R] (i : V) (x : BasisSpan k Γ R) : lapply i x = x i :=
  rfl

instance [Fintype V] [DecidableEq R] : DecidableEq (BasisSpan k Γ R) :=
  BasisSpan.equiv.injective.decidableEq

/-! ### Coefficients of sums, differences and multiples

Each fact comes in two forms: `coe_add` for the coercion on its own, as in
`Γ.cartanMatrix.mulVec ⇑(x + y)`, and `add_apply` for a single coefficient. Only the `coe_*`
forms are simp lemmas; simp derives the `*_apply` forms from them. -/

section Arithmetic

variable [AddCommMonoid R]

@[simp, norm_cast] lemma coe_zero : ⇑(0 : BasisSpan k Γ R) = 0 := rfl
lemma zero_apply (i : V) : (0 : BasisSpan k Γ R) i = 0 := rfl

@[simp, norm_cast] lemma coe_add (x y : BasisSpan k Γ R) : ⇑(x + y) = ⇑x + ⇑y := rfl
lemma add_apply (x y : BasisSpan k Γ R) (i : V) : (x + y) i = x i + y i := rfl

@[simp, norm_cast] lemma coe_nsmul (n : ℕ) (x : BasisSpan k Γ R) : ⇑(n • x) = n • ⇑x := rfl
lemma nsmul_apply (n : ℕ) (x : BasisSpan k Γ R) (i : V) : (n • x) i = n • x i := rfl

@[simp, norm_cast] lemma coe_sum {ι : Type*} (s : Finset ι) (f : ι → BasisSpan k Γ R) :
    ⇑(∑ j ∈ s, f j) = ∑ j ∈ s, ⇑(f j) :=
  map_sum BasisSpan.addEquiv f s

lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → BasisSpan k Γ R) (i : V) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  (congrFun (coe_sum s f) i).trans (Finset.sum_apply i s _)

end Arithmetic

section ArithmeticGroup

variable [AddCommGroup R]

@[simp, norm_cast] lemma coe_neg (x : BasisSpan k Γ R) : ⇑(-x) = -⇑x := rfl
lemma neg_apply (x : BasisSpan k Γ R) (i : V) : (-x) i = -x i := rfl

@[simp, norm_cast] lemma coe_sub (x y : BasisSpan k Γ R) : ⇑(x - y) = ⇑x - ⇑y := rfl
lemma sub_apply (x y : BasisSpan k Γ R) (i : V) : (x - y) i = x i - y i := rfl

@[simp, norm_cast] lemma coe_zsmul (n : ℤ) (x : BasisSpan k Γ R) : ⇑(n • x) = n • ⇑x := rfl
lemma zsmul_apply (n : ℤ) (x : BasisSpan k Γ R) (i : V) : (n • x) i = n • x i := rfl

end ArithmeticGroup

section ArithmeticModule

variable [Semiring R]

@[simp, norm_cast] lemma coe_smul (r : R) (x : BasisSpan k Γ R) : ⇑(r • x) = r • ⇑x := rfl
lemma smul_apply (r : R) (x : BasisSpan k Γ R) (i : V) : (r • x) i = r • x i := rfl

end ArithmeticModule

/-! ### Changing the coefficients -/

section Map

variable {S T : Type*}

/-- Apply `f` to every coefficient, keeping the basis. For instance `x.map (↑)` is `toInt x`, which
views an $ℕ$-sum of simple roots (resp. a dominant weight) `x` as an element of the root lattice
(resp. the weight lattice). -/
def map (f : R → S) (x : BasisSpan k Γ R) : BasisSpan k Γ S := ⟨fun i => f (x i)⟩

@[simp] lemma coe_map (f : R → S) (x : BasisSpan k Γ R) : ⇑(x.map f) = f ∘ ⇑x := rfl
lemma map_apply (f : R → S) (x : BasisSpan k Γ R) (i : V) : x.map f i = f (x i) := rfl

@[simp] lemma map_id (x : BasisSpan k Γ R) : x.map id = x := rfl

@[simp] lemma map_map (f : R → S) (g : S → T) (x : BasisSpan k Γ R) :
    (x.map f).map g = x.map (g ∘ f) := rfl

/-- Applying an injective map to the coefficients is injective. For instance `map (↑)` embeds the
$ℕ$-sums of simple roots into the root lattice and the dominant weights into the weight lattice
(`toInt_injective`). -/
lemma map_injective {f : R → S} (hf : Function.Injective f) :
    Function.Injective (map f : BasisSpan k Γ R → BasisSpan k Γ S) :=
  fun _ _ h => ext fun i => hf (DFunLike.congr_fun h i)

/-- Applying an additive map `f` to the coefficients, as an additive map. -/
def mapAddMonoidHom [AddCommMonoid R] [AddCommMonoid S] (f : R →+ S) :
    BasisSpan k Γ R →+ BasisSpan k Γ S where
  toFun := map f
  map_zero' := ext fun _ => f.map_zero
  map_add' _ _ := ext fun _ => f.map_add _ _

@[simp] lemma mapAddMonoidHom_apply [AddCommMonoid R] [AddCommMonoid S] (f : R →+ S)
    (x : BasisSpan k Γ R) : mapAddMonoidHom f x = x.map f :=
  rfl

end Map

/-! ### From natural to integer coefficients -/

section ToInt

/-- A vector with natural coefficients as one with integer coefficients: an $ℕ$-sum of simple
roots as an element of the root lattice, or a dominant weight as a weight. It is the coercion
`↑x`. -/
@[coe] def toInt (x : BasisSpan k Γ ℕ) : BasisSpan k Γ ℤ :=
  x.map (↑)

instance : Coe (BasisSpan k Γ ℕ) (BasisSpan k Γ ℤ) :=
  ⟨toInt⟩

@[simp, norm_cast] lemma coe_toInt (x : BasisSpan k Γ ℕ) :
    ⇑(x : BasisSpan k Γ ℤ) = ((↑) : ℕ → ℤ) ∘ ⇑x :=
  rfl

lemma toInt_apply (x : BasisSpan k Γ ℕ) (i : V) : (x : BasisSpan k Γ ℤ) i = x i :=
  rfl

@[simp, norm_cast] lemma toInt_zero : ((0 : BasisSpan k Γ ℕ) : BasisSpan k Γ ℤ) = 0 :=
  map_zero (mapAddMonoidHom (Nat.castAddMonoidHom ℤ))

@[simp, norm_cast] lemma toInt_add (x y : BasisSpan k Γ ℕ) :
    ((x + y : BasisSpan k Γ ℕ) : BasisSpan k Γ ℤ) = x + y :=
  map_add (mapAddMonoidHom (Nat.castAddMonoidHom ℤ)) x y

@[simp, norm_cast] lemma toInt_sum {ι : Type*} (s : Finset ι) (f : ι → BasisSpan k Γ ℕ) :
    ((∑ j ∈ s, f j : BasisSpan k Γ ℕ) : BasisSpan k Γ ℤ) = ∑ j ∈ s, (f j : BasisSpan k Γ ℤ) :=
  map_sum (mapAddMonoidHom (Nat.castAddMonoidHom ℤ)) f s

lemma toInt_injective : Function.Injective (toInt : BasisSpan k Γ ℕ → BasisSpan k Γ ℤ) :=
  map_injective Nat.cast_injective

@[simp, norm_cast] lemma toInt_inj {x y : BasisSpan k Γ ℕ} :
    (x : BasisSpan k Γ ℤ) = y ↔ x = y :=
  toInt_injective.eq_iff

/-- A weight with nonnegative Dynkin labels as a dominant weight. The hypothesis ensures that
`Int.toNat` does not change any label (`toInt_toDominant`). -/
def toDominant (μ : WeightSpan Γ ℤ) (_h : ∀ i, 0 ≤ μ i) : DominantWeight Γ :=
  μ.map Int.toNat

@[simp] lemma toInt_toDominant (μ : WeightSpan Γ ℤ) (h : ∀ i, 0 ≤ μ i) :
    (μ.toDominant h : WeightSpan Γ ℤ) = μ :=
  ext fun i => Int.toNat_of_nonneg (h i)

end ToInt

/-! ### Basis vectors -/

section Single

variable [DecidableEq V] [Zero R]

/-- The vector with coefficient `r` at `i` and `0` elsewhere. For `r = 1` it is the simple root
$α_i$ (`simpleRoot`) or the fundamental weight $ω_i$ (`fundamentalWeight`). -/
def single (i : V) (r : R) : BasisSpan k Γ R := ⟨Pi.single i r⟩

@[simp] lemma coe_single (i : V) (r : R) : ⇑(single i r : BasisSpan k Γ R) = Pi.single i r := rfl
lemma single_apply (i : V) (r : R) (j : V) :
    (single i r : BasisSpan k Γ R) j = if j = i then r else 0 := Pi.single_apply i r j

/-- For `r ≠ 0`, distinct indices `i` give distinct vectors `single i r`. -/
lemma single_left_injective {r : R} (hr : r ≠ 0) :
    Function.Injective fun i => (single i r : BasisSpan k Γ R) :=
  fun i j h => by simpa [single_apply, eq_comm, hr] using DFunLike.congr_fun h i

@[simp, norm_cast] lemma toInt_single (i : V) (r : ℕ) :
    ((single i r : BasisSpan k Γ ℕ) : BasisSpan k Γ ℤ) = single i (r : ℤ) := by
  ext j
  simp [toInt_apply, single_apply]

end Single

/-! ### The basis of simple roots or fundamental weights -/

section Basis

variable [Finite V] [Semiring R]

variable (k Γ R) in
/-- The basis of `BasisSpan k Γ R` formed by the vectors `single i 1`: the simple roots for
`k = .root` and the fundamental weights for `k = .weight`. Over `ℕ` these are bases of the
$ℕ$-sums of simple roots and of the dominant weights. Like every Mathlib basis it is
noncomputable (see the module docstring); `coe_basis` identifies its vectors with the computable
`single i 1`. -/
noncomputable def basis : Module.Basis V R (BasisSpan k Γ R) :=
  .ofEquivFun BasisSpan.linearEquiv

@[simp] lemma basis_repr_apply (x : BasisSpan k Γ R) (i : V) : (basis k Γ R).repr x i = x i :=
  rfl

/-- The basis vectors of `basis k Γ R` are the vectors `single i 1`. -/
@[simp] lemma coe_basis [DecidableEq V] : ⇑(basis k Γ R) = fun i => single i 1 :=
  Module.Basis.coe_ofEquivFun _

omit [Finite V] in
/-- Every vector is the sum of its coefficients times the basis vectors, e.g.
$β = ∑_i β_i α_i$. -/
lemma sum_smul_single [Fintype V] [DecidableEq V] (x : BasisSpan k Γ R) :
    ∑ i, x i • single i 1 = x := by
  simpa using (basis k Γ R).sum_repr x

end Basis

end BasisSpan

/-! ### Simple roots and fundamental weights -/

/-- The simple root $α_i$: the vector with coefficient `1` at `i` and `0` elsewhere, in the root
lattice (over `ℤ`) or among the $ℕ$-sums of simple roots (over `ℕ`). -/
abbrev simpleRoot (Γ : SimpleGraph V) {R : Type*} [DecidableEq V] [Zero R] [One R] (i : V) :
    RootSpan Γ R :=
  BasisSpan.single i 1

/-- The fundamental weight $ω_i$: the weight with Dynkin labels `1` at `i` and `0`
elsewhere. Over `ℕ` it is a dominant weight. -/
abbrev fundamentalWeight (Γ : SimpleGraph V) {R : Type*} [DecidableEq V] [Zero R] [One R]
    (i : V) : WeightSpan Γ R :=
  BasisSpan.single i 1

/-! ### From roots to weights -/

namespace BasisSpan

section ToWeight

variable {Γ : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]

/-- The Dynkin labels of an element $β$ of the root lattice, i.e. $β$ in the basis of
fundamental weights: $β ↦ Cβ$, where $C$ is the Cartan matrix of `Γ`. -/
def toWeight : RootSpan Γ ℤ →ₗ[ℤ] WeightSpan Γ ℤ where
  toFun β := ⟨Γ.cartanMatrix.mulVec β⟩
  map_add' _ _ := congrArg mk (Matrix.mulVec_add _ _ _)
  map_smul' _ _ := congrArg mk (Matrix.mulVec_smul _ _ _)

@[simp] lemma coe_toWeight (β : RootSpan Γ ℤ) :
    ⇑β.toWeight = Γ.cartanMatrix.mulVec ⇑β := rfl

lemma toWeight_apply (β : RootSpan Γ ℤ) (i : V) :
    β.toWeight i = Γ.cartanMatrix.mulVec (⇑β) i := rfl

/-- The Dynkin labels of the simple root $α_i$ are the `i`-th column of the Cartan matrix. -/
lemma coe_toWeight_simpleRoot (i : V) :
    ⇑(simpleRoot Γ i).toWeight = Γ.cartanMatrix.col i :=
  Matrix.mulVec_single_one _ _

/-- The Dynkin labels of the simple root $α_i$: $⟨α_j^∨, α_i⟩$ is `2` for `j = i`, `-1` for `j`
adjacent to `i` and `0` otherwise. -/
lemma toWeight_simpleRoot_apply (i j : V) :
    (simpleRoot Γ i).toWeight j = if j = i then 2 else if Γ.Adj j i then -1 else 0 := by
  rw [← SimpleGraph.cartanMatrix_apply]
  exact congrFun (coe_toWeight_simpleRoot i) j

/-- The `i`-th Dynkin label of the simple root $α_i$ is $⟨α_i^∨, α_i⟩ = 2$. -/
lemma toWeight_simpleRoot_apply_self (i : V) : (simpleRoot Γ i).toWeight i = 2 := by
  rw [toWeight_simpleRoot_apply, ite_eq_left rfl]

/-- The Dynkin label of the simple root $α_i$ at a vertex `j` adjacent to `i` in the complement
graph `Γᶜ`, i.e. with `j ≠ i` and `j` not adjacent to `i` in `Γ`, is `0`. These are the `j` whose
simple reflection $s_j$ commutes with $s_i$. -/
lemma toWeight_simpleRoot_apply_of_compl_adj {i j : V} (h : Γᶜ.Adj i j) :
    (simpleRoot Γ i).toWeight j = 0 := by
  obtain ⟨hij, hadj⟩ := (Γ.compl_adj i j).mp h
  rw [toWeight_simpleRoot_apply, ite_eq_right hij.symm, ite_eq_right fun h => hadj h.symm]

/-- The simple root $α_i$ in terms of the fundamental weights:
$α_i = 2ω_i - ∑_{j ∼ i} ω_j$. In particular $α_i$ is not dominant as soon
as `i` has a neighbour. -/
lemma toWeight_simpleRoot (i : V) :
    (simpleRoot Γ i).toWeight =
      2 • fundamentalWeight Γ i - ∑ j ∈ Γ.neighborFinset i, fundamentalWeight Γ j := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp [SimpleGraph.cartanMatrix_apply, Matrix.col]
  · by_cases hA : Γ.Adj i j <;>
      simp [SimpleGraph.cartanMatrix_apply, Matrix.col, h, hA, Γ.adj_comm]

/-- In the bases of simple roots and of fundamental weights, the matrix of `toWeight` is the
Cartan matrix. -/
lemma toMatrix_toWeight :
    LinearMap.toMatrix (basis .root Γ ℤ) (basis .weight Γ ℤ) toWeight = Γ.cartanMatrix := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  simp [Matrix.col]

/-- If the Cartan matrix is nondegenerate, an element of the root lattice is determined by its
Dynkin labels: `toWeight` is injective. -/
lemma toWeight_injective (hΓ : Γ.cartanMatrix.det ≠ 0) :
    Function.Injective (toWeight (Γ := Γ)) :=
  (injective_iff_map_eq_zero _).mpr fun β hβ => DFunLike.coe_injective <|
    Matrix.eq_zero_of_mulVec_eq_zero hΓ (by simpa using congrArg (⇑) hβ)

end ToWeight

/-! ### The pairing and the bilinear form -/

section Pairing

variable {Γ : SimpleGraph V} [Fintype V]

/-- The pairing $⟨β^∨, μ⟩ = ∑_i β_i μ_i$ of the root lattice with the weight lattice, as a bilinear
map. For $β = α_i$ it is the `i`-th Dynkin label of `μ` (`pairing_simpleRoot`). -/
def pairing : RootSpan Γ ℤ →ₗ[ℤ] WeightSpan Γ ℤ →ₗ[ℤ] ℤ :=
  (dotProductBilin ℤ ℤ).compl₁₂ BasisSpan.linearEquiv.toLinearMap BasisSpan.linearEquiv.toLinearMap

lemma pairing_apply (β : RootSpan Γ ℤ) (μ : WeightSpan Γ ℤ) : β.pairing μ = ⇑β ⬝ᵥ ⇑μ := rfl

variable [DecidableEq V]

/-- $⟨α_i^∨, μ⟩$ is the `i`-th Dynkin label of `μ`. -/
@[simp] lemma pairing_simpleRoot (i : V) (μ : WeightSpan Γ ℤ) :
    pairing (simpleRoot Γ i) μ = μ i := by
  simp [pairing_apply]

variable [DecidableRel Γ.Adj]

/-- The bilinear form $(β, γ) = ⟨β^∨, γ⟩ = β^T C γ$ on the root lattice. -/
def form : LinearMap.BilinForm ℤ (RootSpan Γ ℤ) :=
  pairing.compl₂ toWeight

lemma form_apply (β γ : RootSpan Γ ℤ) : β.form γ = β.pairing γ.toWeight := rfl

/-- The form $(β, γ) = β^T C γ$ is symmetric, because the Cartan matrix is. -/
lemma isSymm_form : (form (Γ := Γ)).IsSymm := ⟨fun β γ => by
  rw [form_apply, form_apply, pairing_apply, pairing_apply, coe_toWeight, coe_toWeight,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Γ.isSymm_cartanMatrix, dotProduct_comm]⟩

/-- $(α_i, β) = ⟨α_i^∨, β⟩$ is the `i`-th Dynkin label of $β$. -/
lemma form_simpleRoot (i : V) (β : RootSpan Γ ℤ) : form (simpleRoot Γ i) β = β.toWeight i :=
  pairing_simpleRoot i _

/-- $(β, α_i) = ⟨α_i^∨, β⟩$ is the `i`-th Dynkin label of $β$. -/
lemma form_simpleRoot_right (i : V) (β : RootSpan Γ ℤ) :
    β.form (simpleRoot Γ i) = β.toWeight i := by
  rw [isSymm_form.eq, form_simpleRoot]

/-- $(α_i, α_i) = 2$. -/
lemma form_simpleRoot_self (i : V) : form (simpleRoot Γ i) (simpleRoot Γ i) = 2 := by
  rw [form_simpleRoot, toWeight_simpleRoot_apply_self]

end Pairing

/-! ### Height -/

section Height

variable {Γ : SimpleGraph V} {R : Type*} [Fintype V] [AddCommMonoid R]

/-- The height of an element of the root lattice, as an additive map: the sum of its coefficients
in the basis of simple roots. -/
def height : RootSpan Γ R →+ R where
  toFun x := ∑ i, x i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- The height of `single i r` is `r`; in particular the height of `αᵢ` is `1`. -/
@[simp] lemma height_single [DecidableEq V] (i : V) (r : R) :
    (single i r : RootSpan Γ R).height = r := by
  simp [height]

end Height

end BasisSpan

/-! ### The content of a word -/

section WordContent

variable [DecidableEq V] {Γ : SimpleGraph V} {R : Type*} [AddCommMonoid R] [One R]

variable (Γ) in
/-- The content $α_{i_1} + ⋯ + α_{i_n}$ of a word `[i₁, …, iₙ]` of vertices of `Γ`: the sum of the
simple roots of its letters. For black strands labeled `i₁, …, iₙ`, it is their content in
$ℕ[I]$. -/
def wordContent (w : List V) : RootSpan Γ R :=
  (w.map (simpleRoot Γ ·)).sum

@[simp] lemma wordContent_nil : wordContent Γ ([] : List V) = (0 : RootSpan Γ R) :=
  rfl

@[simp] lemma wordContent_cons (i : V) (w : List V) :
    (wordContent Γ (i :: w) : RootSpan Γ R) = simpleRoot Γ i + wordContent Γ w := by
  simp [wordContent]

@[simp] lemma wordContent_append (w₁ w₂ : List V) :
    (wordContent Γ (w₁ ++ w₂) : RootSpan Γ R) = wordContent Γ w₁ + wordContent Γ w₂ := by
  simp [wordContent]

/-- The content of the word `[i, …, i]` of length `n` is $n α_i$. -/
@[simp] lemma wordContent_replicate (n : ℕ) (i : V) :
    (wordContent Γ (List.replicate n i) : RootSpan Γ R) = n • simpleRoot Γ i := by
  simp [wordContent]

/-- Permuting the letters of a word does not change its content. -/
lemma _root_.List.Perm.wordContent_eq {w₁ w₂ : List V} (h : w₁.Perm w₂) :
    (wordContent Γ w₁ : RootSpan Γ R) = wordContent Γ w₂ :=
  (h.map _).sum_eq

/-- The coefficient of $α_i$ in the content of a word is the number of times `i` occurs in it. -/
lemma wordContent_apply {S : Type*} [AddCommMonoidWithOne S] (w : List V) (i : V) :
    (wordContent Γ w : RootSpan Γ S) i = w.count i := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [wordContent_cons, BasisSpan.add_apply, ih, BasisSpan.single_apply, List.count_cons]
    rcases eq_or_ne i j with rfl | h
    · simp [add_comm]
    · simp [h, h.symm]

/-- Two words have the same content iff they are permutations of each other. -/
lemma wordContent_eq_iff_perm {S : Type*} [AddCommMonoidWithOne S] [CharZero S]
    {w₁ w₂ : List V} :
    (wordContent Γ w₁ : RootSpan Γ S) = wordContent Γ w₂ ↔ w₁.Perm w₂ := by
  simp [DFunLike.ext_iff, wordContent_apply, List.perm_iff_count]

/-- The height of the content of a word is its length. -/
@[simp] lemma height_wordContent [Fintype V] {S : Type*} [AddCommMonoidWithOne S] (w : List V) :
    (wordContent Γ w : RootSpan Γ S).height = w.length := by
  simp [wordContent, map_list_sum, Function.comp_def]

/-- The content of a word over `ℕ`, viewed as an element of the root lattice, is its content over
`ℤ`. -/
@[simp, norm_cast] lemma toInt_wordContent (w : List V) :
    ((wordContent Γ w : RootSpan Γ ℕ) : RootSpan Γ ℤ) = wordContent Γ w := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

end WordContent

/-! ### Lowering a weight along a word -/

namespace BasisSpan

section LowerAlong

variable [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The weight $μ - α_{i_1} - ⋯ - α_{i_n}$ reached by lowering the weight `μ` along the word
`[i₁, …, iₙ]`, by one simple root for each letter. -/
def lowerAlong (μ : WeightSpan Γ ℤ) (w : List V) : WeightSpan Γ ℤ :=
  μ - (wordContent Γ w).toWeight

variable (μ : WeightSpan Γ ℤ)

@[simp] lemma lowerAlong_nil : μ.lowerAlong [] = μ := by
  simp [lowerAlong]

@[simp] lemma lowerAlong_cons (i : V) (w : List V) :
    μ.lowerAlong (i :: w) = (μ - (simpleRoot Γ i).toWeight).lowerAlong w := by
  simp [lowerAlong, sub_sub]

@[simp] lemma lowerAlong_append (w₁ w₂ : List V) :
    μ.lowerAlong (w₁ ++ w₂) = (μ.lowerAlong w₁).lowerAlong w₂ := by
  simp [lowerAlong, sub_sub]

/-- Permuting the letters of a word does not change the weight reached along it. -/
lemma _root_.List.Perm.lowerAlong_eq {w₁ w₂ : List V} (h : w₁.Perm w₂) :
    μ.lowerAlong w₁ = μ.lowerAlong w₂ := by
  rw [lowerAlong, lowerAlong, h.wordContent_eq]

variable {μ} in
/-- For a nondegenerate Cartan matrix, two words lower `μ` to the same weight iff they are
permutations of each other. One direction, `List.Perm.lowerAlong_eq`, holds for every `Γ`. -/
lemma lowerAlong_eq_iff_perm (hΓ : Γ.cartanMatrix.det ≠ 0) {w₁ w₂ : List V} :
    μ.lowerAlong w₁ = μ.lowerAlong w₂ ↔ w₁.Perm w₂ := by
  rw [lowerAlong, lowerAlong, sub_right_inj, (toWeight_injective hΓ).eq_iff,
    wordContent_eq_iff_perm]

end LowerAlong

end BasisSpan

end KLRW
