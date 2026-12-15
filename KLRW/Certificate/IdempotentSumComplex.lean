/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Chain complexes of formal direct summands from finite data

Let `C` be a preadditive category. An `IdempotentSumComplex C` is a finite set of *summands*,
each an object `obj a` of `C` with an idempotent `idem a` (standing for the formal direct
summand "image of `idem a`") and a homological degree `deg a : ℕ`, together with a matrix of
*components* `d a b : obj a ⟶ obj b`. The components vanish unless `deg a = deg b + 1`, are
sandwiched between the idempotents, and the matrix squares to zero.

Such data is exactly what a computer algebra system produces when it computes a projective
resolution: the projective module in degree `h` is the direct sum of the summands of degree
`h`, and the differential is the matrix of components. All fields are first-order, so an
instance can be built from finite tables with the equations checked one by one.

The mathematical object such data defines is a chain complex in the Karoubi envelope of the
additive completion of `C`; this is `IdempotentSumComplex.toChainComplex`.

## Main definitions

* `CategoryTheory.Mat_.diagonal`: the diagonal matrix with given diagonal entries.
* `CategoryTheory.IdempotentSumComplex`: the finite data described above.
* `CategoryTheory.IdempotentSumComplex.term`: the object of `Karoubi (Mat_ C)` in degree `h`,
  the formal direct sum of the images of `idem a` over the summands `a` of degree `h`.
* `CategoryTheory.IdempotentSumComplex.diff`: the differential from degree `h + 1` to `h`.
* `CategoryTheory.IdempotentSumComplex.toChainComplex`: the resulting chain complex in
  `Karoubi (Mat_ C)`.
* `CategoryTheory.IdempotentSumComplex.map`: transport of the data along an additive functor.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits Idempotents

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Mat_

/-- The diagonal matrix on `M : Mat_ C` whose diagonal entries are the endomorphisms `e i`,
and whose off-diagonal entries are zero. -/
def diagonal (M : Mat_ C) (e : ∀ i, M.X i ⟶ M.X i) : M ⟶ M :=
  fun i j => (𝟙 M : M ⟶ M) i j ≫ e j

@[simp]
lemma diagonal_apply_self (M : Mat_ C) (e : ∀ i, M.X i ⟶ M.X i) (i : M.ι) :
    diagonal M e i i = e i := by
  simp [diagonal]

@[simp]
lemma diagonal_apply_of_ne (M : Mat_ C) (e : ∀ i, M.X i ⟶ M.X i) {i j : M.ι} (h : i ≠ j) :
    diagonal M e i j = 0 := by
  simp [diagonal, h]

@[simp]
lemma diagonal_comp_apply {M N : Mat_ C} (e : ∀ i, M.X i ⟶ M.X i) (f : M ⟶ N) (i : M.ι)
    (j : N.ι) : (diagonal M e ≫ f) i j = e i ≫ f i j := by
  rw [comp_apply, Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

@[simp]
lemma comp_diagonal_apply {M N : Mat_ C} (f : M ⟶ N) (e : ∀ i, N.X i ⟶ N.X i) (i : M.ι)
    (j : N.ι) : (f ≫ diagonal N e) i j = f i j ≫ e j := by
  rw [comp_apply, Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp

lemma diagonal_comp_diagonal (M : Mat_ C) (e e' : ∀ i, M.X i ⟶ M.X i) :
    diagonal M e ≫ diagonal M e' = diagonal M (fun i => e i ≫ e' i) := by
  ext i j
  rw [diagonal_comp_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- A matrix sandwiched between two diagonal matrices whose entries absorb it entrywise is
unchanged. -/
lemma diagonal_comp_comp_diagonal {M N : Mat_ C} (e : ∀ i, M.X i ⟶ M.X i) (f : M ⟶ N)
    (e' : ∀ j, N.X j ⟶ N.X j) (hl : ∀ i j, e i ≫ f i j = f i j)
    (hr : ∀ i j, f i j ≫ e' j = f i j) : diagonal M e ≫ f ≫ diagonal N e' = f := by
  ext i j
  rw [diagonal_comp_apply, comp_diagonal_apply, hr, hl]

end Mat_

variable (C) in
/-- Finite data describing a bounded-below chain complex of formal direct summands of objects
of `C`: a finite type `ι` of summands, each with a homological degree `deg a`, an object
`obj a` and an idempotent `idem a` on it (standing for the summand "image of `idem a`"), and a
matrix of components `d a b : obj a ⟶ obj b` of the differential. The components lower the
degree by one (`d a b = 0` unless `deg a = deg b + 1`), are compatible with the idempotents
(`idem a ≫ d a b = d a b = d a b ≫ idem b`), and the matrix squares to zero. -/
structure IdempotentSumComplex where
  /-- The (finite) type of summands. -/
  ι : Type
  /-- The type of summands is finite. -/
  [fintype : Fintype ι]
  /-- The homological degree of a summand. -/
  deg : ι → ℕ
  /-- The object of `C` carrying a summand. -/
  obj : ι → C
  /-- The idempotent on `obj a` cutting out the summand `a`. -/
  idem : ∀ a, obj a ⟶ obj a
  /-- Each `idem a` is idempotent. -/
  idem_idem : ∀ a, idem a ≫ idem a = idem a
  /-- The component of the differential from the summand `a` to the summand `b`. -/
  d : ∀ a b, obj a ⟶ obj b
  /-- The differential lowers the homological degree by one. -/
  d_eq_zero : ∀ a b, deg a ≠ deg b + 1 → d a b = 0
  /-- The components are compatible with the idempotent of the source. -/
  idem_comp_d : ∀ a b, idem a ≫ d a b = d a b
  /-- The components are compatible with the idempotent of the target. -/
  d_comp_idem : ∀ a b, d a b ≫ idem b = d a b
  /-- The matrix of components squares to zero. -/
  sum_d_comp_d : ∀ a c, ∑ b, d a b ≫ d b c = 0

namespace IdempotentSumComplex

attribute [instance] fintype

section mk'

variable {ι : Type} [Fintype ι] {deg : ι → ℕ} {obj : ι → C} {d : ∀ a b, obj a ⟶ obj b}

lemma sum_d_comp_d_of_ne (d_eq_zero : ∀ a b, deg a ≠ deg b + 1 → d a b = 0) {a c : ι}
    (hac : deg a ≠ deg c + 2) : ∑ b, d a b ≫ d b c = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : deg a = deg b + 1
  · rw [d_eq_zero b c (by omega), comp_zero]
  · rw [d_eq_zero a b hab, zero_comp]

/-- Construct an `IdempotentSumComplex` checking the compatibility with the idempotents only
for pairs `a, b` with `deg a = deg b + 1`, and the vanishing of `d ≫ d` only for pairs `a, c`
with `deg a = deg c + 2`; in all other cases these equations hold automatically. -/
@[reducible, simps]
def mk' (deg : ι → ℕ) (obj : ι → C) (idem : ∀ a, obj a ⟶ obj a)
    (idem_idem : ∀ a, idem a ≫ idem a = idem a) (d : ∀ a b, obj a ⟶ obj b)
    (d_eq_zero : ∀ a b, deg a ≠ deg b + 1 → d a b = 0)
    (idem_comp_d : ∀ a b, deg a = deg b + 1 → idem a ≫ d a b = d a b)
    (d_comp_idem : ∀ a b, deg a = deg b + 1 → d a b ≫ idem b = d a b)
    (sum_d_comp_d : ∀ a c, deg a = deg c + 2 → ∑ b, d a b ≫ d b c = 0) :
    IdempotentSumComplex C where
  ι := ι
  deg := deg
  obj := obj
  idem := idem
  idem_idem := idem_idem
  d := d
  d_eq_zero := d_eq_zero
  idem_comp_d a b := by
    by_cases h : deg a = deg b + 1
    · exact idem_comp_d a b h
    · rw [d_eq_zero a b h, comp_zero]
  d_comp_idem a b := by
    by_cases h : deg a = deg b + 1
    · exact d_comp_idem a b h
    · rw [d_eq_zero a b h, zero_comp]
  sum_d_comp_d a c := by
    by_cases h : deg a = deg c + 2
    · exact sum_d_comp_d a c h
    · exact sum_d_comp_d_of_ne d_eq_zero h

end mk'

variable (S : IdempotentSumComplex C)

/-- The term of degree `h` of the chain complex: the formal direct sum, over the summands `a`
of degree `h`, of the images of the idempotents `idem a`. As an object of `Karoubi (Mat_ C)` it
is the tuple `(obj a)_{deg a = h}` with the diagonal idempotent `diag (idem a)`. -/
abbrev term (h : ℕ) : Karoubi (Mat_ C) where
  X := ⟨{a // S.deg a = h}, fun a => S.obj a.1⟩
  p := Mat_.diagonal _ fun a => S.idem a.1
  idem := by rw [Mat_.diagonal_comp_diagonal]; simp only [idem_idem]

lemma term_X_ι (h : ℕ) : (S.term h).X.ι = {a // S.deg a = h} := rfl

@[simp]
lemma term_X_X (h : ℕ) (a : {a // S.deg a = h}) : (S.term h).X.X a = S.obj a.1 := rfl

lemma term_p (h : ℕ) : (S.term h).p = Mat_.diagonal (S.term h).X fun a => S.idem a.1 := rfl

@[simp]
lemma term_p_apply_self (h : ℕ) (a : {a // S.deg a = h}) : (S.term h).p a a = S.idem a.1 :=
  Mat_.diagonal_apply_self (S.term h).X (fun a => S.idem a.1) a

@[simp]
lemma term_p_apply_of_ne (h : ℕ) {a b : {a // S.deg a = h}} (hab : a ≠ b) :
    (S.term h).p a b = 0 :=
  Mat_.diagonal_apply_of_ne (S.term h).X (fun a => S.idem a.1) hab

/-- The differential from degree `h + 1` to degree `h`: the matrix of the components `d a b`
with `deg a = h + 1` and `deg b = h`. -/
def diff (h : ℕ) : S.term (h + 1) ⟶ S.term h where
  f := (fun a b => S.d a.1 b.1 : (S.term (h + 1)).X ⟶ (S.term h).X)
  comm := Mat_.diagonal_comp_comp_diagonal _ _ _ (fun a b => S.idem_comp_d a.1 b.1)
    (fun a b => S.d_comp_idem a.1 b.1)

@[simp]
lemma diff_f_apply (h : ℕ) (a : {a // S.deg a = h + 1}) (b : {b // S.deg b = h}) :
    (S.diff h).f a b = S.d a.1 b.1 := rfl

/-- In the sum `∑ b, d a b ≫ d b c` only summands of degree `deg a - 1` contribute. -/
lemma sum_subtype_d_comp_d (h : ℕ) (a c : S.ι) (ha : S.deg a = h + 2) :
    ∑ b : {b // S.deg b = h + 1}, S.d a b.1 ≫ S.d b.1 c = 0 := by
  rw [← S.sum_d_comp_d a c, ← Finset.sum_subtype ({b | S.deg b = h + 1} : Finset S.ι)
    (by simp) (fun b => S.d a b ≫ S.d b c), Finset.sum_filter_of_ne]
  intro b _ hb
  by_contra hdeg
  exact hb (by rw [S.d_eq_zero a b (by omega), zero_comp])

lemma diff_comp_diff (h : ℕ) : S.diff (h + 1) ≫ S.diff h = 0 := by
  refine Karoubi.hom_ext _ _ (Mat_.hom_ext _ _
    fun (a : {a // S.deg a = h + 1 + 1}) (c : {c // S.deg c = h}) => ?_)
  change ∑ b : {b // S.deg b = h + 1}, S.d a.1 b.1 ≫ S.d b.1 c.1 = 0
  exact S.sum_subtype_d_comp_d h a.1 c.1 a.2

/-- The chain complex in the Karoubi envelope of the additive completion of `C` defined by
the data `S`: in degree `h` it is `S.term h`, and its differential from degree `h + 1` to `h`
is `S.diff h`. -/
abbrev toChainComplex : ChainComplex (Karoubi (Mat_ C)) ℕ :=
  ChainComplex.of S.term S.diff S.diff_comp_diff

@[simp]
lemma toChainComplex_X (h : ℕ) : S.toChainComplex.X h = S.term h := rfl

@[simp]
lemma toChainComplex_d_succ (h : ℕ) : S.toChainComplex.d (h + 1) h = S.diff h :=
  ChainComplex.of_d _ _ h

lemma toChainComplex_d_f_apply (h : ℕ) (a : {a // S.deg a = h + 1}) (b : {b // S.deg b = h}) :
    (S.toChainComplex.d (h + 1) h).f a b = S.d a.1 b.1 := by
  simp

lemma toChainComplex_d_eq_zero {i j : ℕ} (hij : i ≠ j + 1) : S.toChainComplex.d i j = 0 :=
  S.toChainComplex.shape i j (by simpa [eq_comm] using hij)

section map

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- The image of the data `S` under an additive functor `F : C ⥤ D`: the summands, degrees
and components are transported along `F`. -/
@[reducible, simps]
def map (F : C ⥤ D) [F.Additive] : IdempotentSumComplex D where
  ι := S.ι
  deg := S.deg
  obj a := F.obj (S.obj a)
  idem a := F.map (S.idem a)
  idem_idem a := by rw [← F.map_comp, S.idem_idem]
  d a b := F.map (S.d a b)
  d_eq_zero a b h := by rw [S.d_eq_zero a b h, F.map_zero]
  idem_comp_d a b := by rw [← F.map_comp, S.idem_comp_d]
  d_comp_idem a b := by rw [← F.map_comp, S.d_comp_idem]
  sum_d_comp_d a c := by simp only [← F.map_comp, ← F.map_sum, S.sum_d_comp_d, F.map_zero]

end map

end IdempotentSumComplex

end CategoryTheory
