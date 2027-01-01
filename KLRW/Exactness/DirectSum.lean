/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftModule

/-! # Direct sums of complexes with raised degrees

The direct sum of a finite family of complexes `Cs k`, each given as an `IdempotentSumComplex`,
where the degrees of `Cs k` are raised by a number `s k`. Its summands are those of the `Cs k`, and
it has no components between different members of the family.

That the direct sum of resolutions is a resolution is `KLRW/Exactness/DirectSumResolution.lean`,
which works with intervals of a rank function on one complex.

## Main definitions

* `CategoryTheory.IdempotentSumComplex.sigma Cs s`: the direct sum.

## Main statements

* `KLRW.leftComponent_sigma_self`, `KLRW.leftComponent_sigma_of_ne`: its components.
-/

@[expose] public section

namespace CategoryTheory.IdempotentSumComplex

variable {C : Type*} [Category* C] [Preadditive C] {κ : Type} [DecidableEq κ]
variable (Cs : κ → IdempotentSumComplex C)

/-- The components of the direct sum: those of the `Cs k`, and zero between different members of
the family. -/
def sigmaD : ∀ a b : Σ k, (Cs k).ι, (Cs a.1).obj a.2 ⟶ (Cs b.1).obj b.2
  | ⟨k, i⟩, ⟨l, j⟩ => if h : k = l then by subst h; exact (Cs k).d i j else 0

@[simp]
lemma sigmaD_self (k : κ) (i j : (Cs k).ι) : sigmaD Cs ⟨k, i⟩ ⟨k, j⟩ = (Cs k).d i j := by
  simp [sigmaD]

lemma sigmaD_of_ne {a b : Σ k, (Cs k).ι} (h : a.1 ≠ b.1) : sigmaD Cs a b = 0 := by
  simp [sigmaD, h]

/-- **The direct sum of a finite family of complexes**, where the degrees of `Cs k` are raised by
`s k`. -/
@[reducible]
def sigma [Fintype κ] (s : κ → ℕ) : IdempotentSumComplex C where
  ι := Σ k, (Cs k).ι
  deg a := s a.1 + (Cs a.1).deg a.2
  obj a := (Cs a.1).obj a.2
  idem a := (Cs a.1).idem a.2
  idem_idem a := (Cs a.1).idem_idem a.2
  d := sigmaD Cs
  d_eq_zero := by
    rintro ⟨k, i⟩ ⟨l, j⟩ h
    obtain rfl | hkl := eq_or_ne k l
    · rw [sigmaD_self, (Cs k).d_eq_zero i j fun h' => h (by rw [h', add_assoc])]
    · exact sigmaD_of_ne Cs hkl
  idem_comp_d := by
    rintro ⟨k, i⟩ ⟨l, j⟩
    obtain rfl | hkl := eq_or_ne k l
    · rw [sigmaD_self, (Cs k).idem_comp_d]
    · rw [sigmaD_of_ne Cs hkl, Limits.comp_zero]
  d_comp_idem := by
    rintro ⟨k, i⟩ ⟨l, j⟩
    obtain rfl | hkl := eq_or_ne k l
    · rw [sigmaD_self, (Cs k).d_comp_idem]
    · rw [sigmaD_of_ne Cs hkl, Limits.zero_comp]
  sum_d_comp_d := by
    rintro ⟨k, i⟩ ⟨l, j⟩
    rw [Fintype.sum_sigma, Fintype.sum_eq_single k fun m hm => Finset.sum_eq_zero fun b _ => by
      rw [sigmaD_of_ne Cs (a := ⟨k, i⟩) hm.symm, Limits.zero_comp]]
    obtain rfl | hkl := eq_or_ne k l
    · simp only [sigmaD_self, (Cs k).sum_d_comp_d]
    · exact Finset.sum_eq_zero fun b _ => by
        rw [sigmaD_of_ne Cs (b := ⟨l, j⟩) hkl, Limits.comp_zero]

end CategoryTheory.IdempotentSumComplex

namespace KLRW

open CategoryTheory IdempotentSumComplex

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable (Cs : κ → IdempotentSumComplex (KLRWCat θ P)) (s : κ → ℕ)

/-- The components of the direct sum inside one member of the family. -/
lemma leftComponent_sigma_self (k : κ) (i j : (Cs k).ι) :
    leftComponent (sigma Cs s) ⟨k, i⟩ ⟨k, j⟩ = leftComponent (Cs k) i j :=
  congrArg (fun f : (Cs k).obj i ⟶ (Cs k).obj j => (KLRWAlg.flip θ f.val).unop)
    (sigmaD_self Cs k i j)

/-- The direct sum has no components between different members of the family. -/
lemma leftComponent_sigma_of_ne {k l : κ} (h : k ≠ l) (i : (Cs k).ι) (j : (Cs l).ι) :
    leftComponent (sigma Cs s) ⟨k, i⟩ ⟨l, j⟩ = 0 :=
  (congrArg (fun f : (Cs k).obj i ⟶ (Cs l).obj j => (KLRWAlg.flip θ f.val).unop)
    (sigmaD_of_ne Cs (a := ⟨k, i⟩) (b := ⟨l, j⟩) h)).trans unop_flip_zero

end KLRW
