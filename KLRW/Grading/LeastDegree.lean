/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Grading.Basis
public import KLRW.Grading.PermDiagram

/-! # Morphisms of small degree are zero

The morphisms from `X` to `Y` in the KLRW algebra have the basis `ψ_π y^a e_X`: dots, followed by
the diagram of a permutation `π` that carries the strands of `X` to those of `Y`
(`KLRW.permBasis`). A dot has the positive degree `2`. So the least degree of a nonzero morphism
from `X` to `Y` is the least degree of a diagram without dots, and this is a minimum over finitely
many permutations.

For idempotents `e` and `e'` other than the `e_X` the bound is sharper if `e` factors through an
element of negative degree, as the idempotents of the divided powers do: `m` neighbouring strands
with the same label have the idempotent `y^δ ψ`, where `ψ` is the crossing of all pairs, of degree
`-m (m - 1)`. Nothing here depends on the parameters or on the ring of coefficients.

## Main definitions

* `KLRW.KLRWObject.permDegree X π`: the degree of the diagram of `π` that starts at `X`.

## Main statements

* `KLRW.KLRWAlg.eq_zero_of_mem_grading_of_lt`: a morphism whose degree is smaller than the degrees
  of all diagrams from `X` to `Y` is zero.
* `KLRW.KLRWAlg.forall_klrwHom_inf_grading_eq_bot_iff`: this criterion is sharp.
* `KLRW.KLRWAlg.mul_mul_mul_mul_eq_zero_of_lt`: the criterion for idempotents that factor through
  elements of given degrees.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {X X' Y Y' : KLRWObject P}

/-- The `q`-degree of the diagram of the permutation `π` that starts at `X`: the sum of the degrees
of the crossings of the pairs of strands that `π` inverts. -/
def KLRWObject.permDegree (X : KLRWObject P) (π : Equiv.Perm (Fin P.numStrands)) : ℤ :=
  ∑ x ∈ inversions π, crossDegree P (X.strandSeq x.1) (X.strandSeq x.2)

@[simp] lemma KLRWObject.permDegree_one : X.permDegree 1 = 0 := by
  simp [permDegree]

namespace KLRWAlg

/-- The basis element `ψ_π y^a e_X` is homogeneous. Each dot adds `2` to the degree of `π`. -/
lemma permBasis_mem_grading (i : permIndexSet X Y) :
    (permBasis θ X Y i : KLRWAlg θ P) ∈
      grading θ P (X.permDegree i.1.2 + 2 * ∑ p, i.1.1 p) := by
  have h := wordMorph_mem_grading θ X (dotsWord i.1.1)
  rw [← List.append_nil (dotsWord _), strandGenSeqDegree_dotsWord_append] at h
  rw [coe_permBasis]
  simpa [KLRWObject.permDegree] using SetLike.mul_mem_graded (permMorph_mem_grading i.1.2) h

/-- **Morphisms of small degree are zero.** If the degree `d` of a morphism from `X` to `Y` is
smaller than the degree of the diagram of every permutation that carries the strands of `X` to
those of `Y`, the morphism is zero. -/
theorem eq_zero_of_mem_grading_of_lt {d : ℤ}
    (h : ∀ π : Equiv.Perm (Fin P.numStrands), Y.strandSeq ∘ π = X.strandSeq → d < X.permDegree π)
    {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ X Y) (hd : x ∈ grading θ P d) : x = 0 := by
  have hs := Submodule.mem_span_of_mem_graded (grading θ P) permBasis_mem_grading hd
    ((permBasis θ X Y).coe_mem_span_range ⟨x, hx⟩)
  rw [show {i : permIndexSet X Y | X.permDegree i.1.2 + 2 * ∑ p, i.1.1 p = d} = ∅ from
    Set.eq_empty_of_forall_notMem fun i hi => ?_] at hs
  · simpa using hs
  · have := h i.1.2 i.2.1
    rw [Set.mem_ofPred_eq] at hi
    omega

/-- A nonzero morphism of degree `d` needs a diagram of degree at most `d`. -/
lemma exists_permDegree_le_of_ne_zero {d : ℤ} {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ X Y)
    (hd : x ∈ grading θ P d) (h0 : x ≠ 0) : ∃ π : Equiv.Perm (Fin P.numStrands),
      Y.strandSeq ∘ π = X.strandSeq ∧ X.permDegree π ≤ d := by
  contrapose! h0
  exact eq_zero_of_mem_grading_of_lt h0 hx hd

/-- **The criterion is sharp.** All morphisms from `X` to `Y` of degree at most `d` are zero if and
only if every permutation that carries the strands of `X` to those of `Y` has a diagram of degree
greater than `d`. -/
theorem forall_klrwHom_inf_grading_eq_bot_iff [Nontrivial S] {d : ℤ} :
    (∀ e ≤ d, klrwHom θ X Y ⊓ grading θ P e = ⊥) ↔
      ∀ π : Equiv.Perm (Fin P.numStrands), Y.strandSeq ∘ π = X.strandSeq → d < X.permDegree π := by
  refine ⟨fun h π hπ => not_le.1 fun hd => ?_, fun h e he => (Submodule.eq_bot_iff _).2
    fun x hx => eq_zero_of_mem_grading_of_lt (fun π hπ => he.trans_lt (h π hπ)) hx.1 hx.2⟩
  let i : permIndexSet X Y := ⟨(0, π), hπ, fun _ _ => rfl⟩
  have hi : (permBasis θ X Y i : KLRWAlg θ P) ∈ grading θ P (X.permDegree π) := by
    simpa [i] using permBasis_mem_grading (θ := θ) i
  have h0 := (Submodule.eq_bot_iff _).1 (h _ hd) _ ⟨(permBasis θ X Y i).2, hi⟩
  exact (permBasis θ X Y).ne_zero i (Subtype.ext h0)

/-- **Morphisms of small degree between summands.** Let `e = c * b` and `e' = b' * c'`, where `c`
is a morphism from `X'` to `X` of degree `m` and `c'` one from `Y` to `Y'` of degree `m'`. If `x` is
a morphism from `X` to `Y` of degree `d`, and the diagrams from `X'` to `Y'` all have degrees
greater than `m' + d + m`, then `e' * x * e = 0`. -/
theorem mul_mul_mul_mul_eq_zero_of_lt {d m m' : ℤ}
    (h : ∀ π : Equiv.Perm (Fin P.numStrands), Y'.strandSeq ∘ π = X'.strandSeq →
      m' + d + m < X'.permDegree π)
    {c c' x : KLRWAlg θ P} (hc : c ∈ klrwHom θ X' X) (hcm : c ∈ grading θ P m)
    (hc' : c' ∈ klrwHom θ Y Y') (hcm' : c' ∈ grading θ P m')
    (hx : x ∈ klrwHom θ X Y) (hd : x ∈ grading θ P d) (b b' : KLRWAlg θ P) :
    b' * c' * x * (c * b) = 0 := by
  have h0 := eq_zero_of_mem_grading_of_lt h (mul_mem_klrwHom hc (mul_mem_klrwHom hx hc'))
    (SetLike.mul_mem_graded (SetLike.mul_mem_graded hcm' hd) hcm)
  rw [show b' * c' * x * (c * b) = b' * (c' * x * c) * b by simp only [mul_assoc], h0]
  simp

end KLRWAlg

end KLRW
