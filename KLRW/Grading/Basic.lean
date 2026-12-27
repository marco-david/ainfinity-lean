/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.FreeAlgebraQuotientGrading
public import KLRW.Grading.Relations

/-! # The `q`-grading of the KLRW algebra

The KLRW algebra `KLRWAlg θ P` is graded by `ℤ`: a dot has degree `2`, a crossing has the degree
`crossDegree` of the two strands it crosses, and an idempotent has degree `0`
(`KLRW/Grading/Degree.lean`). The coefficient ring is in degree `0`.

This is the grading that LePage–Shende call the *J-grading* (arXiv:2505.00327v1, Section 2,
"Gradings"). They consider all gradings that rescale the dots and the crossings compatibly with
the relations. The J-grading is the one among them that does not rescale the parameters. In the
others, such as their `u`- and `ℏ`-gradings, the parameters have non-zero degree, so the
coefficient ring is graded as well. Those gradings are in `KLRW/Grading/TotalGrading.lean`.

## Main definitions

* `KLRW.KLRWAlg.grading θ P n`: the elements of degree `n`, the span of the images of the products
  of generators of degree `n`.
* `KLRW.KLRWAlg.gradedAlgebra`: the instance `GradedAlgebra (KLRWAlg.grading θ P)`.

## Main results

* `KLRW.KLRWAlg.wordMorph_mem_grading`: the word `wordMorph θ M ops` is homogeneous of degree
  `strandGenSeqDegree M ops`.
* `KLRW.KLRWAlg.wordSum_mem_grading`: a combination of words of degree `n` is homogeneous of
  degree `n`.
* `KLRW.KLRWAlg.idemMorph_mem_grading`: the idempotents have degree `0`.

## Implementation notes

The grading comes from `FreeAlgebra.quotientGradedAlgebra`: every defining relation relates
homogeneous elements, of the same degree unless both vanish in the algebra. The exception is the
braid relation at a red, a black and a red strand; see `KLRW/Grading/Relations.lean`. That relation
contains no parameter, so the exception does not depend on the degrees of the parameters.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
  {numRed : ℕ} {S : Type*} [CommRing S]

namespace KLRWAlg

/-- The elements of degree `n` of the KLRW algebra, for the `q`-grading: the span of the images
of the products of generators whose degrees add up to `n`. -/
def grading (θ : KLRWParams S Γ) (P : KLRWStructure Γ numRed) (n : ℤ) :
    Submodule S (KLRWAlg θ P) :=
  quotientGrading StrandGenerator.degree
    (fun x y => KLRWImplicitConRel x y ∨ KLRWExplicitConRel θ x y) n

variable {P : KLRWStructure Γ numRed} (θ : KLRWParams S Γ)

/-- The KLRW algebra is graded by the `q`-degree. -/
noncomputable instance gradedAlgebra : GradedAlgebra (grading θ P) :=
  quotientGradedAlgebra _ _ fun _ _ h => klrwRel_exists_mem_weightedHomogeneousSubmodule θ h

variable {θ}

/-- The image of a homogeneous element of the free algebra is homogeneous of the same degree. -/
lemma mk'_mem_grading {n : ℤ} {x : KLRWFreeAlg S P}
    (hx : x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n) :
    (klrwRel θ P).mk' x ∈ grading θ P n :=
  mk'_mem_quotientGrading hx

/-- An element is homogeneous of degree `n` if and only if it is the image of a homogeneous
element of degree `n` of the free algebra. -/
lemma mem_grading_iff {n : ℤ} {a : KLRWAlg θ P} :
    a ∈ grading θ P n ↔
      ∃ x ∈ weightedHomogeneousSubmodule S StrandGenerator.degree n, (klrwRel θ P).mk' x = a :=
  Iff.rfl

variable (θ)

/-- A word is homogeneous, of the degree of its generators. -/
theorem wordMorph_mem_grading (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    wordMorph θ M ops ∈ grading θ P (strandGenSeqDegree M ops) :=
  mk'_mem_grading (strandGenSeq_mem_weightedHomogeneousSubmodule M ops)

/-- A combination of words is homogeneous of degree `n` if each of its words has degree `n`. -/
theorem wordSum_mem_grading (M : KLRWObject P) {n : ℤ} {x : List (S × List (StrandGenOp P))}
    (hx : ∀ t ∈ x, strandGenSeqDegree M t.2 = n) : wordSum θ M x ∈ grading θ P n :=
  wordSum_mem θ M fun t ht => hx t ht ▸ wordMorph_mem_grading θ M t.2

/-- The idempotents have degree `0`. -/
theorem idemMorph_mem_grading (X : KLRWObject P) : idemMorph θ X ∈ grading θ P 0 :=
  mk'_mem_grading (mem_weightedHomogeneousSubmodule_of_eq
    (ι_mem_weightedHomogeneousSubmodule (StrandGenerator.mk X .idem)) (StrandGenOp.degree_idem X))

end KLRWAlg

end KLRW
