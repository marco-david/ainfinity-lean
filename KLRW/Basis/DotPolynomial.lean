/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Basic
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # Polynomials in the dots

The dots on the strands of an object `Y` of the KLRW category commute. A polynomial in the
variables $y_p$, one for each position `p`, therefore gives an endomorphism of `Y`:
`dotPoly θ Y f` puts the polynomial `f` in the dots on the straight strands of `Y`. This makes
the morphisms out of `Y` a module over the polynomial ring, by composition with these
endomorphisms.

A dot on a red strand is zero, so `dotPoly θ Y` is not injective. By the basis theorem it is
injective on the polynomials in the dots on the black strands of `Y`.

## Main definitions

* `KLRW.dotPoly θ Y`: the polynomial `f` in the dots on the strands of `Y`, as an element of the
  KLRW algebra.

## Main statements

* `KLRW.dotPoly_mul`, `KLRW.dotPoly_one`: `dotPoly θ Y` is multiplicative, with unit the
  idempotent of `Y`.
* `KLRW.wordMorph_map_dot_eq_dotPoly`: a word of dots is the corresponding monomial.
* `KLRW.dotPoly_rename_injective`: `dotPoly θ Y` is injective on the polynomials in the dots on
  the black strands.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) (Y : KLRWObject P)

/-- A word of dots on the straight strands of `Y` is the diagram `normalMorph` with these dots
and no crossings. -/
lemma wordMorph_map_dot_eq_normalMorph (ds : List (Fin P.numStrands)) :
    wordMorph θ Y (ds.map .dot) = normalMorph θ Y (fun p => ds.count p) [] := by
  simpa using wordMorph_map_dot_append_eq_normalMorph (θ := θ) Y ds []

/-- The diagram with `a p` dots on the strand at position `p` and no crossings is a word of
dots. -/
lemma normalMorph_nil_eq_wordMorph (a : Fin P.numStrands → ℕ) :
    normalMorph θ Y a [] = wordMorph θ Y
      (((List.finRange P.numStrands).flatMap fun p => List.replicate (a p) p).map .dot) := by
  rw [wordMorph_map_dot_eq_normalMorph]
  simp only [count_flatMap_finRange_replicate]

/-- Monomials in the dots are endomorphisms of `Y`. -/
lemma normalMorph_nil_mem_klrwHom (a : Fin P.numStrands → ℕ) :
    normalMorph θ Y a [] ∈ klrwHom θ Y Y := by
  obtain ⟨ds, rfl⟩ := exists_count_eq a
  simpa only [strandGenSeqEnd_map_dot, wordMorph_map_dot_eq_normalMorph] using
    wordMorph_mem_klrwHom θ Y (ds.map .dot)

/-- Monomials in the dots multiply by adding exponents. -/
lemma normalMorph_nil_mul_normalMorph_nil (a b : Fin P.numStrands → ℕ) :
    normalMorph θ Y a [] * normalMorph θ Y b [] = normalMorph θ Y (a + b) [] := by
  obtain ⟨as, rfl⟩ := exists_count_eq a
  obtain ⟨bs, rfl⟩ := exists_count_eq b
  have h := wordMorph_append θ Y (as.map .dot) (bs.map .dot)
  rw [strandGenSeqEnd_map_dot, ← List.map_append] at h
  simp only [wordMorph_map_dot_eq_normalMorph, List.count_append] at h
  exact h.symm

/-- The polynomial `f` in the dots on the strands of `Y`, as an element of the KLRW algebra:
the linear map that sends the monomial $y^a$ to the diagram with straight strands and `a p`
dots on the strand at position `p` of `Y`. -/
noncomputable def dotPoly : MvPolynomial (Fin P.numStrands) S →ₗ[S] KLRWAlg θ P :=
  (basisMonomials (Fin P.numStrands) S).constr S fun a => normalMorph θ Y a []

lemma dotPoly_monomial (a : Fin P.numStrands →₀ ℕ) (c : S) :
    dotPoly θ Y (monomial a c) = c • normalMorph θ Y a [] := by
  have h : monomial a c = c • basisMonomials (Fin P.numStrands) S a := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, dotPoly, Module.Basis.constr_basis]

/-- A polynomial in the dots on the strands of `Y` is an endomorphism of `Y`. -/
lemma dotPoly_mem_klrwHom (f : MvPolynomial (Fin P.numStrands) S) :
    dotPoly θ Y f ∈ klrwHom θ Y Y := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [dotPoly_monomial]
    exact Submodule.smul_mem _ _ (normalMorph_nil_mem_klrwHom θ Y a)
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg

/-- The constant polynomial `1` is the idempotent of `Y`. -/
@[simp] lemma dotPoly_one : dotPoly θ Y 1 = idemMorph θ Y := by
  have h : (1 : MvPolynomial (Fin P.numStrands) S) = monomial 0 1 := rfl
  rw [h, dotPoly_monomial, one_smul, ← wordMorph_nil θ Y]
  exact (wordMorph_map_dot_eq_normalMorph θ Y []).symm

/-- Polynomials in the dots multiply as polynomials. -/
lemma dotPoly_mul (f g : MvPolynomial (Fin P.numStrands) S) :
    dotPoly θ Y (f * g) = dotPoly θ Y f * dotPoly θ Y g := by
  induction f using MvPolynomial.induction_on' with
  | monomial a c =>
    induction g using MvPolynomial.induction_on' with
    | monomial b d =>
      rw [monomial_mul_monomial, dotPoly_monomial, dotPoly_monomial, dotPoly_monomial,
        smul_mul_smul_comm, normalMorph_nil_mul_normalMorph_nil, Finsupp.coe_add]
    | add g g' hg hg' => rw [mul_add, map_add, map_add, mul_add, hg, hg']
  | add f f' hf hf' => rw [add_mul, map_add, map_add, add_mul, hf, hf']

/-- The variable $y_p$ is the dot on the strand at position `p`. -/
lemma dotPoly_X (p : Fin P.numStrands) : dotPoly θ Y (X p) = wordMorph θ Y [.dot p] := by
  have h := wordMorph_map_dot_eq_normalMorph θ Y [p]
  rw [List.map_singleton] at h
  rw [h, X, dotPoly_monomial, one_smul]
  congr 1
  funext q
  simp [Finsupp.single_apply, List.count_singleton]

/-- A word of dots is the corresponding monomial in the dots. -/
lemma wordMorph_map_dot_eq_dotPoly (ds : List (Fin P.numStrands)) :
    wordMorph θ Y (ds.map .dot) = dotPoly θ Y (ds.map X).prod := by
  induction ds with
  | nil => simp [wordMorph_nil]
  | cons p ds ih =>
    rw [List.map_cons, wordMorph_cons, strandGenSeqEnd_map_dot, List.map_cons, List.prod_cons,
      dotPoly_mul, dotPoly_X, ih]

/-- The exponents of a monomial in the dots on the black strands of `Y`, with the empty word, are an
index of the basis of the endomorphisms of `Y`. -/
lemma mapDomain_mem_normalIndexSet (e : {p // (Y.strandSeq p).color = .black} →₀ ℕ) :
    ((⇑(e.mapDomain Subtype.val), []) :
      (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))) ∈ normalIndexSet Y Y :=
  ⟨IsNormalWord.nil le_rfl, trivial, rfl, fun p hp =>
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨q, rfl⟩; simp [q.2] at hp)⟩

/-- The monomials in the dots on the black strands of `Y` are linearly independent. -/
lemma linearIndependent_normalMorph_mapDomain :
    LinearIndependent S fun e : {p // (Y.strandSeq p).color = .black} →₀ ℕ =>
      normalMorph θ Y (e.mapDomain Subtype.val) [] := by
  let e (d : {p // (Y.strandSeq p).color = .black} →₀ ℕ) : normalIndexSet Y Y :=
    ⟨_, mapDomain_mem_normalIndexSet Y d⟩
  have he : Function.Injective e := fun d d' h => Finsupp.mapDomain_injective
    Subtype.val_injective (DFunLike.coe_injective (congrArg (·.1.1) h))
  have h := ((normalBasis θ Y Y).linearIndependent.comp e he).map' (klrwHom θ Y Y).subtype
    (Submodule.ker_subtype _)
  convert h using 1
  funext d
  simp [e]

/-- A polynomial in the dots on the black strands of `Y` that gives the endomorphism `0` is `0`. -/
lemma eq_zero_of_dotPoly_rename_eq_zero
    {f : MvPolynomial {p // (Y.strandSeq p).color = .black} S}
    (hf : dotPoly θ Y (rename Subtype.val f) = 0) : f = 0 := by
  rw [f.as_sum, map_sum, map_sum] at hf
  simp only [rename_monomial, dotPoly_monomial] at hf
  have h := linearIndependent_iff'.1 (linearIndependent_normalMorph_mapDomain θ Y) _ _ hf
  exact support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun e he =>
    (mem_support_iff.1 he) (h e he))

/-- A polynomial in the dots on the black strands of `Y` is determined by the endomorphism of
`Y` it gives: the dots on the black strands are algebraically independent. -/
theorem dotPoly_rename_injective :
    Function.Injective fun f : MvPolynomial {p // (Y.strandSeq p).color = .black} S =>
      dotPoly θ Y (rename Subtype.val f) :=
  fun _ _ hfg => sub_eq_zero.1
    (eq_zero_of_dotPoly_rename_eq_zero θ Y (by simpa [sub_eq_zero] using hfg))

end KLRW
