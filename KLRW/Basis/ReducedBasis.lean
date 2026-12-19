/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Conormal
public import KLRW.Basis.Inversions
public import KLRW.Basis.LehmerCode
public import KLRW.Basis.Unitriangular
public import KLRW.Basis.WordChange

/-! # The basis theorem for any choice of reduced words

The basis theorem (`KLRW.normalBasis`) uses one reduced word for each permutation, the normal
word. This file proves it for any choice of reduced words: if each normal word `v` of the index
set of the basis is replaced by a reduced word with the same permutation, the elements
$y^a ψ_w e_X$ still form a basis of the morphisms from `X` to `Y`.

## Main definitions

* `KLRW.reducedBasis θ X Y w hw hperm`: the basis of `klrwHom θ X Y` of the elements
  $y^a ψ_{w (a, v)} e_X$, for reduced words `w (a, v)` with the permutation of `v`.
* `KLRW.coreducedBasis θ X Y w hw hperm`: the reflected basis of `klrwHom θ Y X`, of the
  diagrams $ψ_{\overline{w (a, v)}}\, y^a e_Y$ with the dots at the source (as
  `KLRW.conormalBasis`).

## Main results

* `KLRW.lowerSpan_le_span_normalMorph`: the words with fewer than `c` crossings are combinations
  of the normal diagrams with fewer than `c` crossings.
* `KLRW.normalMorph_sub_mem_span_image`: replacing the normal word of a basis element by a
  reduced word with the same permutation changes it by normal diagrams with fewer crossings.
* `KLRW.reducedBasis_apply`: the elements of `reducedBasis` are the diagrams
  $y^a ψ_{w (a, v)} e_X$.
* `KLRW.isCrossable_of_isReducedWord`: a reduced word with the permutation of the word of a
  basis element never crosses two red strands.
* `KLRW.coe_coreducedBasis`: the elements of `coreducedBasis` are the diagrams
  `conormalMorph θ Y ds (w (a, v))`.

## Proof

A reduced word is congruent to the normal word with the same permutation modulo words with fewer
crossings (`exists_isNormalWord_sub_mem_lowerSpan`), and a normal word is determined by its
permutation (`IsNormalWord.eq_of_wordPerm_eq`). The words with fewer crossings from `X` to `Y` are
combinations of normal diagrams with fewer crossings, by the spanning proof, which is an induction
on the number of crossings. So the change from `normalBasis` is unitriangular for the number of
crossings (`Module.Basis.unitriangular`).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-! ## Words with fewer crossings -/

/-- **The filtered spanning theorem.** The words started at `X` with fewer than `c` crossings are
combinations of the elements `normalMorph θ X a v` $= y^a ψ_v e_X$ with `v` a normal word with
fewer than `c` crossings. -/
theorem lowerSpan_le_span_normalMorph (X : KLRWObject P) (c : ℕ) :
    lowerSpan θ X .univ c ≤ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧ v.length < c ∧
        x = normalMorph θ X a v} := by
  refine wordSpan_le_iff.mpr fun ops hops => ?_
  obtain ⟨hc, hK⟩ : crossCount ops < c ∧ CrossingsIn .univ ops := hops
  refine wordSpan_le_iff.mpr ?_ (wordMorph_mem_wordSpan_normalFormWords (c - 1) ops (by omega) hK)
  rintro _ ⟨ds, v, hv, -, hlen, rfl⟩
  exact Submodule.subset_span ⟨_, v, hv, by omega, wordMorph_map_dot_append_eq_normalMorph X ds v⟩

/-- `e_Y` times a combination of words started at `X` with fewer than `c` crossings is a
combination of the basis elements of the morphisms from `X` to `Y` with fewer than `c`
crossings. -/
lemma idemMorph_mul_mem_span_image_of_mem_lowerSpan {X Y : KLRWObject P} {c : ℕ}
    {x : KLRWAlg θ P} (hx : x ∈ lowerSpan θ X .univ c) :
    idemMorph θ Y * x ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' {i | i ∈ normalIndexSet X Y ∧ i.2.length < c}) := by
  refine (Submodule.map_span_le (LinearMap.mulLeft S (idemMorph θ Y)) _ _).mpr ?_
    (Submodule.mem_map_of_mem (lowerSpan_le_span_normalMorph θ X c hx))
  rintro _ ⟨a, v, hv, hlen, rfl⟩
  exact idemMorph_mul_normalMorph_mem_span_image θ a hv fun _ h => ⟨h, hlen⟩

/-! ## Replacing the normal words -/

/-- A word `w` with the permutation of the word `v` of a basis element from `X` to `Y`, that
never crosses two red strands, also goes from `X` to `Y`. -/
lemma strandGenSeqEnd_map_cross_eq_of_wordPerm_eq {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y)
    {w : List (Fin (P.numStrands - 1))} (hc : X.IsCrossable w)
    (hw : wordPerm w = wordPerm i.2) : strandGenSeqEnd X (w.map .cross) = Y := by
  rw [← hi.2.2.1]
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross hc, strandSeq_strandGenSeqEnd_map_cross hi.2.1, hw]

variable {θ} in
/-- The diagram $y^a ψ_w e_X$ of a word `w` with the permutation of the word `v` of a basis
element $y^a ψ_v e_X$ from `X` to `Y` is a morphism from `X` to `Y`: if `w` never crosses two
red strands, it permutes the strands of `X` as `v` does, and otherwise it is zero. -/
lemma normalMorph_mem_klrwHom_of_wordPerm_eq {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y)
    {w : List (Fin (P.numStrands - 1))} (hw : wordPerm w = wordPerm i.2) :
    normalMorph θ X i.1 w ∈ klrwHom θ X Y := by
  by_cases hc : X.IsCrossable w
  · have hend : strandGenSeqEnd X (dotsWord i.1 ++ w.map .cross) = Y := by
      rw [strandGenSeqEnd_dotsWord_append, strandGenSeqEnd_map_cross_eq_of_wordPerm_eq hi hc hw]
    exact hend ▸ wordMorph_mem_klrwHom θ X _
  · rw [normalMorph, wordMorph_append_map_cross_eq_zero θ hc]
    exact zero_mem _

/-- **Unitriangularity.** Replacing the normal word `v` of a basis element $y^a ψ_v e_X$ from `X`
to `Y` by a reduced word `w` with the same permutation changes it by a combination of basis
elements from `X` to `Y` with fewer crossings than `v`. -/
theorem normalMorph_sub_mem_span_image {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w) (hperm : wordPerm w = wordPerm i.2) :
    normalMorph θ X i.1 w - normalMorph θ X i.1 i.2 ∈ Submodule.span S
      ((fun j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X j.1 j.2) '' {j | j ∈ normalIndexSet X Y ∧ j.2.length < i.2.length}) := by
  obtain ⟨v, hv, hlen, hpv, hsub⟩ := exists_isNormalWord_sub_mem_lowerSpan (θ := θ) (X := X) hw
  have hvi : v = i.2 := hv.eq_of_wordPerm_eq hi.1 (hpv.trans hperm)
  rw [hvi] at hlen hsub
  have h := wordMorph_append_sub_mem_lowerSpan (dotsWord i.1) (crossingsIn_univ _) hsub
  rw [dotsWord_eq_map, crossCount_map_dot, zero_add, ← dotsWord_eq_map, ← hlen] at h
  have hmem := sub_mem (normalMorph_mem_klrwHom_of_wordPerm_eq hi hperm)
    (normalMorph_mem_klrwHom θ hi)
  rw [← idemMorph_mul_of_mem _ hmem]
  exact idemMorph_mul_mem_span_image_of_mem_lowerSpan θ h

/-- A morphism from `X` to `Y` that is a combination of basis elements with fewer than `c`
crossings is in the span of the elements of `normalBasis` with fewer than `c` crossings. -/
lemma mem_span_normalBasis_image {X Y : KLRWObject P} {c : ℕ} {x : klrwHom θ X Y}
    (hx : (x : KLRWAlg θ P) ∈ Submodule.span S
      ((fun j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X j.1 j.2) '' {j | j ∈ normalIndexSet X Y ∧ j.2.length < c})) :
    x ∈ Submodule.span S (normalBasis θ X Y '' {j | j.1.2.length < c}) := by
  have himg : Subtype.val '' (normalBasis θ X Y '' {j | j.1.2.length < c}) =
      (fun j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X j.1 j.2) '' {j | j ∈ normalIndexSet X Y ∧ j.2.length < c} := by
    ext y
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j.1, ⟨j.2, hj⟩, (normalBasis_apply θ X Y j).symm⟩
    · rintro ⟨j, ⟨hjN, hj⟩, rfl⟩
      exact ⟨_, ⟨⟨j, hjN⟩, hj, rfl⟩, normalBasis_apply θ X Y ⟨j, hjN⟩⟩
  rw [← himg, ← Submodule.coe_subtype, Submodule.span_image, Submodule.mem_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [Subtype.ext hyx] at hy

/-! ## The basis -/

/-- **Basis theorem for any choice of reduced words.** For each index `i = (a, v)` of the normal
basis of the morphisms from `X` to `Y`, let `w i` be a reduced word with the same permutation as
the normal word `v`. Then the diagrams $y^a ψ_{w i} e_X$ form a basis of the morphisms from `X`
to `Y`. -/
noncomputable def reducedBasis (X Y : KLRWObject P)
    (w : normalIndexSet X Y → List (Fin (P.numStrands - 1))) (hw : ∀ i, IsReducedWord (w i))
    (hperm : ∀ i, wordPerm (w i) = wordPerm i.1.2) :
    Module.Basis (normalIndexSet X Y) S (klrwHom θ X Y) :=
  (normalBasis θ X Y).unitriangular (fun i => i.1.2.length)
    (v := fun i =>
      ⟨normalMorph θ X i.1.1 (w i), normalMorph_mem_klrwHom_of_wordPerm_eq i.2 (hperm i)⟩)
    fun i => mem_span_normalBasis_image θ (by
      simpa only [Submodule.coe_sub, normalBasis_apply] using
        normalMorph_sub_mem_span_image θ i.2 (hw i) (hperm i))

@[simp] lemma reducedBasis_apply (X Y : KLRWObject P)
    (w : normalIndexSet X Y → List (Fin (P.numStrands - 1))) (hw : ∀ i, IsReducedWord (w i))
    (hperm : ∀ i, wordPerm (w i) = wordPerm i.1.2) (i : normalIndexSet X Y) :
    (reducedBasis θ X Y w hw hperm i : KLRWAlg θ P) = normalMorph θ X i.1.1 (w i) := by
  rw [reducedBasis, Module.Basis.unitriangular_apply]

/-- **A reduced word with the permutation of a basis element never crosses two red strands.**
The two reduced words cross the same pairs of strands, the inversions of their permutation, and
the normal word of the basis element never crosses two red strands. -/
theorem isCrossable_of_isReducedWord {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w)
    (hperm : wordPerm w = wordPerm i.2) : X.IsCrossable w :=
  (isCrossable_iff_of_wordPerm_eq hw hi.1.isReducedWord hperm).mpr hi.2.1

/-! ## Reversed normal words -/

/-- The end of the reverse of a normal word from `X` to `Y`, written as a normal word. -/
lemma strandGenSeqEnd_normalWord_wordPerm_reverse (X Y : KLRWObject P)
    {v : List (Fin (P.numStrands - 1))}
    (hn : IsNormalWord P.numStrands v) (hc : X.IsCrossable v)
    (he : strandGenSeqEnd X (v.map .cross) = Y) :
    Y.IsCrossable (normalWord (wordPerm v.reverse)) ∧
      strandGenSeqEnd Y ((normalWord (wordPerm v.reverse)).map .cross) = X := by
  have hc' : Y.IsCrossable v.reverse :=
    he ▸ isCrossable_reverse_of_isReducedWord hn.isReducedWord hc
  have hc'' := (isCrossable_iff_of_wordPerm_eq (isReducedWord_normalWord _)
    hn.isReducedWord.reverse (wordPerm_normalWord _)).2 hc'
  refine ⟨hc'', ?_⟩
  have h₁ : strandGenSeqEnd Y (v.reverse.map StrandGenOp.cross) = X := by
    rw [← he, List.map_reverse, strandGenSeqEnd_reverse]
  rw [← h₁]
  ext1
  rw [strandSeq_strandGenSeqEnd_map_cross hc'', strandSeq_strandGenSeqEnd_map_cross hc',
    wordPerm_normalWord]

/-! ## The reflected basis -/

variable (X Y : KLRWObject P) (w : normalIndexSet X Y → List (Fin (P.numStrands - 1)))
  (hw : ∀ i, IsReducedWord (w i)) (hperm : ∀ i, wordPerm (w i) = wordPerm i.1.2)

/-- **The reflected basis for any choice of reduced words.** The basis of the morphisms from `Y`
to `X` of the reflections of the elements of `reducedBasis`: the diagrams
$ψ_{\overline{w (a, v)}}\, y^a e_Y$ with the dots at the source. -/
noncomputable def coreducedBasis : Module.Basis (normalIndexSet X Y) S (klrwHom θ Y X) :=
  (reducedBasis θ X Y w hw hperm).map (flipHomEquiv θ X Y)

/-- The elements of `coreducedBasis` are the diagrams $ψ_{\overline{w (a, v)}}\, y^a e_Y$, for
every list of dots with `a p` dots at each position `p`. -/
lemma coe_coreducedBasis (i : normalIndexSet X Y) {ds : List (Fin P.numStrands)}
    (hds : ∀ p, ds.count p = i.1.1 p) :
    (coreducedBasis θ X Y w hw hperm i : KLRWAlg θ P) = conormalMorph θ Y ds (w i) := by
  rw [conormalMorph_eq_unop_flip ds (strandGenSeqEnd_map_cross_eq_of_wordPerm_eq i.2
    (isCrossable_of_isReducedWord i.2 (hw i) (hperm i)) (hperm i)), funext hds]
  simp [coreducedBasis]

end KLRW
