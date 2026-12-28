/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Conormal
public import KLRW.Basis.Inversions
public import KLRW.Basis.LehmerCode
public import KLRW.Basis.WordChange
public import KLRW.ForMathlib.UnitriangularBasis

/-! # The basis theorem for any choice of reduced words

The basis theorem (`KLRW.normalBasis`) uses one reduced word for each permutation, the normal
word. This file proves it for any choice of reduced words: if each normal word `v` of the index
set of the basis is replaced by a reduced word with the same permutation, the elements
$y^a ψ_w e_X$ still form a basis of the morphisms from `X` to `Y`.

## Main definitions

* `KLRW.reducedBasis θ X Y w hw hperm`: the basis of `klrwHom θ X Y` of the elements
  $y^a ψ_{w (a, v)} e_X$, for reduced words `w (a, v)` with the permutation of `v`.
* `KLRW.coreducedBasis θ Y X w hw hperm`: the reflected basis of `klrwHom θ Y X`, of the
  diagrams $ψ_{\overline{w (a, v)}}\, y^a e_Y$ with the dots at the source (as
  `KLRW.conormalBasis`).

## Main results

* `KLRW.lowerSpan_le_span_normalMorph`: the words with fewer than `c` crossings are combinations
  of the normal diagrams with fewer than `c` crossings.
* `KLRW.normalMorph_sub_mem_span_image`: replacing the normal word of a basis element by a
  reduced word with the same permutation changes it by normal diagrams with fewer crossings.
* `KLRW.lowerSpan_le_span_normalMorph_of_mem`, `KLRW.normalMorph_sub_mem_lowerSpan`: the same
  statements relative to a set `K` of crossings.
* `KLRW.idemMorph_mul_mem_of_forall_exists_isReducedWord`: spanning by any choice of reduced
  words, relative to a set `K` of crossings.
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

/-- **The filtered spanning theorem, relative to a set of crossings.** The words started at `X`
with fewer than `c` crossings, all at positions in `K`, are combinations of the elements
`normalMorph θ X a v` $= y^a ψ_v e_X$ with `v` a normal word with fewer than `c` crossings and
with letters in `K`. -/
theorem lowerSpan_le_span_normalMorph_of_mem (X : KLRWObject P) (K : Set (Fin (P.numStrands - 1)))
    (c : ℕ) :
    lowerSpan θ X K c ≤ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧ (∀ k ∈ v, k ∈ K) ∧
        v.length < c ∧ x = normalMorph θ X a v} := by
  refine wordSpan_le_iff.mpr fun ops hops => ?_
  obtain ⟨hc, hK⟩ : crossCount ops < c ∧ CrossingsIn K ops := hops
  refine Submodule.span_mono ?_ (wordSpan_normalFormWords_le K _ _
    (wordMorph_mem_wordSpan_normalFormWords (c - 1) ops (by omega) hK))
  rintro _ ⟨a, v, hv, hvK, hlen, hx⟩
  exact ⟨a, v, hv, hvK, by omega, hx⟩

/-- **The filtered spanning theorem.** The words started at `X` with fewer than `c` crossings are
combinations of the elements `normalMorph θ X a v` $= y^a ψ_v e_X$ with `v` a normal word with
fewer than `c` crossings. -/
theorem lowerSpan_le_span_normalMorph (X : KLRWObject P) (c : ℕ) :
    lowerSpan θ X .univ c ≤ Submodule.span S {x | ∃ (a : Fin P.numStrands → ℕ)
      (v : List (Fin (P.numStrands - 1))), IsNormalWord P.numStrands v ∧ v.length < c ∧
        x = normalMorph θ X a v} :=
  (lowerSpan_le_span_normalMorph_of_mem θ X .univ c).trans
    (Submodule.span_mono (by rintro _ ⟨a, v, hv, -, hx⟩; exact ⟨a, v, hv, hx⟩))

/-- `e_Y` times a combination of words started at `X` with fewer than `c` crossings, all at
positions in `K`, is a combination of the basis elements of the morphisms from `X` to `Y` with
fewer than `c` crossings, all at positions in `K`. -/
lemma idemMorph_mul_mem_span_image_of_mem_lowerSpan_of_mem {X Y : KLRWObject P}
    {K : Set (Fin (P.numStrands - 1))} {c : ℕ} {x : KLRWAlg θ P} (hx : x ∈ lowerSpan θ X K c) :
    idemMorph θ Y * x ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) ''
        {i | i ∈ normalIndexSet X Y ∧ (∀ k ∈ i.2, k ∈ K) ∧ i.2.length < c}) :=
  idemMorph_mul_mem_span_image_of_forall θ (p := fun v => (∀ k ∈ v, k ∈ K) ∧ v.length < c)
    (by simpa only [and_assoc] using lowerSpan_le_span_normalMorph_of_mem θ X K c hx)

/-- `e_Y` times a combination of words started at `X` with fewer than `c` crossings is a
combination of the basis elements of the morphisms from `X` to `Y` with fewer than `c`
crossings. -/
lemma idemMorph_mul_mem_span_image_of_mem_lowerSpan {X Y : KLRWObject P} {c : ℕ}
    {x : KLRWAlg θ P} (hx : x ∈ lowerSpan θ X .univ c) :
    idemMorph θ Y * x ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X i.1 i.2) '' {i | i ∈ normalIndexSet X Y ∧ i.2.length < c}) := by
  refine Submodule.span_mono (Set.image_mono ?_)
    (idemMorph_mul_mem_span_image_of_mem_lowerSpan_of_mem θ hx)
  exact fun _ hi => ⟨hi.1, hi.2.2⟩

/-! ## Replacing the normal words -/

/-- A word `w` with the permutation of the word `v` of a basis element from `X` to `Y`, that
never crosses two red strands, also goes from `X` to `Y`. -/
lemma strandGenSeqEnd_map_cross_eq_of_wordPerm_eq {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y)
    {w : List (Fin (P.numStrands - 1))} (hc : X.IsCrossable w)
    (hw : wordPerm w = wordPerm i.2) : strandGenSeqEnd X (w.map .cross) = Y :=
  (strandGenSeqEnd_map_cross_congr hc hi.2.1 hw).trans hi.2.2.1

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

/-- Replacing the normal word `v` of a basis element $y^a ψ_v e_X$ by a reduced word `w` with the
same permutation and with letters in `K` changes it by a combination of words with fewer crossings
than `v`, all at positions in `K`. -/
lemma normalMorph_sub_mem_lowerSpan {X : KLRWObject P} {K : Set (Fin (P.numStrands - 1))}
    (a : Fin P.numStrands → ℕ) {v w : List (Fin (P.numStrands - 1))}
    (hv : IsNormalWord P.numStrands v) (hw : IsReducedWord w) (hwK : ∀ k ∈ w, k ∈ K)
    (hperm : wordPerm w = wordPerm v) :
    normalMorph θ X a w - normalMorph θ X a v ∈ lowerSpan θ X K v.length := by
  obtain ⟨v', hv', hlen, hpv, -, hsub⟩ :=
    exists_isNormalWord_sub_mem_lowerSpan_of_mem (θ := θ) (X := X) hw hwK
  obtain rfl : v' = v := hv'.eq_of_wordPerm_eq hv (hpv.trans hperm)
  have h := wordMorph_append_sub_mem_lowerSpan (dotsWord a)
    (by rw [dotsWord_eq_map]; exact crossingsIn_map_dot _) hsub
  rwa [dotsWord_eq_map, crossCount_map_dot, zero_add, ← dotsWord_eq_map, ← hlen] at h

/-- **Unitriangularity.** Replacing the normal word `v` of a basis element $y^a ψ_v e_X$ from `X`
to `Y` by a reduced word `w` with the same permutation changes it by a combination of basis
elements from `X` to `Y` with fewer crossings than `v`. -/
theorem normalMorph_sub_mem_span_image {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w) (hperm : wordPerm w = wordPerm i.2) :
    normalMorph θ X i.1 w - normalMorph θ X i.1 i.2 ∈ Submodule.span S
      ((fun j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X j.1 j.2) '' {j | j ∈ normalIndexSet X Y ∧ j.2.length < i.2.length}) := by
  have hmem := sub_mem (normalMorph_mem_klrwHom_of_wordPerm_eq hi hperm)
    (normalMorph_mem_klrwHom θ hi)
  rw [← idemMorph_mul_of_mem _ hmem]
  exact idemMorph_mul_mem_span_image_of_mem_lowerSpan θ
    (normalMorph_sub_mem_lowerSpan θ i.1 hi.1 hw (fun k _ => Set.mem_univ k) hperm)

/-- The elements of `normalBasis` with index in `s` are the normal diagrams with index in `s`. -/
lemma val_image_normalBasis_image (X Y : KLRWObject P)
    (s : Set ((Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)))) :
    Subtype.val '' (normalBasis θ X Y '' {j | j.1 ∈ s}) =
      (fun j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X j.1 j.2) '' {j | j ∈ normalIndexSet X Y ∧ j ∈ s} := by
  ext y
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j.1, ⟨j.2, hj⟩, (normalBasis_apply θ X Y j).symm⟩
  · rintro ⟨j, ⟨hjN, hj⟩, rfl⟩
    exact ⟨_, ⟨⟨j, hjN⟩, hj, rfl⟩, normalBasis_apply θ X Y ⟨j, hjN⟩⟩

/-- A morphism from `X` to `Y` that is a combination of basis elements with fewer than `c`
crossings is in the span of the elements of `normalBasis` with fewer than `c` crossings. -/
lemma mem_span_normalBasis_image {X Y : KLRWObject P} {c : ℕ} {x : klrwHom θ X Y}
    (hx : (x : KLRWAlg θ P) ∈ Submodule.span S
      ((fun j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ X j.1 j.2) '' {j | j ∈ normalIndexSet X Y ∧ j.2.length < c})) :
    x ∈ Submodule.span S (normalBasis θ X Y '' {j | j.1.2.length < c}) := by
  have himg := val_image_normalBasis_image θ X Y {j | j.2.length < c}
  simp only [Set.mem_ofPred_eq] at himg
  rw [← himg, ← Submodule.coe_subtype, Submodule.span_image, Submodule.mem_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [Subtype.ext hyx] at hy

/-- **Spanning by any choice of reduced words, relative to a set of crossings.** Let `T` be a
submodule such that, for every basis element $y^a ψ_v e_X$ from `X` to `Y` with the letters of `v`
in `K`, there is a reduced word `w` with letters in `K` and with the permutation of `v` such that
$y^a ψ_w e_X$ is in `T`. Then `T` contains `e_Y` times every combination of words started at `X`
that only cross at positions in `K`. -/
theorem idemMorph_mul_mem_of_forall_exists_isReducedWord {X Y : KLRWObject P}
    {K : Set (Fin (P.numStrands - 1))} {T : Submodule S (KLRWAlg θ P)}
    (hT : ∀ i ∈ normalIndexSet X Y, (∀ k ∈ i.2, k ∈ K) → ∃ w, IsReducedWord w ∧
      (∀ k ∈ w, k ∈ K) ∧ wordPerm w = wordPerm i.2 ∧ normalMorph θ X i.1 w ∈ T)
    {c : ℕ} {x : KLRWAlg θ P} (hx : x ∈ lowerSpan θ X K c) : idemMorph θ Y * x ∈ T := by
  induction c using Nat.strong_induction_on generalizing x with
  | _ c ih =>
  refine Submodule.span_le.mpr ?_ (idemMorph_mul_mem_span_image_of_mem_lowerSpan_of_mem θ hx)
  rintro _ ⟨i, ⟨hi, hiK, hlen⟩, rfl⟩
  obtain ⟨w, hw, hwK, hperm, hwT⟩ := hT i hi hiK
  have hsub := ih _ hlen (normalMorph_sub_mem_lowerSpan θ i.1 hi.1 hw hwK hperm)
  rw [idemMorph_mul_of_mem _ (sub_mem (normalMorph_mem_klrwHom_of_wordPerm_eq hi hperm)
    (normalMorph_mem_klrwHom θ hi))] at hsub
  exact (Submodule.sub_mem_iff_right T hwT).mp hsub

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

/-- A reduced word with the permutation of the word of a basis element from `X` to `Y` never
crosses two red strands of `X`. -/
theorem isCrossable_of_isReducedWord {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet X Y)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w)
    (hperm : wordPerm w = wordPerm i.2) : X.IsCrossable w :=
  (isCrossable_iff_of_wordPerm_eq hw hi.1.isReducedWord hperm).mpr hi.2.1

/-! ## Reversed normal words -/

/-- Let `v` be a normal word that takes `X` to `Y` and never crosses two red strands. The normal
word with the permutation of the reversed word `v.reverse` takes `Y` to `X`, and it never crosses
two red strands either. -/
lemma strandGenSeqEnd_normalWord_wordPerm_reverse (X Y : KLRWObject P)
    {v : List (Fin (P.numStrands - 1))}
    (hn : IsNormalWord P.numStrands v) (hc : X.IsCrossable v)
    (he : strandGenSeqEnd X (v.map .cross) = Y) :
    Y.IsCrossable (normalWord (wordPerm v.reverse)) ∧
      strandGenSeqEnd Y ((normalWord (wordPerm v.reverse)).map .cross) = X := by
  have hc' : Y.IsCrossable v.reverse := he ▸ hc.reverse
  have hc'' := (isCrossable_iff_of_wordPerm_eq (isReducedWord_normalWord _)
    hn.isReducedWord.reverse (wordPerm_normalWord _)).2 hc'
  refine ⟨hc'', (strandGenSeqEnd_map_cross_congr hc'' hc' (wordPerm_normalWord _)).trans ?_⟩
  rw [← he, List.map_reverse, strandGenSeqEnd_reverse]

/-! ## The reflected basis -/

/-- **The reflected basis for any choice of reduced words.** The basis of the morphisms from `Y`
to `X` of the reflections of the elements of `reducedBasis`: the diagrams
$ψ_{\overline{w (a, v)}}\, y^a e_Y$ with the dots at the source. -/
noncomputable def coreducedBasis (Y X : KLRWObject P)
    (w : normalIndexSet X Y → List (Fin (P.numStrands - 1))) (hw : ∀ i, IsReducedWord (w i))
    (hperm : ∀ i, wordPerm (w i) = wordPerm i.1.2) :
    Module.Basis (normalIndexSet X Y) S (klrwHom θ Y X) :=
  (reducedBasis θ X Y w hw hperm).map (flipHomEquiv θ X Y)

/-- The elements of `coreducedBasis` are the diagrams $ψ_{\overline{w (a, v)}}\, y^a e_Y$, for
every list of dots with `a p` dots at each position `p`. -/
lemma coe_coreducedBasis (X Y : KLRWObject P)
    (w : normalIndexSet X Y → List (Fin (P.numStrands - 1))) (hw : ∀ i, IsReducedWord (w i))
    (hperm : ∀ i, wordPerm (w i) = wordPerm i.1.2) (i : normalIndexSet X Y)
    {ds : List (Fin P.numStrands)} (hds : ∀ p, ds.count p = i.1.1 p) :
    (coreducedBasis θ Y X w hw hperm i : KLRWAlg θ P) = conormalMorph θ Y ds (w i) := by
  rw [conormalMorph_eq_unop_flip ds (strandGenSeqEnd_map_cross_eq_of_wordPerm_eq i.2
    (isCrossable_of_isReducedWord i.2 (hw i) (hperm i)) (hperm i)), funext hds]
  simp [coreducedBasis]

end KLRW
