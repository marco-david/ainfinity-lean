/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Basic
public import KLRW.Flip

/-! # The reflected basis of the morphisms of the KLRW category

The basis theorem (`KLRW.normalBasis`) describes the morphisms from `X` to `Y` by the normal
diagrams $y^a ψ_v e_X$, with the dots at the target `Y`. Reflecting diagrams
(`KLRW.KLRWAlg.flip`) gives a basis of the morphisms from `Y` to `X` with the dots at the
source: the diagrams $ψ_{\bar v}\, y^a e_Y$, where $\bar v$ is the reversed word. This is the basis
that is compatible with composition after a fixed morphism: multiplying a basis element from the
right by a dot on a black strand of the source `Y` gives a basis element.

## Main definitions

* `KLRW.flipHomEquiv θ X Y`: the reflection, as a linear equivalence from the morphisms from `X`
  to `Y` to the morphisms from `Y` to `X`.
* `KLRW.conormalMorph θ Y ds v`: the dots at the positions `ds` at `Y`, followed by the reversed
  crossing word of `v`.
* `KLRW.conormalBasis θ Y X`: the basis of `klrwHom θ Y X` of these diagrams, indexed by
  `normalIndexSet X Y`.

## Main statements

* `KLRW.coe_conormalBasis`: the elements of the basis are the diagrams `conormalMorph`.
* `KLRW.conormalIndexWord`, `KLRW.coe_conormalBasis_eq_wordMorph`: the word of the element of the
  basis with a given index.
* `KLRW.conormalMorph_mul_wordMorph_map_dot`: multiplying by dots at the source appends them.
* `KLRW.conormalMorph_append`: the reflected crossings of a concatenation are a product.
* `KLRW.wordMorph_mem_of_forall_unop_flip_mem`: a submodule that contains the reflected normal
  diagrams with crossings in a set `K` contains the words with crossings in `K`.
-/

@[expose] public section

namespace KLRW

open MulOpposite (op unop)

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-- The reflection of diagrams, as a linear equivalence from the morphisms from `X` to `Y` to the
morphisms from `Y` to `X`. -/
noncomputable def flipHomEquiv (X Y : KLRWObject P) : klrwHom θ X Y ≃ₗ[S] klrwHom θ Y X where
  toFun x := ⟨(KLRWAlg.flip θ x.1).unop, KLRWAlg.unop_flip_mem_klrwHom θ x.2⟩
  invFun y := ⟨(KLRWAlg.flip θ y.1).unop, KLRWAlg.unop_flip_mem_klrwHom θ y.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  left_inv x := Subtype.ext (KLRWAlg.unop_flip_unop_flip θ x.1)
  right_inv y := Subtype.ext (KLRWAlg.unop_flip_unop_flip θ y.1)

@[simp] lemma coe_flipHomEquiv {X Y : KLRWObject P} (x : klrwHom θ X Y) :
    (flipHomEquiv θ X Y x : KLRWAlg θ P) = (KLRWAlg.flip θ x.1).unop :=
  rfl

/-- The diagram $ψ_{\bar v}\, y^{ds} e_Y$: dots at the positions `ds` at the object `Y`, followed
by the crossings of the word `v` in reversed order. -/
noncomputable def conormalMorph (Y : KLRWObject P) (ds : List (Fin P.numStrands))
    (v : List (Fin (P.numStrands - 1))) : KLRWAlg θ P :=
  wordMorph θ Y ((v.map .cross).reverse ++ ds.map .dot)

variable {θ}

/-- The reflected normal diagram is the reflection of a normal diagram. -/
lemma conormalMorph_eq_unop_flip {X Y : KLRWObject P} (ds : List (Fin P.numStrands))
    {v : List (Fin (P.numStrands - 1))} (h : strandGenSeqEnd X (v.map .cross) = Y) :
    conormalMorph θ Y ds v =
      (KLRWAlg.flip θ (normalMorph θ X (fun p => ds.count p) v)).unop := by
  have hn : normalMorph θ X (fun p => ds.count p) v =
      wordMorph θ X (ds.reverse.map .dot ++ v.map .cross) := by
    rw [wordMorph_map_dot_append_eq_normalMorph]
    simp only [List.count_reverse]
  rw [hn, KLRWAlg.flip_wordMorph, strandGenSeqEnd_map_dot_append, h, List.reverse_append,
    List.map_reverse, List.reverse_reverse, conormalMorph]
  rfl

/-- The reflection of the normal diagram with `a p` dots at each position `p` is a reflected normal
diagram, for some list of dots with these multiplicities. -/
lemma exists_unop_flip_normalMorph_eq_conormalMorph {X Y : KLRWObject P}
    (a : Fin P.numStrands → ℕ) {v : List (Fin (P.numStrands - 1))}
    (h : strandGenSeqEnd X (v.map .cross) = Y) :
    ∃ ds : List (Fin P.numStrands), (fun p => ds.count p) = a ∧
      (KLRWAlg.flip θ (normalMorph θ X a v)).unop = conormalMorph θ Y ds v := by
  obtain ⟨ds, rfl⟩ := exists_count_eq a
  exact ⟨ds, rfl, (conormalMorph_eq_unop_flip ds h).symm⟩

/-- Dots at the source in a different order give the same diagram. -/
lemma conormalMorph_of_count_eq {X Y : KLRWObject P} {ds ds' : List (Fin P.numStrands)}
    {v : List (Fin (P.numStrands - 1))} (h : strandGenSeqEnd X (v.map .cross) = Y)
    (hc : ∀ p, ds.count p = ds'.count p) : conormalMorph θ Y ds v = conormalMorph θ Y ds' v := by
  rw [conormalMorph_eq_unop_flip ds h, conormalMorph_eq_unop_flip ds' h, funext hc]

/-- Multiplying a reflected normal diagram by dots at its source appends the dots. -/
lemma conormalMorph_mul_wordMorph_map_dot (Y : KLRWObject P) (ds ds' : List (Fin P.numStrands))
    (v : List (Fin (P.numStrands - 1))) :
    conormalMorph θ Y ds v * wordMorph θ Y (ds'.map .dot) = conormalMorph θ Y (ds ++ ds') v := by
  rw [conormalMorph, conormalMorph, List.map_append, ← List.append_assoc,
    wordMorph_append θ Y _ (ds'.map .dot)]
  congr 2
  simpa using (strandGenSeqEnd_map_dot_append Y ds' []).symm

/-- The reflected crossings of a word from `Z` to `Y`, after dots at `Y`, go from `Y` to `Z`. -/
lemma strandGenSeqEnd_reverse_map_cross_append {Y Z : KLRWObject P}
    {v : List (Fin (P.numStrands - 1))} (h : strandGenSeqEnd Z (v.map .cross) = Y)
    (ds : List (Fin P.numStrands)) :
    strandGenSeqEnd Y ((v.map .cross).reverse ++ ds.map .dot) = Z := by
  rw [strandGenSeqEnd_append, strandGenSeqEnd_map_dot, ← h, strandGenSeqEnd_reverse]

variable (θ) in
/-- The reflection of a diagram from `Z` to `Y` with crossing word `v` is a morphism from `Y` to
`Z`. -/
lemma conormalMorph_mem_klrwHom {Y Z : KLRWObject P} {v : List (Fin (P.numStrands - 1))}
    (h : strandGenSeqEnd Z (v.map .cross) = Y) (ds : List (Fin P.numStrands)) :
    conormalMorph θ Y ds v ∈ klrwHom θ Y Z := by
  have hmem := wordMorph_mem_klrwHom θ Y ((v.map .cross).reverse ++ ds.map .dot)
  rwa [strandGenSeqEnd_reverse_map_cross_append h ds] at hmem

/-- The reflected crossings of `b ++ s` are those of `b` followed by those of `s`. -/
lemma conormalMorph_append {Y Z : KLRWObject P} {b : List (Fin (P.numStrands - 1))}
    (h : strandGenSeqEnd Z (b.map .cross) = Y) (s : List (Fin (P.numStrands - 1)))
    (ds : List (Fin P.numStrands)) :
    conormalMorph θ Y ds (b ++ s) = conormalMorph θ Z [] s * conormalMorph θ Y ds b := by
  rw [conormalMorph, conormalMorph, conormalMorph,
    wordMorph_mul_wordMorph θ Y Z (strandGenSeqEnd_reverse_map_cross_append h ds)]
  simp

section Crossings

variable {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S]
variable (θ : KLRWParams S Γ) (Y : KLRWObject P)

/-- Without dots, the diagram `KLRW.conormalMorph` is a reversed word of crossings. -/
lemma conormalMorph_nil_eq_wordMorph (v : List (Fin (P.numStrands - 1))) :
    conormalMorph θ Y [] v = wordMorph θ Y (v.reverse.map .cross) := by
  simp [conormalMorph]

/-- The reflected crossings of `u ++ v` are a left multiple of those of `u`. -/
lemma conormalMorph_append_mem_span (u v : List (Fin (P.numStrands - 1))) :
    conormalMorph θ Y [] (u ++ v) ∈ Ideal.span {conormalMorph θ Y [] u} := by
  rw [conormalMorph_nil_eq_wordMorph θ Y (u ++ v), List.reverse_append, List.map_append,
    wordMorph_append, ← conormalMorph_nil_eq_wordMorph θ Y u]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end Crossings

/-! ## Bounds by reflection -/

/-- To bound the reflection of a combination, it suffices to bound the reflections of its
terms. -/
lemma unop_flip_mem_of_mem_span {s : Set (KLRWAlg θ P)} {T : Submodule S (KLRWAlg θ P)}
    (h : ∀ y ∈ s, (KLRWAlg.flip θ y).unop ∈ T) {x : KLRWAlg θ P} (hx : x ∈ Submodule.span S s) :
    (KLRWAlg.flip θ x).unop ∈ T :=
  (Submodule.map_span_le ((MulOpposite.opLinearEquiv S).symm.toLinearMap ∘ₗ
    (KLRWAlg.flip θ).toLinearMap) s T).mpr h (Submodule.mem_map_of_mem hx)

/-- `e_Y` times a word from `Z` with crossings in `K` is a combination of the normal diagrams from
`Z` to `Y` with crossings in `K`. -/
lemma idemMorph_mul_wordMorph_mem_span_of_crossingsIn {K : Set (Fin (P.numStrands - 1))}
    {Y Z : KLRWObject P} {ops : List (StrandGenOp P)} (h : CrossingsIn K ops) :
    idemMorph θ Y * wordMorph θ Z ops ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ Z i.1 i.2) '' {i | i ∈ normalIndexSet Z Y ∧ ∀ k ∈ i.2, k ∈ K}) :=
  idemMorph_mul_mem_span_image_of_forall θ (p := fun v => ∀ k ∈ v, k ∈ K)
    (wordMorph_mem_span_normalMorph_of_crossingsIn θ Z h)

/-- **Spanning by reflected normal diagrams, relative to a set of crossings.** If a submodule `T`
contains the reflections of the normal diagrams from `Z` to `Y` with crossings in `K`, then it
contains the words from `Y` to `Z` with crossings in `K`: the reflection of such a word, cut by the
idempotent `e_Y`, is a combination of these normal diagrams. -/
lemma wordMorph_mem_of_forall_unop_flip_mem {K : Set (Fin (P.numStrands - 1))}
    {Y Z : KLRWObject P} {ops : List (StrandGenOp P)} (h : CrossingsIn K ops)
    (hZ : strandGenSeqEnd Y ops = Z) {T : Submodule S (KLRWAlg θ P)}
    (hT : ∀ i ∈ normalIndexSet Z Y, (∀ k ∈ i.2, k ∈ K) →
      (KLRWAlg.flip θ (normalMorph θ Z i.1 i.2)).unop ∈ T) : wordMorph θ Y ops ∈ T := by
  have hY : strandGenSeqEnd Z ops.reverse = Y := by rw [← hZ, strandGenSeqEnd_reverse]
  have hmem : wordMorph θ Z ops.reverse ∈ klrwHom θ Z Y := hY ▸ wordMorph_mem_klrwHom θ Z _
  have hF : (KLRWAlg.flip θ (idemMorph θ Y * wordMorph θ Z ops.reverse)).unop =
      wordMorph θ Y ops := by
    rw [idemMorph_mul_of_mem _ hmem, KLRWAlg.flip_wordMorph, MulOpposite.unop_op, hY,
      List.reverse_reverse]
  rw [← hF]
  refine unop_flip_mem_of_mem_span ?_
    (idemMorph_mul_wordMorph_mem_span_of_crossingsIn (Y := Y) ((crossingsIn_reverse ops).2 h))
  rintro _ ⟨i, ⟨hi, hK⟩, rfl⟩
  exact hT i hi hK

/-! ## The reflected basis -/

variable (θ) in
/-- **The reflected basis.** The basis of the morphisms from `Y` to `X` that consists of the
reflections of the normal diagrams from `X` to `Y`: the diagrams $ψ_{\bar v}\, y^a e_Y$ with the
dots at the source. -/
noncomputable def conormalBasis (Y X : KLRWObject P) :
    Module.Basis (normalIndexSet X Y) S (klrwHom θ Y X) :=
  (normalBasis θ X Y).map (flipHomEquiv θ X Y)

/-- The elements of the reflected basis are the reflected normal diagrams, for every list of
dots with the right number of dots at each position. -/
lemma coe_conormalBasis {X Y : KLRWObject P} (i : normalIndexSet X Y)
    {ds : List (Fin P.numStrands)} (hds : ∀ p, ds.count p = i.1.1 p) :
    (conormalBasis θ Y X i : KLRWAlg θ P) = conormalMorph θ Y ds i.1.2 := by
  rw [conormalMorph_eq_unop_flip ds i.2.2.2.1, funext hds]
  simp [conormalBasis]

/-- The crossing word and the dots of an index of the basis `KLRW.conormalBasis`, as one word:
first the dots at the source, then the reversed crossings. -/
def conormalIndexWord (i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))) :
    List (StrandGenOp P) :=
  (i.2.map .cross).reverse ++
    ((List.finRange P.numStrands).flatMap fun p => List.replicate (i.1 p) p).map .dot

/-- The elements of the reflected basis are the words `KLRW.conormalIndexWord`. -/
lemma coe_conormalBasis_eq_wordMorph {X Y : KLRWObject P} (i : normalIndexSet X Y) :
    (conormalBasis θ Y X i : KLRWAlg θ P) = wordMorph θ Y (conormalIndexWord i.1) :=
  coe_conormalBasis i (count_flatMap_finRange_replicate i.1.1)

/-- Base change along a homomorphism `f` of the rings of coefficients carries the reflected
basis to the reflected basis: the basis does not depend on the coefficients. -/
lemma baseChange_conormalBasis {T : Type*} [CommRing T] (f : S →+* T) {X Y : KLRWObject P}
    (i : normalIndexSet X Y) :
    KLRWAlg.baseChange f θ (conormalBasis θ Y X i : KLRWAlg θ P) =
      (conormalBasis (θ.map f) Y X i : KLRWAlg (θ.map f) P) := by
  have hL := count_flatMap_finRange_replicate i.1.1
  rw [coe_conormalBasis i hL, coe_conormalBasis i hL, conormalMorph, conormalMorph,
    KLRWAlg.baseChange_wordMorph]

end KLRW
