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
