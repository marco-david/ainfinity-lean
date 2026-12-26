/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan
public import KLRW.Minuscule.HomogeneousRep

/-! # Changing the labels of the red strands

The objects and the moves of `P` do not depend on the labels of the red strands: they are also
objects and moves of the structure `P.withRedStrands R` with the red labels `R`. Only the
relations of the KLRW algebra at a red strand depend on the labels. Hence diagrams that never
cross a black strand with a red strand satisfy the same linear relations for all red labels.

This is made precise for diagrams inside blocks. Let the positions be cut into consecutive blocks
by a monotone function `blk`, and let every red strand of `Y` be alone in its block. Then a word
from `Y` inside the blocks crosses no red strand. Over a domain with nondegenerate parameters
there is, for every state `W`, a linear map from the algebra of `P` to the algebra of
`P.withRedStrands R` that sends each word from `Y` to `W` inside the blocks to the same word
(`KLRW.exists_linearMap_wordMorph_withRedStrands`).

## Main definitions

* `KLRW.KLRWStructure.withRedStrands P R`: the structure with the black strands of `P` and the
  red labels `R`.
* `KLRW.KLRWObject.withRedStrands M R`, `KLRW.StrandGenOp.withRedStrands R op`: the same object
  and the same move for the red labels `R`.

## Main results

* `KLRW.wordAction_withRedStrands`: a word inside the blocks has the same operator in the
  polynomial representation for all red labels.
* `KLRW.exists_linearMap_wordMorph_withRedStrands`: the comparison map on the words inside the
  blocks.

## Implementation notes

The comparison map is defined on the basis `KLRW.conormalBasis`: every element goes to the same
word for the red labels `R`. Only its values on the elements inside the blocks are used. That it
sends every word inside the blocks to the same word is checked in the polynomial representation,
which is faithful and sees the red labels only through the crossings of a black strand with a red
strand.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} {Γ : SimpleGraph V} {numRed : ℕ}

/-! ## Structures, objects and moves -/

/-- The structure with the same black strands as `P` and with the red labels `R`. -/
abbrev KLRWStructure.withRedStrands (P : KLRWStructure Γ numRed)
    (R : Fin numRed → DominantWeight Γ) : KLRWStructure Γ numRed where
  blackStrands := P.blackStrands
  redStrands := R

variable [DecidableEq V] [Fintype V] {P : KLRWStructure Γ numRed}

/-- The same sequence of strands, as an object of the structure with the red labels `R`. -/
def KLRWObject.withRedStrands (M : KLRWObject P) (R : Fin numRed → DominantWeight Γ) :
    KLRWObject (P.withRedStrands R) where
  strandSeq := M.strandSeq
  content_eq := M.content_eq
  red_ordered := M.red_ordered

/-- The same move, for the structure with the red labels `R`. -/
def StrandGenOp.withRedStrands (R : Fin numRed → DominantWeight Γ) :
    StrandGenOp P → StrandGenOp (P.withRedStrands R)
  | .dot p => .dot p
  | .cross k => .cross k
  | .idem => .idem

variable (M : KLRWObject P) (R : Fin numRed → DominantWeight Γ)

@[simp] lemma KLRWObject.strandSeq_withRedStrands :
    (M.withRedStrands R).strandSeq = M.strandSeq := rfl

/-- Crossing two strands does not depend on the red labels. -/
lemma KLRWObject.afterCross_withRedStrands (k : Fin (P.numStrands - 1)) :
    (M.withRedStrands R).afterCross k = (M.afterCross k).withRedStrands R := by
  by_cases h : M.BothRed k
  · rw [M.afterCross_of_bothRed h, (M.withRedStrands R).afterCross_of_bothRed h]
  · refine KLRWObject.ext ?_
    rw [(M.withRedStrands R).afterCross_strandSeq h, strandSeq_withRedStrands,
      strandSeq_withRedStrands, M.afterCross_strandSeq h]

lemma StrandGenOp.apply_withRedStrands (op : StrandGenOp P) :
    (op.withRedStrands R).apply (M.withRedStrands R) = (op.apply M).withRedStrands R := by
  cases op with
  | dot p => rfl
  | cross k => exact M.afterCross_withRedStrands R k
  | idem => rfl

/-- The end of a word does not depend on the red labels. -/
lemma strandGenSeqEnd_withRedStrands (ops : List (StrandGenOp P)) :
    strandGenSeqEnd (M.withRedStrands R) (ops.map (.withRedStrands R)) =
      (strandGenSeqEnd M ops).withRedStrands R := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, strandGenSeqEnd_cons, ih, StrandGenOp.apply_withRedStrands,
      strandGenSeqEnd_cons]

/-- Whether a move is the identity or a far crossing does not depend on the red labels. -/
lemma KLRWObject.isHomogeneousMove_withRedStrands (op : StrandGenOp P) :
    (M.withRedStrands R).IsHomogeneousMove (op.withRedStrands R) ↔ M.IsHomogeneousMove op := by
  cases op <;> exact Iff.rfl

/-- Whether a word is homogeneous does not depend on the red labels. -/
lemma KLRWObject.isHomogeneousWord_withRedStrands (ops : List (StrandGenOp P)) :
    (M.withRedStrands R).IsHomogeneousWord (ops.map (.withRedStrands R)) ↔
      M.IsHomogeneousWord ops := by
  induction ops with
  | nil => exact Iff.rfl
  | cons op ops ih =>
    rw [List.map_cons, isHomogeneousWord_cons, isHomogeneousWord_cons, ih,
      strandGenSeqEnd_withRedStrands, isHomogeneousMove_withRedStrands]

/-! ## Words inside the blocks cross no red strand -/

section Blocks

variable {α : Type*} {blk : Fin P.numStrands → α} {M}

/-- If every red strand is alone in its block, then a crossing inside a block crosses two black
strands. -/
lemma color_ne_red_of_blk_eq
    (hred : ∀ p q, (M.strandSeq p).color = .red → blk p = blk q → p = q)
    {k : Fin (P.numStrands - 1)} (hk : blk (adjLeft k) = blk (adjRight k)) :
    (M.strandSeq (adjLeft k)).color ≠ .red ∧ (M.strandSeq (adjRight k)).color ≠ .red :=
  ⟨fun h => adjLeft_ne_adjRight k (hred _ _ h hk),
    fun h => adjLeft_ne_adjRight k (hred _ _ h hk.symm).symm⟩

/-- If every red strand is alone in its block, then a crossing inside a block does not move the
red strands. -/
lemma strandSeq_afterCross_of_color_eq_red
    (hred : ∀ p q, (M.strandSeq p).color = .red → blk p = blk q → p = q)
    {k : Fin (P.numStrands - 1)} (hk : blk (adjLeft k) = blk (adjRight k))
    {p : Fin P.numStrands} (hp : ((M.afterCross k).strandSeq p).color = .red) :
    (M.afterCross k).strandSeq p = M.strandSeq p := by
  obtain ⟨hl, hr⟩ := color_ne_red_of_blk_eq hred hk
  rw [M.afterCross_strandSeq fun h => hl h.1, Function.comp_apply] at hp ⊢
  rw [adjSwap_apply_of_ne]
  · rintro rfl
    exact hr (by simpa using hp)
  · rintro rfl
    exact hl (by simpa using hp)

/-- **The states along a word inside the blocks.** If every red strand of `M` is alone in its
block, then the red strands of the end of a word inside the blocks are those of `M`, at the same
positions. -/
lemma strandSeq_strandGenSeqEnd_of_color_eq_red
    (hred : ∀ p q, (M.strandSeq p).color = .red → blk p = blk q → p = q)
    {ops : List (StrandGenOp P)} (h : IsBlockWord blk ops) {p : Fin P.numStrands}
    (hp : ((strandGenSeqEnd M ops).strandSeq p).color = .red) :
    (strandGenSeqEnd M ops).strandSeq p = M.strandSeq p := by
  induction ops generalizing p with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | dot q => exact ih (by simpa using h) hp
    | idem => exact ih (by simpa using h) hp
    | cross k =>
      obtain ⟨hk, h⟩ : blk (adjLeft k) = blk (adjRight k) ∧ IsBlockWord blk ops := by simpa using h
      have hp' := strandSeq_afterCross_of_color_eq_red
        (fun p q hp hpq => hred p q (ih h hp ▸ hp) hpq) hk hp
      exact hp'.trans (ih h (hp' ▸ hp))

/-- Along a word inside the blocks, every red strand stays alone in its block. -/
lemma eq_of_blk_eq_of_color_strandGenSeqEnd_eq_red
    (hred : ∀ p q, (M.strandSeq p).color = .red → blk p = blk q → p = q)
    {ops : List (StrandGenOp P)} (h : IsBlockWord blk ops) (p q : Fin P.numStrands)
    (hp : ((strandGenSeqEnd M ops).strandSeq p).color = .red) (hpq : blk p = blk q) : p = q :=
  hred p q (strandSeq_strandGenSeqEnd_of_color_eq_red hred h hp ▸ hp) hpq

end Blocks

/-! ## The polynomial representation -/

section Action

omit [DecidableEq V] [Fintype V] in
/-- The operator of a crossing whose right strand is black does not depend on the red labels. -/
lemma crossOp_withRedStrands [LinearOrder V] {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
    {σ : Type*} [DecidableEq σ] (d : StrandData V numRed) {d' : StrandData V numRed}
    (hd' : d'.color ≠ .red) (p q : σ) :
    crossOp θ (P.withRedStrands R) d d' p q = crossOp θ P d d' p q := by
  rcases d' with j | m'
  · rcases d <;> rfl
  · exact absurd rfl hd'

variable {V : Type*} [LinearOrder V] [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
variable {α : Type*} {blk : Fin P.numStrands → α} {M : KLRWObject P}
variable (R : Fin numRed → DominantWeight Γ)

/-- **The operator of a word inside the blocks does not depend on the red labels**, if every red
strand is alone in its block. -/
theorem wordAction_withRedStrands
    (hred : ∀ p q, (M.strandSeq p).color = .red → blk p = blk q → p = q)
    {ops : List (StrandGenOp P)} (h : IsBlockWord blk ops) :
    wordAction θ (M.withRedStrands R) (ops.map (.withRedStrands R)) = wordAction θ M ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons, wordAction_cons, wordAction_cons, strandGenSeqEnd_withRedStrands]
    cases op with
    | dot q => rw [ih (by simpa using h)]; rfl
    | idem => rw [ih (by simpa using h)]; rfl
    | cross k =>
      obtain ⟨hk, h⟩ : blk (adjLeft k) = blk (adjRight k) ∧ IsBlockWord blk ops := by simpa using h
      rw [ih h]
      exact congrArg (· ∘ₗ _) (crossOp_withRedStrands R θ _ (color_ne_red_of_blk_eq
        (eq_of_blk_eq_of_color_strandGenSeqEnd_eq_red hred h) hk).2 _ _)

/-- If every red strand of `Y` is alone in its block, the operator of a word from `Y` to `W` inside
the blocks is the same for all red labels. This is `wordAction_withRedStrands` for `polyRepHom`. -/
lemma polyRepHom_wordMorph_withRedStrands {Y W : KLRWObject P}
    (hred : ∀ p q, (Y.strandSeq p).color = .red → blk p = blk q → p = q)
    {ops : List (StrandGenOp P)} (h : IsBlockWord blk ops) (hW : strandGenSeqEnd Y ops = W) :
    polyRepHom θ (Y.withRedStrands R) (W.withRedStrands R)
        (wordMorph θ (Y.withRedStrands R) (ops.map (.withRedStrands R))) =
      polyRepHom θ Y W (wordMorph θ Y ops) := by
  rw [polyRepHom_wordMorph θ (hW ▸ strandGenSeqEnd_withRedStrands Y R ops),
    polyRepHom_wordMorph θ hW, wordAction_withRedStrands θ R hred h]

end Action

/-! ## The comparison map -/

section Comparison

variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ} {M}

/-- A word from `Y` to `W`, for the red labels `R`, is a morphism from `Y` to `W`. -/
lemma wordMorph_withRedStrands_mem_klrwHom {Y W : KLRWObject P} {ops : List (StrandGenOp P)}
    (hW : strandGenSeqEnd Y ops = W) :
    wordMorph θ (Y.withRedStrands R) (ops.map (.withRedStrands R)) ∈
      klrwHom θ (Y.withRedStrands R) (W.withRedStrands R) := by
  rw [← hW, ← strandGenSeqEnd_withRedStrands]
  exact wordMorph_mem_klrwHom θ _ _

/-- With a linear order on the labels: a linear map `T` that sends some words inside the blocks
to the same words for the red labels `R` does so for every word inside the blocks that is a linear
combination of them, because the polynomial representation for `R` is faithful. -/
lemma apply_wordMorph_eq_of_mem_span_of_linearOrder {V : Type*} [LinearOrder V] [Fintype V]
    {Γ : SimpleGraph V} {P : KLRWStructure Γ numRed} [IsDomain S] {θ : KLRWParams S Γ}
    (hθ : θ.IsNondegenerate) {α : Type*} {blk : Fin P.numStrands → α}
    {R : Fin numRed → DominantWeight Γ} {Y W : KLRWObject P}
    (hred : ∀ p q, (Y.strandSeq p).color = .red → blk p = blk q → p = q)
    {T : KLRWAlg θ P →ₗ[S] KLRWAlg θ (P.withRedStrands R)} {Q : Set (List (StrandGenOp P))}
    (hQ : ∀ ops ∈ Q, IsBlockWord blk ops ∧ strandGenSeqEnd Y ops = W ∧
      T (wordMorph θ Y ops) = wordMorph θ (Y.withRedStrands R) (ops.map (.withRedStrands R)))
    {ops : List (StrandGenOp P)} (h : IsBlockWord blk ops) (hW : strandGenSeqEnd Y ops = W)
    (hspan : wordMorph θ Y ops ∈ Submodule.span S (wordMorph θ Y '' Q)) :
    T (wordMorph θ Y ops) = wordMorph θ (Y.withRedStrands R) (ops.map (.withRedStrands R)) := by
  let Φ := polyRepHom θ (Y.withRedStrands R) (W.withRedStrands R)
  have hle : Submodule.span S (wordMorph θ Y '' Q) ≤
      (klrwHom θ (Y.withRedStrands R) (W.withRedStrands R)).comap T ⊓
        LinearMap.eqLocus (Φ ∘ₗ T) (polyRepHom θ Y W) := by
    rw [Submodule.span_le]
    rintro _ ⟨ops, hops, rfl⟩
    obtain ⟨h, hW, hT⟩ := hQ ops hops
    exact ⟨Submodule.mem_comap.2 (hT ▸ wordMorph_withRedStrands_mem_klrwHom R hW),
      (congrArg Φ hT).trans (polyRepHom_wordMorph_withRedStrands θ R hred h hW)⟩
  exact polyRepHom_injOn_klrwHom hθ _ _ (hle hspan).1 (wordMorph_withRedStrands_mem_klrwHom R hW)
    ((hle hspan).2.trans (polyRepHom_wordMorph_withRedStrands θ R hred h hW).symm)

variable {α : Type*} [PartialOrder α] {blk : Fin P.numStrands → α}

/-- **Diagrams inside the blocks do not see the red labels.** Over a domain with nondegenerate
parameters, let every red strand of `Y` be alone in its block. Then there is a linear map to the
algebra with the red labels `R` that sends every word from `Y` to `W` inside the blocks to the same
word. So every linear relation between these words holds for all red labels. -/
theorem exists_linearMap_wordMorph_withRedStrands [IsDomain S] (hθ : θ.IsNondegenerate)
    (hblk : Monotone blk) {Y : KLRWObject P}
    (hred : ∀ p q, (Y.strandSeq p).color = .red → blk p = blk q → p = q) (W : KLRWObject P) :
    ∃ T : KLRWAlg θ P →ₗ[S] KLRWAlg θ (P.withRedStrands R), ∀ ops : List (StrandGenOp P),
      IsBlockWord blk ops → strandGenSeqEnd Y ops = W → T (wordMorph θ Y ops) =
        wordMorph θ (Y.withRedStrands R) (ops.map (.withRedStrands R)) := by
  let T : KLRWAlg θ P →ₗ[S] KLRWAlg θ (P.withRedStrands R) :=
    (conormalBasis θ Y W).constr S (fun i => wordMorph θ (Y.withRedStrands R)
      ((conormalIndexWord i.1).map (.withRedStrands R))) ∘ₗ homProj θ Y W
  let := linearOrderOfFintype V
  refine ⟨T, fun ops h hW => apply_wordMorph_eq_of_mem_span_of_linearOrder hθ hred ?_ h hW
    (wordMorph_mem_span_conormalIndexWord h hW)⟩
  rintro _ ⟨i, hi, rfl⟩
  have hb := coe_conormalBasis_eq_wordMorph (θ := θ) ⟨i, hi.1⟩
  refine ⟨isBlockWord_conormalIndexWord hblk hi,
    strandGenSeqEnd_reverse_map_cross_append hi.1.2.2.1 _, ?_⟩
  rw [← hb]
  exact (congrArg ((conormalBasis θ Y W).constr S _)
    (homProj_of_mem (conormalBasis θ Y W ⟨i, hi.1⟩).2)).trans
      ((conormalBasis θ Y W).constr_basis S _ ⟨i, hi.1⟩)

end Comparison

end KLRW
