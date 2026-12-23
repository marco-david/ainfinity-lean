/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockBasis
public import KLRW.Basis.BlockIndex

/-! # The diagrams inside the blocks

Let the positions be cut into consecutive blocks by a monotone function `blk`. The diagrams that
only cross strands inside a block (`KLRW.blockHom`) are closed under composition. By the
spanning argument of the basis theorem, applied to words inside the blocks, they are spanned by
the diagrams $ψ_{\bar b}\, y^a$ with `b` the normal word of a permutation that preserves the
blocks. With the block form of the basis (`KLRW.blockBasis`) this gives the decomposition that a
witness for a family of states uses: every morphism from `Y` to `X` is, in exactly one way, a sum
of diagrams inside the blocks of `Y` followed by the diagrams of the shuffles into `X`
(`KLRW.shuffleMorph`). So a map on the morphisms into `X` that commutes with the diagrams inside
the blocks can be prescribed on the shuffles (`KLRW.exists_linearMap_of_shuffles`).

## Main definitions

* `KLRW.IsBlockWord blk ops`: every crossing of the word `ops` is inside a block.
* `KLRW.blockHom θ blk Y Z`: the span of the words inside the blocks from `Y` to `Z`.
* `KLRW.shuffleSource X σ`, `KLRW.shuffleMorph θ X σ`: the object from which the shuffle `σ`
  goes to `X`, and its diagram.

## Main results

* `KLRW.mul_mem_blockHom`: the diagrams inside the blocks are closed under composition.
* `KLRW.wordMorph_mem_of_forall_unop_flip_mem`: a submodule that contains the reflected normal
  diagrams with crossings in a set `K` contains the words with crossings in `K`.
* `KLRW.blockHom_eq_span_conormalMorph`: they are spanned by the diagrams in normal form.
* `KLRW.shuffleMorph_mul_conormalMorph`: an element of `KLRW.blockBasis` is a diagram inside the
  blocks followed by the diagram of a shuffle.
* `KLRW.klrwHom_le_span_shuffleMorph_mul`: these products span the morphisms from `Y` to `X`.
* `KLRW.exists_linearMap_of_shuffles`: a linear map on the morphisms from `Y` to `X` with
  prescribed values on the shuffles, compatible with the diagrams inside the blocks.
* `KLRW.exists_linearMap_shuffleMorph_mul`: a linear functional on the algebra that is a given
  functional on the diagrams inside the blocks followed by one shuffle, and zero on the other
  shuffles.

## Proof

A word inside the blocks only crosses at the positions `k` with
`blk (adjLeft k) = blk (adjRight k)`. The spanning argument relative to this set of crossings
(`KLRW.wordMorph_mem_span_normalMorph_of_crossingsIn`), applied to the reflected word, writes it
as a combination of normal diagrams whose words cross only inside the blocks; reflecting back
gives the diagrams in normal form inside the blocks. The products with the shuffles are the
elements of `KLRW.blockBasis`, by the uniqueness of the factorization into a permutation of the
blocks and a shuffle, so `KLRW.exists_linearMap_of_shuffles` defines the map on this basis.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}
variable {α : Type*} [PartialOrder α] (blk : Fin P.numStrands → α)

/-- A word inside the blocks: every crossing of the word crosses two positions of the same
block. This is `KLRW.CrossingsIn` for the set of crossings inside the blocks, so that the
lemmas about `CrossingsIn` apply. -/
abbrev IsBlockWord (ops : List (StrandGenOp P)) : Prop :=
  CrossingsIn {k | blk (adjLeft k) = blk (adjRight k)} ops

/-- The diagrams inside the blocks from `Y` to `Z`: the span of the words that start at `Y`, end
at `Z` and only cross strands inside a block. -/
def blockHom (Y Z : KLRWObject P) : Submodule S (KLRWAlg θ P) :=
  Submodule.span S {x | ∃ ops : List (StrandGenOp P), IsBlockWord blk ops ∧
    strandGenSeqEnd Y ops = Z ∧ x = wordMorph θ Y ops}

/-- The object from which the shuffle `σ` goes to `X`: the object that the normal word of `σ`
makes from `X`. -/
noncomputable abbrev shuffleSource (X : KLRWObject P) (σ : Equiv.Perm (Fin P.numStrands)) :
    KLRWObject P :=
  strandGenSeqEnd X ((normalWord σ).map .cross)

/-- The diagram of the shuffle `σ`, from `shuffleSource X σ` to `X`: the reversed crossings of
the normal word of `σ`, without dots. -/
noncomputable def shuffleMorph (X : KLRWObject P) (σ : Equiv.Perm (Fin P.numStrands)) :
    KLRWAlg θ P :=
  conormalMorph θ (shuffleSource X σ) [] (normalWord σ)

variable {θ blk}

/-! ## The diagrams inside the blocks -/

omit [PartialOrder α] in
lemma wordMorph_mem_blockHom {Y Z : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : IsBlockWord blk ops) (hZ : strandGenSeqEnd Y ops = Z) :
    wordMorph θ Y ops ∈ blockHom θ blk Y Z :=
  Submodule.subset_span ⟨ops, h, hZ, rfl⟩

omit [PartialOrder α] in
variable (θ blk) in
lemma blockHom_le_klrwHom (Y Z : KLRWObject P) : blockHom θ blk Y Z ≤ klrwHom θ Y Z := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨ops, -, rfl, rfl⟩
  exact wordMorph_mem_klrwHom θ Y ops

omit [PartialOrder α] in
variable (θ blk) in
lemma idemMorph_mem_blockHom (Y : KLRWObject P) : idemMorph θ Y ∈ blockHom θ blk Y Y := by
  rw [← wordMorph_nil]
  exact wordMorph_mem_blockHom crossingsIn_nil rfl

omit [PartialOrder α] in
/-- **The diagrams inside the blocks are closed under composition**: first `x`, from `Y` to `Z`,
then `y`, from `Z` to `W`. -/
theorem mul_mem_blockHom {Y Z W : KLRWObject P} {x y : KLRWAlg θ P}
    (hx : x ∈ blockHom θ blk Y Z) (hy : y ∈ blockHom θ blk Z W) :
    y * x ∈ blockHom θ blk Y W := by
  have h := Submodule.mul_mem_mul hy hx
  unfold blockHom at h
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨ops₂, h₂, hW, rfl⟩, _, ⟨ops₁, h₁, hZ, rfl⟩, rfl⟩
  change wordMorph θ Z ops₂ * wordMorph θ Y ops₁ ∈ _
  rw [wordMorph_mul_wordMorph θ Y Z hZ]
  exact wordMorph_mem_blockHom ((crossingsIn_append _ _).2 ⟨h₂, h₁⟩)
    (by rw [strandGenSeqEnd_append, hZ, hW])

/-! ## Diagrams in normal form -/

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

/-- A diagram in normal form whose word preserves the blocks is inside the blocks. -/
lemma conormalMorph_mem_blockHom (hblk : Monotone blk) {Y Z : KLRWObject P}
    {ds : List (Fin P.numStrands)} {b : List (Fin (P.numStrands - 1))}
    (hb : ((fun p => ds.count p), b) ∈ blockIndexSet blk Z Y) :
    conormalMorph θ Y ds b ∈ blockHom θ blk Y Z := by
  refine wordMorph_mem_blockHom ?_ (strandGenSeqEnd_reverse_map_cross_append hb.1.2.2.1 ds)
  simpa using hb.1.1.blk_adjLeft_eq_blk_adjRight hblk hb.2

/-- `e_Y` times a word from `Z` with crossings in `K` is a combination of the normal diagrams from
`Z` to `Y` with crossings in `K`. -/
lemma idemMorph_mul_wordMorph_mem_span_of_crossingsIn {K : Set (Fin (P.numStrands - 1))}
    {Y Z : KLRWObject P} {ops : List (StrandGenOp P)} (h : CrossingsIn K ops) :
    idemMorph θ Y * wordMorph θ Z ops ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ Z i.1 i.2) '' {i | i ∈ normalIndexSet Z Y ∧ ∀ k ∈ i.2, k ∈ K}) := by
  refine (Submodule.map_span_le (LinearMap.mulLeft S (idemMorph θ Y)) _ _).mpr ?_
    (Submodule.mem_map_of_mem (wordMorph_mem_span_normalMorph_of_crossingsIn θ Z h))
  rintro _ ⟨a, v, hv, hvK, rfl⟩
  exact idemMorph_mul_normalMorph_mem_span_image θ a hv fun _ h => ⟨h, hvK⟩

omit [PartialOrder α] in
/-- `e_Y` times a word from `Z` inside the blocks is a combination of the normal diagrams from `Z`
to `Y` whose words only cross strands inside a block. -/
lemma idemMorph_mul_wordMorph_mem_span {Y Z : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : IsBlockWord blk ops) :
    idemMorph θ Y * wordMorph θ Z ops ∈ Submodule.span S
      ((fun i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1)) =>
        normalMorph θ Z i.1 i.2) ''
        {i | i ∈ normalIndexSet Z Y ∧ ∀ k ∈ i.2, blk (adjLeft k) = blk (adjRight k)}) :=
  idemMorph_mul_wordMorph_mem_span_of_crossingsIn h

/-- **Spanning by reflected normal diagrams, relative to a set of crossings.** If a submodule `T`
contains the reflections of the normal diagrams from `Z` to `Y` with crossings in `K`, then it
contains the words from `Y` to `Z` with crossings in `K`: the reflection of such a word, cut by the
idempotent `e_Y`, is a combination of these normal diagrams. -/
lemma wordMorph_mem_of_forall_unop_flip_mem {K : Set (Fin (P.numStrands - 1))}
    {Y Z : KLRWObject P} {ops : List (StrandGenOp P)} (h : CrossingsIn K ops)
    (hZ : strandGenSeqEnd Y ops = Z) {T : Submodule S (KLRWAlg θ P)}
    (hT : ∀ i ∈ normalIndexSet Z Y, (∀ k ∈ i.2, k ∈ K) →
      (KLRWAlg.flip θ (normalMorph θ Z i.1 i.2)).unop ∈ T) : wordMorph θ Y ops ∈ T := by
  let F : KLRWAlg θ P →ₗ[S] KLRWAlg θ P :=
    (MulOpposite.opLinearEquiv S).symm.toLinearMap ∘ₗ (KLRWAlg.flip θ).toLinearMap
  have hY : strandGenSeqEnd Z ops.reverse = Y := by rw [← hZ, strandGenSeqEnd_reverse]
  have hmem : wordMorph θ Z ops.reverse ∈ klrwHom θ Z Y := hY ▸ wordMorph_mem_klrwHom θ Z _
  have hF : F (idemMorph θ Y * wordMorph θ Z ops.reverse) = wordMorph θ Y ops := by
    rw [idemMorph_mul_of_mem _ hmem]
    change (KLRWAlg.flip θ _).unop = _
    rw [KLRWAlg.flip_wordMorph, MulOpposite.unop_op, hY, List.reverse_reverse]
  rw [← hF]
  refine (Submodule.map_span_le F _ _).mpr ?_ (Submodule.mem_map_of_mem
    (idemMorph_mul_wordMorph_mem_span_of_crossingsIn (Y := Y) ((crossingsIn_reverse ops).2 h)))
  rintro _ ⟨i, ⟨hi, hK⟩, rfl⟩
  exact hT i hi hK

omit [PartialOrder α] in
/-- The reflection of a normal diagram from `Z` to `Y` whose word only crosses strands inside a
block is a diagram in normal form inside the blocks from `Y` to `Z`. -/
lemma unop_flip_normalMorph_mem_span {Y Z : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet Z Y)
    (hK : ∀ k ∈ i.2, blk (adjLeft k) = blk (adjRight k)) :
    (KLRWAlg.flip θ (normalMorph θ Z i.1 i.2)).unop ∈ Submodule.span S
      {x | ∃ (ds : List (Fin P.numStrands)) (b : List (Fin (P.numStrands - 1))),
        ((fun p => ds.count p), b) ∈ blockIndexSet blk Z Y ∧ x = conormalMorph θ Y ds b} := by
  set ds := (List.finRange P.numStrands).flatMap fun p => List.replicate (i.1 p) p
  have hds : (fun p => ds.count p) = i.1 := funext (count_flatMap_finRange_replicate i.1)
  refine Submodule.subset_span ⟨ds, i.2, ?_, ?_⟩
  · rw [hds]
    exact ⟨hi, blk_wordPerm_apply hK⟩
  · rw [conormalMorph_eq_unop_flip ds hi.2.2.1, hds]

omit [PartialOrder α] in
/-- **A word inside the blocks is a combination of diagrams in normal form inside the blocks.**
Its reflection, cut by the idempotent `e_Y`, is a combination of normal diagrams whose words
cross only inside the blocks, by the spanning argument relative to these crossings. -/
lemma wordMorph_mem_span_conormalMorph {Y Z : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : IsBlockWord blk ops) (hZ : strandGenSeqEnd Y ops = Z) :
    wordMorph θ Y ops ∈ Submodule.span S
      {x | ∃ (ds : List (Fin P.numStrands)) (b : List (Fin (P.numStrands - 1))),
        ((fun p => ds.count p), b) ∈ blockIndexSet blk Z Y ∧ x = conormalMorph θ Y ds b} :=
  wordMorph_mem_of_forall_unop_flip_mem h hZ fun _ => unop_flip_normalMorph_mem_span

/-- The word of an index inside the blocks is inside the blocks. -/
lemma isBlockWord_conormalIndexWord (hblk : Monotone blk) {X Y : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ blockIndexSet blk X Y) :
    IsBlockWord blk (conormalIndexWord i) := by
  simpa [conormalIndexWord] using hi.1.1.blk_adjLeft_eq_blk_adjRight hblk hi.2

omit [PartialOrder α] in
/-- A word from `Y` to `X` inside the blocks is a combination of the words
`KLRW.conormalIndexWord` of the indices inside the blocks. -/
lemma wordMorph_mem_span_conormalIndexWord {X Y : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : IsBlockWord blk ops) (hX : strandGenSeqEnd Y ops = X) :
    wordMorph θ Y ops ∈
      Submodule.span S (wordMorph θ Y '' (conormalIndexWord '' blockIndexSet blk X Y)) := by
  refine Submodule.span_mono ?_ (wordMorph_mem_span_conormalMorph h hX)
  rintro _ ⟨ds, b, hb, rfl⟩
  refine ⟨_, ⟨_, hb, rfl⟩, ?_⟩
  rw [← coe_conormalBasis_eq_wordMorph ⟨_, hb.1⟩, coe_conormalBasis _ fun _ => rfl]

variable (θ) in
/-- **The diagrams inside the blocks are spanned by those in normal form**: the diagrams
$ψ_{\bar b}\, y^{ds} e_Y$ with `b` the normal word of a permutation that preserves the blocks. -/
theorem blockHom_eq_span_conormalMorph (hblk : Monotone blk) (Y Z : KLRWObject P) :
    blockHom θ blk Y Z = Submodule.span S {x | ∃ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))), ((fun p => ds.count p), b) ∈ blockIndexSet blk Z Y ∧
        x = conormalMorph θ Y ds b} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨ops, h, hZ, rfl⟩
    exact wordMorph_mem_span_conormalMorph h hZ
  · rintro _ ⟨ds, b, hb, rfl⟩
    exact conormalMorph_mem_blockHom hblk hb

omit [PartialOrder α] in
/-- If there is a diagram in normal form inside the blocks from `Y` to `Z`, then `Y` and `Z`
have the same strands in each block, in some order. -/
lemma exists_perm_strandSeq_eq_of_mem_blockIndexSet {Y Z : KLRWObject P}
    {j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hj : j ∈ blockIndexSet blk Z Y) :
    ∃ π : Equiv.Perm (Fin P.numStrands), (∀ p, blk (π p) = blk p) ∧
      ∀ p, Y.strandSeq p = Z.strandSeq (π p) := by
  refine ⟨(wordPerm j.2)⁻¹, blk_inv_apply hj.2, fun p => ?_⟩
  rw [← hj.1.2.2.1, strandSeq_strandGenSeqEnd_map_cross hj.1.2.1]
  rfl

/-! ## Shuffles -/

variable (θ) in
/-- The diagram of a permutation `σ` is a morphism from `shuffleSource X σ` to `X`. -/
lemma shuffleMorph_mem_klrwHom (X : KLRWObject P) (σ : Equiv.Perm (Fin P.numStrands)) :
    shuffleMorph θ X σ ∈ klrwHom θ (shuffleSource X σ) X :=
  conormalMorph_mem_klrwHom θ rfl []

omit [PartialOrder α] in
/-- The strands of the source of a shuffle. -/
lemma strandSeq_shuffleSource {X : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)}
    (hσ : σ ∈ shuffleSet blk X) :
    (shuffleSource X σ).strandSeq = X.strandSeq ∘ ⇑σ⁻¹ := by
  rw [shuffleSource, strandSeq_strandGenSeqEnd_map_cross hσ.2, wordPerm_normalWord]

variable {Z : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)} in
omit [PartialOrder α] in
/-- A shuffle into `Z` puts the strand of `Z` at the position `p` at the position `σ p` of its
source. -/
lemma strandSeq_shuffleSource_apply (hσ : σ ∈ shuffleSet blk Z) (p : Fin P.numStrands) :
    (shuffleSource Z σ).strandSeq (σ p) = Z.strandSeq p := by
  simp [strandSeq_shuffleSource hσ]

/-- If `σ` fixes a position and its normal word never crosses two red strands, the strand at this
position does not change. -/
lemma strandSeq_shuffleSource_of_apply_eq {X : KLRWObject P}
    {σ : Equiv.Perm (Fin P.numStrands)} (hX : X.IsCrossable (normalWord σ))
    {p : Fin P.numStrands} (hσ : σ p = p) :
    (shuffleSource X σ).strandSeq p = X.strandSeq p := by
  rw [shuffleSource, strandSeq_strandGenSeqEnd_map_cross hX, wordPerm_normalWord,
    Function.comp_apply, Equiv.Perm.inv_eq_iff_eq.2 hσ.symm]

/-- The diagram of the identity shuffle is the idempotent. -/
lemma shuffleMorph_one (X : KLRWObject P) : shuffleMorph θ X 1 = idemMorph θ X := by
  simp [shuffleMorph, conormalMorph, shuffleSource, wordMorph_nil]

variable (θ) in
/-- **An element of the block form of the basis is a product**: a diagram in normal form inside
the blocks of `Y`, followed by the diagram of a shuffle into `X`. -/
theorem shuffleMorph_mul_conormalMorph (hblk : Monotone blk) {X Y : KLRWObject P}
    {σ : Equiv.Perm (Fin P.numStrands)} (hσ : σ ∈ shuffleSet blk X)
    {j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hj : j ∈ blockIndexSet blk (shuffleSource X σ) Y) {ds : List (Fin P.numStrands)}
    (hds : ∀ p, ds.count p = j.1 p) :
    shuffleMorph θ X σ * conormalMorph θ Y ds j.2 =
      (blockBasis θ X Y hblk ⟨(j.1, normalWord (wordPerm j.2 * σ)),
        mem_normalIndexSet_of_blocks hblk hσ hj⟩ : KLRWAlg θ P) := by
  obtain ⟨hβ, hσ'⟩ := blockFactor_eq (hblk := hblk)
    (π := wordPerm (normalWord (wordPerm j.2 * σ))) (by simp) hj.2 hσ.1
  rw [coe_blockBasis θ X Y hblk ⟨_, mem_normalIndexSet_of_blocks hblk hσ hj⟩ hds]
  dsimp only
  rw [hβ, hσ', normalWord_wordPerm hj.1.1, shuffleMorph, conormalMorph_append hj.1.2.2.1]

variable (θ) in
/-- **The morphisms from `Y` to `X` are spanned by the diagrams inside the blocks of `Y`
followed by the shuffles into `X`.** -/
theorem klrwHom_le_span_shuffleMorph_mul (hblk : Monotone blk) (X Y : KLRWObject P) :
    klrwHom θ Y X ≤ Submodule.span S {x | ∃ σ ∈ shuffleSet blk X,
      ∃ (ds : List (Fin P.numStrands)) (b : List (Fin (P.numStrands - 1))),
        ((fun p => ds.count p), b) ∈ blockIndexSet blk (shuffleSource X σ) Y ∧
        x = shuffleMorph θ X σ * conormalMorph θ Y ds b} := by
  intro x hx
  change (klrwHom θ Y X).subtype ⟨x, hx⟩ ∈ _
  refine Submodule.mem_comap.mp (Submodule.span_le.mpr ?_ ((blockBasis θ X Y hblk).mem_span _))
  rintro _ ⟨i, rfl⟩
  obtain ⟨⟨σ, j⟩, rfl⟩ := (normalIndexSetEquivBlocks hblk X Y).symm.surjective i
  set ds := (List.finRange P.numStrands).flatMap fun p => List.replicate (j.1.1 p) p
  have hds : (fun p => ds.count p) = j.1.1 := funext (count_flatMap_finRange_replicate j.1.1)
  refine Submodule.mem_comap.mpr (Submodule.subset_span ⟨σ.1, σ.2, ds, j.1.2,
    by rw [hds]; exact j.2, (shuffleMorph_mul_conormalMorph θ hblk σ.2 j.2
      (count_flatMap_finRange_replicate j.1.1)).symm⟩)

variable (θ) in
/-- Two linear maps on the morphisms from `Y` to `Z` that agree on the diagrams in normal form
inside the blocks agree on all diagrams inside the blocks. -/
lemma linearMap_apply_eq_of_mem_blockHom (hblk : Monotone blk) {Y Z : KLRWObject P}
    {M : Type*} [AddCommGroup M] [Module S M] {F G : klrwHom θ Y Z →ₗ[S] M}
    (h : ∀ (ds : List (Fin P.numStrands)) (b : List (Fin (P.numStrands - 1)))
      (hb : ((fun p => ds.count p), b) ∈ blockIndexSet blk Z Y),
      F ⟨_, conormalMorph_mem_klrwHom θ hb.1.2.2.1 ds⟩ =
        G ⟨_, conormalMorph_mem_klrwHom θ hb.1.2.2.1 ds⟩)
    (u : klrwHom θ Y Z) (hu : (u : KLRWAlg θ P) ∈ blockHom θ blk Y Z) : F u = G u := by
  have hle : blockHom θ blk Y Z ≤ (LinearMap.eqLocus F G).map (klrwHom θ Y Z).subtype := by
    rw [blockHom_eq_span_conormalMorph θ hblk, Submodule.span_le]
    rintro _ ⟨ds, b, hb, rfl⟩
    exact ⟨_, LinearMap.mem_eqLocus.mpr (h ds b hb), rfl⟩
  obtain ⟨u', hu', hu'u⟩ := hle hu
  obtain rfl : u' = u := Subtype.ext hu'u
  exact hu'

variable (θ) in
/-- **A map that commutes with the diagrams inside the blocks is given by its values on the
shuffles.** Let the diagrams from `Y` act on a family of modules `N` (`act`, linear in the
diagram), and choose a value `f σ` in `N (shuffleSource X σ)` for each shuffle `σ` into `X`.
Then there is a linear map `E` on the morphisms from `Y` to `X` that sends a diagram `u` inside
the blocks followed by the shuffle `σ` to `u` acting on `f σ`. -/
theorem exists_linearMap_of_shuffles (hblk : Monotone blk) (X Y : KLRWObject P)
    {N : KLRWObject P → Type*} [∀ Z, AddCommGroup (N Z)] [∀ Z, Module S (N Z)]
    (act : ∀ Z, klrwHom θ Y Z →ₗ[S] N Z →ₗ[S] N Y)
    (f : ∀ σ : shuffleSet blk X, N (shuffleSource X σ.1)) :
    ∃ E : klrwHom θ Y X →ₗ[S] N Y,
      ∀ (σ : shuffleSet blk X) (u : klrwHom θ Y (shuffleSource X σ.1)),
        (u : KLRWAlg θ P) ∈ blockHom θ blk Y (shuffleSource X σ.1) →
        ∀ x : klrwHom θ Y X, (x : KLRWAlg θ P) = shuffleMorph θ X σ.1 * u →
          E x = act _ u (f σ) := by
  let e := normalIndexSetEquivBlocks hblk X Y
  let g : (Σ σ : shuffleSet blk X, blockIndexSet blk (shuffleSource X σ.1) Y) → N Y := fun s =>
    act _ ⟨_, conormalMorph_mem_klrwHom θ s.2.2.1.2.2.1
      ((List.finRange P.numStrands).flatMap fun p => List.replicate (s.2.1.1 p) p)⟩ (f s.1)
  refine ⟨(blockBasis θ X Y hblk).constr S (g ∘ e), fun σ u hu x hx => ?_⟩
  let M : klrwHom θ Y (shuffleSource X σ.1) →ₗ[S] klrwHom θ Y X :=
    (LinearMap.mulLeft S (shuffleMorph θ X σ.1)).restrict
      fun _ hv => mul_mem_klrwHom hv (shuffleMorph_mem_klrwHom θ X σ.1)
  rw [show x = M u from Subtype.ext hx]
  refine linearMap_apply_eq_of_mem_blockHom θ hblk
    (F := (blockBasis θ X Y hblk).constr S (g ∘ e) ∘ₗ M) (G := (act _).flip (f σ))
    (fun ds b hb => ?_) u hu
  have h1 : M ⟨_, conormalMorph_mem_klrwHom θ hb.1.2.2.1 ds⟩ =
      blockBasis θ X Y hblk (e.symm ⟨σ, ⟨_, hb⟩⟩) :=
    Subtype.ext (shuffleMorph_mul_conormalMorph θ hblk σ.2 hb fun _ => rfl)
  rw [LinearMap.comp_apply, h1, Module.Basis.constr_basis, Function.comp_apply,
    Equiv.apply_symm_apply, LinearMap.flip_apply]
  exact congrArg (act _ · (f σ)) (Subtype.ext (conormalMorph_of_count_eq hb.1.2.2.1
    (count_flatMap_finRange_replicate fun p => ds.count p)))

open Classical in
/-- **Extension of a functional along a shuffle.** Let `σ₀` be a shuffle of the blocks into `X` and
`ψ` a linear functional on the KLRW algebra. There is a linear functional that sends a diagram `u`
from `Y` inside the blocks, followed by a shuffle `σ` into `X`, to `ψ u` if `σ = σ₀` and to `0`
otherwise, and that depends only on the part of an element that ends at `X`. -/
theorem exists_linearMap_shuffleMorph_mul (hblk : Monotone blk) (X Y : KLRWObject P)
    (σ₀ : Equiv.Perm (Fin P.numStrands)) (ψ : KLRWAlg θ P →ₗ[S] S) :
    ∃ φ : KLRWAlg θ P →ₗ[S] S, (∀ y, φ (idemMorph θ X * y) = φ y) ∧
      ∀ σ ∈ shuffleSet blk X, ∀ u ∈ blockHom θ blk Y (shuffleSource X σ),
        φ (shuffleMorph θ X σ * u) = if σ = σ₀ then ψ u else 0 := by
  obtain ⟨E, hE⟩ := exists_linearMap_of_shuffles θ hblk X Y (N := fun _ => S)
    (fun Z => LinearMap.mul S S ∘ₗ ψ ∘ₗ (klrwHom θ Y Z).subtype)
    (fun σ => if σ.1 = σ₀ then 1 else 0)
  refine ⟨E ∘ₗ homProj θ Y X, fun y => congrArg E (Subtype.ext ?_), fun σ hσ u hu => ?_⟩
  · change idemMorph θ X * (idemMorph θ X * y * idemMorph θ Y) =
      idemMorph θ X * (y * idemMorph θ Y)
    rw [mul_assoc, ← mul_assoc, (isIdempotentElem_idemMorph X).eq]
  · have hu' := blockHom_le_klrwHom θ blk _ _ hu
    rw [LinearMap.comp_apply,
      homProj_of_mem (mul_mem_klrwHom hu' (shuffleMorph_mem_klrwHom θ X σ)),
      hE ⟨σ, hσ⟩ ⟨u, hu'⟩ hu _ rfl]
    simp

end KLRW
