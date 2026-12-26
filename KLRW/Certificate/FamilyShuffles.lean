/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan
public import KLRW.Basis.Enumeration
public import KLRW.Certificate.FamilyBlocks

/-! # The shuffles of the blocks of a family

The check of a family witness (`KLRW/Certificate/Family.lean`) describes generators by raw words
and blocks by lists of sizes. This file relates them to the shuffles of `KLRW/Basis/BlockSpan.lean`.
No certificate occurs here.

## Main definitions

* `KLRW.Certificate.blockOfFin`: the blocks of a family as a monotone function on the positions.

## Main statements

* `KLRW.Certificate.exists_shuffle_of_isGeneratorRaw`, `KLRW.Certificate.mem_generators`: a word
  that passes the test of a generator is the normal word of a shuffle, and the enumeration of the
  check finds every shuffle whose source is in the family.
* `KLRW.Certificate.contains_of_mem_blockIndexSet`: a family is closed under the diagrams inside
  its blocks.
* `KLRW.Certificate.linearMap_ext_of_shuffles`: linear maps on the morphisms into an object are
  determined by the diagrams inside the blocks followed by shuffles.
-/

@[expose] public section

namespace KLRW.Certificate

open KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-! ## Blocks and shuffles -/

section Shuffles

/-- The consecutive blocks of the sizes `blocks`, as the function that sends a position to its
block. -/
def blockOfFin {n : ℕ} (blocks : List ℕ) (p : Fin n) : ℕ :=
  blockOf blocks p.val

lemma monotone_blockOfFin {n : ℕ} (blocks : List ℕ) : Monotone (blockOfFin (n := n) blocks) :=
  fun _ _ h => blockOf_mono blocks h

/-- The raw test of a shuffle: the inverse of the permutation of the word is increasing on each
block. -/
theorem isShuffleWordRaw_map_val_iff {n : ℕ} {blocks : List ℕ} (w : List (Fin (n - 1))) :
    isShuffleWordRaw blocks n (w.map (·.val)) = true ↔ ∀ p q : Fin n, p < q →
      blockOfFin blocks p = blockOfFin blocks q → (wordPerm w)⁻¹ p < (wordPerm w)⁻¹ q := by
  simp only [isShuffleWordRaw, invPermList_map_val, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  constructor
  · intro h p q hpq hb
    refine inv_lt_inv_of_forall_isLeftAscent (monotone_blockOfFin blocks) (fun k hk => ?_) hpq hb
    rcases h k.val k.2 with h' | h'
    · exact absurd hk h'
    · rwa [List.getD_ofFn _ _ (by omega), List.getD_ofFn _ _ (by omega)] at h'
  · intro h k hk
    by_cases hb : blockOf blocks k = blockOf blocks (k + 1)
    · refine .inr ?_
      rw [List.getD_ofFn _ _ (by omega), List.getD_ofFn _ _ (by omega)]
      exact h ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Fin.mk_lt_mk.2 (by omega)) hb
    · exact .inl hb

variable {blocks : List ℕ}

omit [DecidableRel Γ.Adj] in
/-- **A raw word that passes `isGeneratorRaw` is the normal word of a shuffle** into `X` with the
source `Z`. -/
theorem exists_shuffle_of_isGeneratorRaw {X Z : KLRWObject P} {v : List ℕ}
    (h : isGeneratorRaw blocks X.toList Z.toList v = true) :
    ∃ σ ∈ shuffleSet (blockOfFin blocks) X, (normalWord σ).map (·.val) = v ∧
      shuffleSource X σ = Z := by
  simp only [isGeneratorRaw, Bool.and_eq_true, KLRWObject.length_toList] at h
  obtain ⟨w, rfl, hn, hc, he⟩ := (mem_basisWords_toList_iff X Z v).1
    ((isBasisWord_iff_mem _ _ _).1 h.1)
  refine ⟨wordPerm w, ⟨(isShuffleWordRaw_map_val_iff w).1 h.2, by rwa [normalWord_wordPerm hn]⟩,
    by rw [normalWord_wordPerm hn], ?_⟩
  rw [shuffleSource, normalWord_wordPerm hn, he]

omit [DecidableRel Γ.Adj] in
/-- The strands of the source of a shuffle `σ` into `X` are those of `X`, read through `σ⁻¹`. -/
lemma getElem?_toList_shuffleSource {X : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)}
    (hσ : σ ∈ shuffleSet (blockOfFin blocks) X) (p : Fin P.numStrands) :
    (shuffleSource X σ).toList[p.val]? = X.toList[(σ⁻¹ p).val]? := by
  rw [KLRWObject.getElem?_toList_fin, KLRWObject.getElem?_toList_fin, strandSeq_shuffleSource hσ]
  rfl

omit [DecidableRel Γ.Adj] in
/-- The list of strands of the source of a shuffle `σ` into `X`, read from the strands of `X`
through a function `g` on all numbers that extends `σ⁻¹`. -/
lemma map_some_toList_shuffleSource {X : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)}
    (hσ : σ ∈ shuffleSet (blockOfFin blocks) X) {g : ℕ → ℕ}
    (hg : ∀ p : Fin P.numStrands, g p = (σ⁻¹ p).val) :
    (shuffleSource X σ).toList.map some =
      (List.range P.numStrands).map ((X.toList[·]?) ∘ g) := by
  rw [List.map_some_eq_map_range_getElem?, KLRWObject.length_toList]
  refine List.map_congr_left fun p hp => ?_
  exact (getElem?_toList_shuffleSource hσ ⟨p, List.mem_range.1 hp⟩).trans
    (congrArg (X.toList[·]?) (hg ⟨p, List.mem_range.1 hp⟩).symm)

omit [DecidableRel Γ.Adj] in
/-- The blocks of the source of a shuffle are sublists of its target. -/
theorem blocksSublist_shuffleSource {X : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)}
    (hσ : σ ∈ shuffleSet (blockOfFin blocks) X) :
    BlocksSublist blocks (shuffleSource X σ).toList X.toList := by
  let g : ℕ → ℕ := fun p => if h : p < P.numStrands then (σ⁻¹ ⟨p, h⟩).val else 0
  refine blocksSublist_of_map (Option.some_injective _) ?_
  rw [map_some_toList_shuffleSource hσ (g := g) fun p => dite_eq_left p.2,
    List.map_some_eq_map_range_getElem?, KLRWObject.length_toList]
  refine blocksSublist_map_range _ blocks g _ _ (fun p q hpq hq hb => ?_) fun p hp => ?_
  · simp only [g, hq, show p < P.numStrands by omega, ↓reduceDIte]
    exact hσ.1 ⟨p, by omega⟩ ⟨q, hq⟩ (Fin.mk_lt_mk.2 hpq) hb
  · simp only [g, hp, ↓reduceDIte]
    exact (σ⁻¹ _).2

variable {fam : RawFamilyWitness S V numRed}

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- **Completeness of the enumeration.** Every shuffle into the state of a summand whose source
is in the family is found by `RawFamilyWitness.generators`. -/
theorem mem_generators (hlen : fam.blocks.sum = P.numStrands) {X : KLRWObject P}
    {σ : Equiv.Perm (Fin P.numStrands)} (hσ : σ ∈ shuffleSet (blockOfFin fam.blocks) X)
    (hZ : fam.contains (shuffleSource X σ).toList = true) :
    (normalWord σ).map (·.val) ∈ fam.generators X.toList := by
  simp only [RawFamilyWitness.contains, Bool.and_eq_true, beq_iff_eq] at hZ
  refine List.mem_flatMap.2 ⟨_, List.mem_dedup.2 (mem_blockCandidates _ _ _ _ (by simp [hlen])
    hZ.2 (blocksSublist_shuffleSource hσ)), List.mem_filter.2 ⟨?_, ?_⟩⟩
  · exact (mem_basisWords_toList_iff _ _ _).2 ⟨_, rfl, isNormalWord_normalWord σ, hσ.2, rfl⟩
  · rw [KLRWObject.length_toList, isShuffleWordRaw_map_val_iff, wordPerm_normalWord]
    exact hσ.1

omit [DecidableRel Γ.Adj] in
/-- If there is a basis element inside the blocks from `Z` to `Y`, the two states have the same
strands in each block. -/
lemma blocksPerm_of_mem_blockIndexSet {Y Z : KLRWObject P}
    {j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hj : j ∈ blockIndexSet (blockOfFin blocks) Z Y) :
    blocksPerm blocks Y.toList Z.toList = true := by
  rw [← hj.1.2.2.1, ← endState_map_cross_toList]
  refine blocksPerm_endState_map_cross _ fun k hk => ?_
  obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
  exact hj.1.1.blk_adjLeft_eq_blk_adjRight (monotone_blockOfFin blocks) hj.2 k' hk'

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- **The family is closed under the diagrams inside the blocks.** If there is a basis element
inside the blocks from `Z` to `Y` and `Y` is in the family, then so is `Z`. -/
theorem contains_of_mem_blockIndexSet {Y Z : KLRWObject P} (hY : fam.contains Y.toList = true)
    {j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hj : j ∈ blockIndexSet (blockOfFin fam.blocks) Z Y) : fam.contains Z.toList = true := by
  simp only [RawFamilyWitness.contains, Bool.and_eq_true, beq_iff_eq,
    KLRWObject.length_toList] at hY ⊢
  exact ⟨hY.1, blocksPerm_trans (blocksPerm_symm (blocksPerm_of_mem_blockIndexSet hj)) hY.2⟩

end Shuffles

/-! ## Linear maps on the morphisms into an object, given on shuffles -/

section Ext

variable {α : Type*} [PartialOrder α] {blk : Fin P.numStrands → α}

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- Two linear maps on the morphisms from `Y` to `X` agree if they agree on the diagrams inside
the blocks followed by shuffles. -/
theorem linearMap_ext_of_shuffles (hblk : Monotone blk) {X Y : KLRWObject P} {M : Type*}
    [AddCommGroup M] [Module S M] {F G : klrwHom θ Y X →ₗ[S] M}
    (h : ∀ σ ∈ shuffleSet blk X, ∀ (ds : List (Fin P.numStrands))
      (b : List (Fin (P.numStrands - 1))),
      ((fun p => ds.count p), b) ∈ blockIndexSet blk (shuffleSource X σ) Y →
      ∀ x : klrwHom θ Y X, (x : KLRWAlg θ P) = shuffleMorph θ X σ * conormalMorph θ Y ds b →
        F x = G x) : F = G := by
  refine LinearMap.ext fun x => linearMap_apply_eq_of_mem_span ?_ x
    (klrwHom_le_span_shuffleMorph_mul θ hblk X Y x.2)
  rintro _ ⟨σ, hσ, ds, b, hj, rfl⟩
  exact ⟨mul_mem_klrwHom (blockHom_le_klrwHom θ blk _ _ (conormalMorph_mem_blockHom hblk hj))
    (shuffleMorph_mem_klrwHom θ _ σ), h σ hσ ds b hj _ rfl⟩

end Ext

end KLRW.Certificate
