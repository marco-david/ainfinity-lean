/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.BlockSpan
public import KLRW.Certificate.FamilyBlocks
public import KLRW.Certificate.HomotopySoundness

/-! # Soundness of the check of a family witness

`KLRW/Certificate/Family.lean` defines the witnesses for a family of states
(`KLRW.Certificate.RawFamilyWitness`) and their check `KLRW.Certificate.checkFamilyWitness`. This
file proves that a checked family witness gives a contracting homotopy of the complex of
morphisms from every state of the family into the complex of the certificate.

## The proof

Let `blk` be the block of a position (`blockOfFin`), and let `Y` be a state of the family. For
each summand `a`, with the object `X_a`, the map `familyHomotopyAt` on the morphisms from `Y` to
`X_a` sends `u ; ψ_{\bar s}` to `u ; H(a, σ)` for every diagram `u` inside the blocks and every
shuffle `σ` (`KLRW.exists_linearMap_of_shuffles`), where `H(a, σ)` is the image of the entry of
the generator `(a, σ)` (`familyImage`). The homotopy `familyHomotopy` is their sum over the
summands. Write `D` for the differential, `G` for the composition with the idempotents of the
summands (the identity of the complex) and `h` for `familyHomotopy`. The identity
`D h + h D = G` is linear, so it suffices to check it on the products
`u ; ψ_{\bar s}` at a summand `a`, which span (`KLRW.klrwHom_le_span_shuffleMorph_mul`). The
source of `σ` is then in the family (`contains_of_mem_blockIndexSet`), so the generator `(a, σ)`
is found by the check (`mem_generators`), and its two equations give

* `D (h (u ; ψ_{\bar s})) = u ; D H(a, σ)`, and
* `h (D (u ; ψ_{\bar s})) = Σ_j c_j h ((u ; β_j) ; ψ_{\bar s_j}) = Σ_j c_j (u ; β_j) ; H(b_j, σ_j)`,
  because the diagram `u ; β_j` is again inside the blocks (`KLRW.mul_mem_blockHom`);

their sum is `u ; (D H(a, σ) + Σ_j c_j β_j ; H(b_j, σ_j)) = u ; G ψ_{\bar s} = G (u ; ψ_{\bar s})`.

## Main definitions

* `KLRW.Certificate.blockOfFin`: the blocks of a family as a monotone function on the positions.
* `KLRW.Certificate.familyHomotopy`: the homotopy of a checked family witness at a state.

## Main statements

* `KLRW.Certificate.exists_shuffle_of_isGeneratorRaw`, `KLRW.Certificate.mem_generators`: a word
  that passes the test of a generator is the normal word of a shuffle, and the enumeration of the
  check finds every shuffle whose source is in the family.
* `KLRW.Certificate.hasContractingHomotopy_of_checkFamilyWitness`: **soundness**.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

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
/-- The blocks of the source of a shuffle are sublists of its target. -/
theorem blocksSublist_shuffleSource {X : KLRWObject P} {σ : Equiv.Perm (Fin P.numStrands)}
    (hσ : σ ∈ shuffleSet (blockOfFin blocks) X) :
    BlocksSublist blocks (shuffleSource X σ).toList X.toList := by
  let g : ℕ → ℕ := fun p => if h : p < P.numStrands then (σ⁻¹ ⟨p, h⟩).val else 0
  have hZ : (shuffleSource X σ).toList.map some =
      (List.range P.numStrands).map ((X.toList[·]?) ∘ g) := by
    rw [List.map_some_eq_map_range_getElem?, KLRWObject.length_toList]
    exact List.map_congr_left fun p hp => by
      simpa only [g, Function.comp_apply, List.mem_range.1 hp, ↓reduceDIte] using
        getElem?_toList_shuffleSource hσ ⟨p, List.mem_range.1 hp⟩
  refine blocksSublist_of_map (Option.some_injective _) ?_
  rw [hZ, List.map_some_eq_map_range_getElem?, KLRWObject.length_toList]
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

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- **The family is closed under the diagrams inside the blocks.** If there is a basis element
inside the blocks from `Z` to `Y` and `Y` is in the family, then so is `Z`. -/
theorem contains_of_mem_blockIndexSet {Y Z : KLRWObject P} (hY : fam.contains Y.toList = true)
    {j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hj : j ∈ blockIndexSet (blockOfFin fam.blocks) Z Y) : fam.contains Z.toList = true := by
  have hb := hj.1.1.blk_adjLeft_eq_blk_adjRight (monotone_blockOfFin fam.blocks) hj.2
  have hYZ : blocksPerm fam.blocks Y.toList Z.toList = true := by
    rw [← hj.1.2.2.1, ← endState_map_cross_toList]
    refine blocksPerm_endState_map_cross _ fun k hk => ?_
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
    exact hb k' hk'
  simp only [RawFamilyWitness.contains, Bool.and_eq_true, beq_iff_eq,
    KLRWObject.length_toList] at hY ⊢
  exact ⟨hY.1, blocksPerm_trans (blocksPerm_symm hYZ) hY.2⟩

end Shuffles

/-! ## Raw families from different states -/

section Interp

/-- The summands of the complex of a checked certificate have decidable equality: they are the
indices of the summands of the certificate. -/
instance (hcert : cert.check θ P = true) :
    DecidableEq (cert.toIdempotentSumComplexOfCheck θ P hcert).ι :=
  inferInstanceAs (DecidableEq (Fin cert.summands.length))

variable {hcert : cert.check θ P = true}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- Composing a raw family after a raw element `u` from `Z` to `Z'` is precomposition with the
morphism given by `u`. -/
lemma RawVec.toHomFrom_precomp_of_val {Z Z' : KLRWObject P} {u : RawElt S V numRed}
    {U : KLRWCat.of θ Z ⟶ KLRWCat.of θ Z'} (hU : U.val = RawElt.interp θ P u)
    (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Z (RawVec.precomp u x) =
      homPrecomp S U (RawVec.toHomFrom hcert Z' x) := by
  induction x with
  | nil => rw [RawVec.precomp, List.map_nil, RawVec.toHomFrom_nil, RawVec.toHomFrom_nil, map_zero]
  | cons t x ih =>
    rw [RawVec.precomp, List.map_cons, RawVec.toHomFrom_cons, ← RawVec.precomp, ih,
      RawVec.toHomFrom_cons t x, map_add]
    congr 1
    refine RawVec.homFrom_ext fun a => ?_
    rw [homPrecomp_apply, KLRWCat.comp_val, RawVec.toHomFrom_singleton_apply_val,
      RawVec.toHomFrom_singleton_apply_val, RawElt.interp_comp, ← hU]
    split_ifs
    · rw [mul_assoc _ (idemMorph θ Z'), idemMorph_mul_of_mem _ U.2, mul_assoc, mul_assoc,
        mul_assoc, mul_idemMorph_of_mem _ U.2]
    · rw [zero_mul]

/-- A raw family with one element, which is a morphism into the summand `a`, is a family with one
nonzero entry. -/
lemma RawVec.toHomFrom_singleton_eq_single {Z : KLRWObject P} (a : (𝕋).ι)
    {r : RawElt S V numRed} {m : KLRWAlg θ P} (hm : m ∈ klrwHom θ Z ((𝕋).obj a).toKLRWObject)
    (hr : RawElt.interp θ P r = m) :
    RawVec.toHomFrom hcert Z [(Fin.val (n := cert.summands.length) a, r)] =
      Pi.single (M := fun b => KLRWCat.of θ Z ⟶ (𝕋).obj b) a ⟨m, hm⟩ := by
  refine RawVec.homFrom_ext fun b => ?_
  rw [RawVec.toHomFrom_singleton_apply_val]
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, Pi.single_eq_same, hr, idemMorph_mul_of_mem _ hm,
      mul_idemMorph_of_mem _ hm]
  · rw [ite_eq_right fun e => h (Fin.ext e), Pi.single_eq_of_ne (Ne.symm h)]
    rfl

end Interp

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
  refine LinearMap.ext fun x => ?_
  have hx : x.1 ∈ (LinearMap.eqLocus F G).map (klrwHom θ Y X).subtype := by
    refine Submodule.span_le.2 ?_ (klrwHom_le_span_shuffleMorph_mul θ hblk X Y x.2)
    rintro _ ⟨σ, hσ, ds, b, hj, rfl⟩
    exact ⟨⟨_, mul_mem_klrwHom (blockHom_le_klrwHom θ blk _ _
      (conormalMorph_mem_blockHom hblk hj)) (shuffleMorph_mem_klrwHom θ _ σ)⟩,
      h σ hσ ds b hj _ rfl, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hx
  exact Subtype.ext hyx ▸ hy

end Ext

/-! ## Reading off the check -/

section Check

variable {hcert : cert.check θ P = true}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {blocks : List ℕ}

omit [Fintype V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- What `checkFamilyTerm` tests: the summand of the term exists, its dots are at black
positions, its block word only crosses inside blocks, and its shuffle word is a generator. -/
lemma exists_of_checkFamilyTerm_raw {blocks : List ℕ} {st : List (StrandData V numRed)}
    {t : RawFamilyTerm S} (ht : checkFamilyTerm cert blocks st t = true) :
    ∃ s, cert.summands[t.tgt]? = some s ∧ (∀ p ∈ t.dots, p < st.length ∧ isRedAt st p = false) ∧
      (∀ k ∈ t.block, k + 1 < st.length ∧ blockOf blocks k = blockOf blocks (k + 1)) ∧
      isGeneratorRaw blocks s.state (t.midState st) t.shuffle = true := by
  unfold checkFamilyTerm at ht
  split at ht
  · next s hs =>
    simp only [Bool.and_eq_true, List.all_eq_true, isBlockWordRaw, decide_eq_true_eq,
      Bool.not_eq_true', beq_iff_eq] at ht
    exact ⟨s, hs, ht.1.1, ht.1.2, ht.2⟩
  · simp at ht

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- The state where the block word of a boundary term ends, for a block word of positions of
`Z`. -/
lemma RawFamilyTerm.midState_toList (Z : KLRWObject P) (t : RawFamilyTerm S)
    {bl : List (Fin (P.numStrands - 1))} (hbl : t.block = bl.map (·.val)) :
    t.midState Z.toList = (strandGenSeqEnd Z ((bl.map .cross).reverse)).toList := by
  rw [RawFamilyTerm.midState, hbl, ← List.map_reverse, endState_map_cross_toList,
    List.map_reverse]

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- A diagram in conormal form whose crossings are inside the blocks is inside the blocks. -/
lemma conormalMorph_mem_blockHom_of_blockOf {blocks : List ℕ} (Z : KLRWObject P)
    (ds : List (Fin P.numStrands)) {bl : List (Fin (P.numStrands - 1))}
    (hbl : ∀ k ∈ bl, blockOf blocks k.val = blockOf blocks (k.val + 1)) :
    conormalMorph θ Z ds bl ∈
      blockHom θ (blockOfFin blocks) Z (strandGenSeqEnd Z ((bl.map .cross).reverse)) := by
  refine wordMorph_mem_blockHom (fun k hk => hbl k ?_)
    (by rw [strandGenSeqEnd_append, strandGenSeqEnd_map_dot])
  simpa using hk

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The raw word of a boundary term is the diagram of its shuffle after its diagram inside the
blocks. -/
lemma interp_conormalWord_append_shuffle (Z X : KLRWObject P) (ds : List (Fin P.numStrands))
    (bl : List (Fin (P.numStrands - 1))) {σ : Equiv.Perm (Fin P.numStrands)}
    (hsrc : shuffleSource X σ = strandGenSeqEnd Z ((bl.map .cross).reverse)) :
    RawWord.interp θ P (conormalWord Z.toList (ds.map (·.val))
      (bl.map (·.val) ++ (normalWord σ).map (·.val))) =
      shuffleMorph θ X σ * conormalMorph θ Z ds bl := by
  rw [← List.map_append, interp_conormalWord]
  exact conormalMorph_append (by
    rw [hsrc]; simpa using strandGenSeqEnd_reverse Z ((bl.map StrandGenOp.cross).reverse)) _ ds

/-- **A checked boundary term** `c · (β ; ψ_{\bar s})` at `b`, from the state `Z`: `s` is the
normal word of a shuffle `σ` into the summand `b` whose source is where `β` ends, `β` is a
diagram inside the blocks, and the term is `c · (ψ_{\bar s} * β)`. -/
theorem exists_of_checkFamilyTerm {Z : KLRWObject P} {t : RawFamilyTerm S}
    (ht : checkFamilyTerm cert blocks Z.toList t = true) :
    ∃ (b : (𝕋).ι) (σ : Equiv.Perm (Fin P.numStrands)) (β : KLRWAlg θ P),
      Fin.val (n := cert.summands.length) b = t.tgt ∧
      σ ∈ shuffleSet (blockOfFin blocks) ((𝕋).obj b).toKLRWObject ∧
      (normalWord σ).map (·.val) = t.shuffle ∧
      (shuffleSource ((𝕋).obj b).toKLRWObject σ).toList = t.midState Z.toList ∧
      β ∈ blockHom θ (blockOfFin blocks) Z (shuffleSource ((𝕋).obj b).toKLRWObject σ) ∧
      RawWord.interp θ P (t.blockWord Z.toList) = β ∧
      RawWord.interp θ P (conormalWord Z.toList t.dots (t.block ++ t.shuffle)) =
        shuffleMorph θ ((𝕋).obj b).toKLRWObject σ * β := by
  obtain ⟨s, hs, hd, hbl, hg⟩ := exists_of_checkFamilyTerm_raw ht
  obtain ⟨htgt, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨tgt, coeff, dots, block, shuffle⟩ := t
  rw [KLRWObject.length_toList] at hd hbl
  lift dots to List (Fin P.numStrands) using fun p hp => (hd p hp).1 with ds
  lift block to List (Fin (P.numStrands - 1)) using
    fun k hk => by have := (hbl k hk).1; omega with bl
  have hmid := RawFamilyTerm.midState_toList Z ⟨tgt, coeff, ds.map (·.val), bl.map (·.val),
    shuffle⟩ rfl
  rw [hmid, ← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert ⟨tgt, htgt⟩] at hg
  obtain ⟨σ, hσ, rfl, hsrc⟩ := exists_shuffle_of_isGeneratorRaw hg
  exact ⟨⟨tgt, htgt⟩, σ, conormalMorph θ Z ds bl, rfl, hσ, rfl, by rw [hsrc, hmid],
    hsrc ▸ conormalMorph_mem_blockHom_of_blockOf Z ds fun k hk =>
      (hbl k.val (List.mem_map_of_mem hk)).2,
    interp_conormalWord Z ds bl, interp_conormalWord_append_shuffle Z _ ds bl hsrc⟩

omit [DecidableRel Γ.Adj] [DecidableEq S] in
/-- The raw word of a generator, the reversed crossings of the normal word of the shuffle `σ`
from its source, is the diagram $ψ_{\bar s}$ of the shuffle. -/
lemma interp_shuffleWord (X : KLRWObject P) (σ : Equiv.Perm (Fin P.numStrands)) :
    RawElt.interp θ P [(1, conormalWord (shuffleSource X σ).toList []
      ((normalWord σ).map (·.val)))] = shuffleMorph θ X σ := by
  have h := interp_conormalWord (θ := θ) (shuffleSource X σ) [] (normalWord σ)
  rw [List.map_nil] at h
  rw [RawElt.interp_singleton, one_smul, h]
  rfl

/-- **The equations of a checked entry**, for the generator of the shuffle `σ` into the summand
`a`: the boundary terms are checked, the differential of the generator is its boundary, and
`D (image) + Σ_j c_j · (β_j ; H(b_j, σ_j))` is the generator composed with the idempotent. -/
theorem familyEntry_equations {fam : RawFamilyWitness S V numRed} {a : (𝕋).ι}
    {σ : Equiv.Perm (Fin P.numStrands)} {e : RawFamilyEntry S V numRed}
    (hsrc : e.src = Fin.val (n := cert.summands.length) a)
    (hword : e.word = (normalWord σ).map (·.val))
    (he : checkFamilyEntry θ P cert fam
      cert.summands[Fin.val (n := cert.summands.length) a].state e = true) :
    (∀ t ∈ e.boundary, checkFamilyTerm cert fam.blocks
      (shuffleSource ((𝕋).obj a).toKLRWObject σ).toList t = true) ∧
    (𝕋).homD S _ (Pi.single (M := fun b => KLRWCat.of θ (shuffleSource _ σ) ⟶ (𝕋).obj b) a
        ⟨shuffleMorph θ _ σ, shuffleMorph_mem_klrwHom θ _ σ⟩) =
      RawVec.toHomFrom hcert _ (familyBoundaryVec
        (shuffleSource ((𝕋).obj a).toKLRWObject σ).toList e.boundary) ∧
    (𝕋).homD S _ (RawVec.toHomFrom hcert (shuffleSource ((𝕋).obj a).toKLRWObject σ)
        (boundaryVec (shuffleSource ((𝕋).obj a).toKLRWObject σ).toList e.image)) +
      RawVec.toHomFrom hcert _ (e.boundary.flatMap
        (fam.termImage (shuffleSource ((𝕋).obj a).toKLRWObject σ).toList)) =
    (𝕋).homIdem S _ (Pi.single (M := fun b => KLRWCat.of θ (shuffleSource _ σ) ⟶ (𝕋).obj b) a
        ⟨shuffleMorph θ _ σ, shuffleMorph_mem_klrwHom θ _ σ⟩) := by
  have hst : endState cert.summands[Fin.val (n := cert.summands.length) a].state
      (e.word.map .cross) = (shuffleSource ((𝕋).obj a).toKLRWObject σ).toList := by
    rw [← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert, hword,
      endState_map_cross_toList]
  have hint := hword ▸ interp_shuffleWord (θ := θ) ((𝕋).obj a).toKLRWObject σ
  have hgen := RawVec.toHomFrom_singleton_eq_single (hcert := hcert) a
    (shuffleMorph_mem_klrwHom θ _ σ) hint
  rw [← hsrc] at hgen
  simp only [checkFamilyEntry, hst, Bool.and_eq_true, List.all_eq_true] at he
  obtain ⟨⟨⟨-, hbd⟩, h1⟩, h2⟩ := he
  have e1 := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert)
    (Y := shuffleSource ((𝕋).obj a).toKLRWObject σ) h1
  have e2 := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert)
    (Y := shuffleSource ((𝕋).obj a).toKLRWObject σ) h2
  rw [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyD, hgen, sub_eq_zero] at e1
  rw [RawVec.toHomFrom_sub, RawVec.toHomFrom_append, RawVec.toHomFrom_applyD,
    RawVec.toHomFrom_applyIdem, hgen, sub_eq_zero] at e2
  exact ⟨hbd, e1, e2⟩

/-- A checked family witness has a checked entry for every generator found by the
enumeration. -/
theorem exists_checkFamilyEntry {fam : RawFamilyWitness S V numRed}
    (hfam : checkFamilyWitness θ P cert fam = true) (a : (𝕋).ι) {v : List ℕ}
    (hv : v ∈ fam.generators ((𝕋).obj a).toKLRWObject.toList) :
    ∃ e, fam.entry? (Fin.val (n := cert.summands.length) a) v = some e ∧
      checkFamilyEntry θ P cert fam
        cert.summands[Fin.val (n := cert.summands.length) a].state e = true := by
  simp only [checkFamilyWitness, Bool.and_eq_true] at hfam
  have h1 := List.all_eq_true.1 hfam.2 _ (List.mem_range.2 a.2)
  rw [List.getElem?_eq_getElem a.2, List.all_eq_true] at h1
  rw [cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert] at hv
  have h2 := h1 _ hv
  cases he : fam.entry? (Fin.val (n := cert.summands.length) a) v with
  | none => simp [he] at h2
  | some en => exact ⟨en, rfl, by simpa [he] using h2⟩

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawFamilyWitness.entry?_spec {fam : RawFamilyWitness S V numRed} {a : ℕ}
    {v : List ℕ} {en : RawFamilyEntry S V numRed} (h : fam.entry? a v = some en) :
    en.src = a ∧ en.word = v := by
  have hp := List.find?_some h
  simpa using hp

/-- The sizes of the blocks of a checked family witness add up to the number of strands. -/
lemma sum_blocks_of_checkFamilyWitness {fam : RawFamilyWitness S V numRed}
    (hfam : checkFamilyWitness θ P cert fam = true) : fam.blocks.sum = P.numStrands := by
  simp only [checkFamilyWitness, Bool.and_eq_true, beq_iff_eq] at hfam
  rw [hfam.1.2, RawState.length_eq_of_isValid hfam.1.1]

end Check

/-! ## The homotopy -/

section Homotopy

variable (hcert : cert.check θ P = true) (fam : RawFamilyWitness S V numRed)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

omit [DecidableEq S] in
variable (θ) in
/-- Precomposition with the morphisms from `Y` to `Z`, on the families of morphisms from `Z` into
the summands of `T`, as a bilinear map. -/
noncomputable def precompBilin (T : IdempotentSumComplex (KLRWCat θ P)) (Y Z : KLRWObject P) :
    klrwHom θ Y Z →ₗ[S] T.HomFrom (KLRWCat.of θ Z) →ₗ[S] T.HomFrom (KLRWCat.of θ Y) :=
  LinearMap.mk₂ S (fun u z => homPrecomp S (Z := KLRWCat.of θ Y) (Y := KLRWCat.of θ Z) u z)
    (fun _ _ _ => homPrecomp_add _ _ _) (fun _ _ _ => homPrecomp_smul _ _ _)
    (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)

/-- The value `H(a, σ)` of the homotopy of a family witness on the shuffle `σ` into the summand
`a`: the family of morphisms from the source of `σ` of the image of the entry of the generator
`(a, σ)`. -/
noncomputable def familyImage (a : (𝕋).ι) (σ : Equiv.Perm (Fin P.numStrands)) :
    (𝕋).HomFrom (KLRWCat.of θ (shuffleSource ((𝕋).obj a).toKLRWObject σ)) :=
  RawVec.toHomFrom hcert _ (boundaryVec (shuffleSource ((𝕋).obj a).toKLRWObject σ).toList
    (fam.imageTerms (Fin.val (n := cert.summands.length) a) ((normalWord σ).map (·.val))))

/-- There is a linear map on the morphisms from `Y` to the summand `a` that sends
`u ; ψ_{\bar s}` to `u ; H(a, σ)`, for `u` inside the blocks and `σ` a shuffle with the normal
word `s`. -/
lemma exists_familyHomotopyAt (Y : KLRWObject P) (a : (𝕋).ι) :
    ∃ E : klrwHom θ Y ((𝕋).obj a).toKLRWObject →ₗ[S] (𝕋).HomFrom (KLRWCat.of θ Y),
      ∀ (σ : shuffleSet (blockOfFin fam.blocks) ((𝕋).obj a).toKLRWObject)
        (u : klrwHom θ Y (shuffleSource ((𝕋).obj a).toKLRWObject σ.1)),
        (u : KLRWAlg θ P) ∈ blockHom θ (blockOfFin fam.blocks) Y
          (shuffleSource ((𝕋).obj a).toKLRWObject σ.1) →
        ∀ x : klrwHom θ Y ((𝕋).obj a).toKLRWObject,
          (x : KLRWAlg θ P) = shuffleMorph θ ((𝕋).obj a).toKLRWObject σ.1 * u →
          E x = homPrecomp S (Z := KLRWCat.of θ Y) u
            (familyImage hcert fam a σ.1) :=
  exists_linearMap_of_shuffles θ (monotone_blockOfFin fam.blocks) _ Y
    (N := fun Z => (𝕋).HomFrom (KLRWCat.of θ Z)) (precompBilin θ (𝕋) Y)
    fun σ => familyImage hcert fam a σ.1

/-- The homotopy of a family witness on the morphisms from `Y` to the summand `a`: the linear
map that sends `u ; ψ_{\bar s}` to `u ; H(a, σ)` for every diagram `u` inside the blocks and
every shuffle `σ` with the normal word `s`. -/
noncomputable def familyHomotopyAt (Y : KLRWObject P) (a : (𝕋).ι) :
    klrwHom θ Y ((𝕋).obj a).toKLRWObject →ₗ[S] (𝕋).HomFrom (KLRWCat.of θ Y) :=
  (exists_familyHomotopyAt hcert fam Y a).choose

lemma familyHomotopyAt_apply {Y : KLRWObject P} {a : (𝕋).ι}
    (σ : shuffleSet (blockOfFin fam.blocks) ((𝕋).obj a).toKLRWObject)
    (u : klrwHom θ Y (shuffleSource ((𝕋).obj a).toKLRWObject σ.1))
    (hu : (u : KLRWAlg θ P) ∈ blockHom θ (blockOfFin fam.blocks) Y
      (shuffleSource ((𝕋).obj a).toKLRWObject σ.1))
    (x : klrwHom θ Y ((𝕋).obj a).toKLRWObject)
    (hx : (x : KLRWAlg θ P) = shuffleMorph θ ((𝕋).obj a).toKLRWObject σ.1 * u) :
    familyHomotopyAt hcert fam Y a x = homPrecomp S
      (Z := KLRWCat.of θ Y) u (familyImage hcert fam a σ.1) :=
  (exists_familyHomotopyAt hcert fam Y a).choose_spec σ u hu x hx

/-- **The homotopy of a family witness** at the state `Y`: the sum over the summands `a` of the
maps `familyHomotopyAt` on the entries at `a`. -/
noncomputable def familyHomotopy (Y : KLRWObject P) :
    (𝕋).HomFrom (KLRWCat.of θ Y) →ₗ[S] (𝕋).HomFrom (KLRWCat.of θ Y) :=
  ∑ a, (familyHomotopyAt hcert fam Y a).comp (LinearMap.proj a)

lemma familyHomotopy_single (Y : KLRWObject P) (a : (𝕋).ι)
    (x : KLRWCat.of θ Y ⟶ (𝕋).obj a) :
    familyHomotopy hcert fam Y (Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x) =
      familyHomotopyAt hcert fam Y a x := by
  rw [familyHomotopy, LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

variable {hcert fam}

/-- The homotopy on a boundary term `c · (β ; ψ_{\bar s})` at `b`, composed after a diagram `u`
inside the blocks: `c · ((u ; β) ; H(b, σ))`. -/
theorem familyHomotopy_homPrecomp_term {Y Z : KLRWObject P} (U : KLRWCat.of θ Y ⟶ KLRWCat.of θ Z)
    (hU : U.val ∈ blockHom θ (blockOfFin fam.blocks) Y Z) {t : RawFamilyTerm S}
    (ht : checkFamilyTerm cert fam.blocks Z.toList t = true) :
    familyHomotopy hcert fam Y
        (homPrecomp S U (RawVec.toHomFrom hcert Z (familyBoundaryVec Z.toList [t]))) =
      homPrecomp S U (RawVec.toHomFrom hcert Z (fam.termImage Z.toList t)) := by
  obtain ⟨b, σ, β, hb, hσ, hsh, hmid, hβ, hβi, hti⟩ := exists_of_checkFamilyTerm (hcert := hcert) ht
  have hβk := blockHom_le_klrwHom θ _ _ _ hβ
  have hm := mul_mem_klrwHom hβk (shuffleMorph_mem_klrwHom θ _ σ)
  have e1 : RawVec.toHomFrom hcert Z (familyBoundaryVec Z.toList [t]) =
      t.coeff • Pi.single (M := fun b => KLRWCat.of θ Z ⟶ (𝕋).obj b) b ⟨_, hm⟩ := by
    rw [familyBoundaryVec, List.map_singleton, ← hb, RawVec.toHomFrom_singleton_eq_single b
      (Submodule.smul_mem _ t.coeff hm) (by rw [RawElt.interp_singleton, hti]),
      ← Pi.single_smul]
    rfl
  have hu : β * U.val ∈ klrwHom θ Y (shuffleSource ((𝕋).obj b).toKLRWObject σ) :=
    mul_mem_klrwHom U.2 hβk
  rw [e1, map_smul, map_smul, homPrecomp_single, familyHomotopy_single,
    familyHomotopyAt_apply hcert fam ⟨σ, hσ⟩ ⟨_, hu⟩ (mul_mem_blockHom hU hβ) _
      (by rw [KLRWCat.comp_val, mul_assoc]),
    RawFamilyWitness.termImage, RawVec.toHomFrom_precomp_of_val
      (U := t.coeff • (⟨β, hβk⟩ : KLRWCat.of θ Z ⟶ KLRWCat.of θ _))
      (by rw [RawElt.interp_singleton, hβi]; rfl),
    ← hmid, ← hsh, ← hb, homPrecomp_smul, map_smul, homPrecomp_homPrecomp]
  rfl

/-- The homotopy on the boundary of a generator, composed after a diagram `u` inside the
blocks. -/
theorem familyHomotopy_homPrecomp_boundary {Y Z : KLRWObject P}
    (U : KLRWCat.of θ Y ⟶ KLRWCat.of θ Z) (hU : U.val ∈ blockHom θ (blockOfFin fam.blocks) Y Z)
    {bd : List (RawFamilyTerm S)}
    (hbd : ∀ t ∈ bd, checkFamilyTerm cert fam.blocks Z.toList t = true) :
    familyHomotopy hcert fam Y
        (homPrecomp S U (RawVec.toHomFrom hcert Z (familyBoundaryVec Z.toList bd))) =
      homPrecomp S U (RawVec.toHomFrom hcert Z (bd.flatMap (fam.termImage Z.toList))) := by
  induction bd with
  | nil => simp [familyBoundaryVec]
  | cons t bd ih =>
    have hc : familyBoundaryVec Z.toList (t :: bd) =
        familyBoundaryVec Z.toList [t] ++ familyBoundaryVec Z.toList bd := rfl
    rw [hc, List.flatMap_cons, RawVec.toHomFrom_append, RawVec.toHomFrom_append, map_add, map_add,
      map_add, familyHomotopy_homPrecomp_term U hU (hbd t List.mem_cons_self),
      ih fun s hs => hbd s (List.mem_cons_of_mem t hs)]

end Homotopy

/-! ## Soundness -/

section Soundness

variable {hcert : cert.check θ P = true} {fam : RawFamilyWitness S V numRed}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The value of the homotopy on a generator with an entry is the image of the entry. -/
lemma familyImage_eq_of_entry? {a : (𝕋).ι} {σ : Equiv.Perm (Fin P.numStrands)}
    {e : RawFamilyEntry S V numRed}
    (he : fam.entry? (Fin.val (n := cert.summands.length) a) ((normalWord σ).map (·.val)) =
      some e) :
    familyImage hcert fam a σ = RawVec.toHomFrom hcert _
      (boundaryVec (shuffleSource ((𝕋).obj a).toKLRWObject σ).toList e.image) := by
  rw [familyImage, RawFamilyWitness.imageTerms, he]
  rfl

/-- The identity `D h + h D = G` on a diagram `u` inside the blocks followed by a shuffle `σ`
into the summand `a`, if the generator `(a, σ)` has a checked entry. -/
theorem familyHomotopy_identity_single_of_entry {Y : KLRWObject P} {a : (𝕋).ι}
    {σ : Equiv.Perm (Fin P.numStrands)}
    (hσ : σ ∈ shuffleSet (blockOfFin fam.blocks) ((𝕋).obj a).toKLRWObject)
    {u : KLRWAlg θ P}
    (hu : u ∈ blockHom θ (blockOfFin fam.blocks) Y (shuffleSource ((𝕋).obj a).toKLRWObject σ))
    {e : RawFamilyEntry S V numRed}
    (he : fam.entry? (Fin.val (n := cert.summands.length) a) ((normalWord σ).map (·.val)) =
      some e)
    (hchk : checkFamilyEntry θ P cert fam
      cert.summands[Fin.val (n := cert.summands.length) a].state e = true)
    (x : KLRWCat.of θ Y ⟶ (𝕋).obj a)
    (hx : x.val = shuffleMorph θ ((𝕋).obj a).toKLRWObject σ * u) :
    (𝕋).homD S _ (familyHomotopy hcert fam Y
        (Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x)) +
      familyHomotopy hcert fam Y ((𝕋).homD S _
        (Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x)) =
    (𝕋).homIdem S _ (Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x) := by
  let U : KLRWCat.of θ Y ⟶ KLRWCat.of θ (shuffleSource ((𝕋).obj a).toKLRWObject σ) :=
    ⟨u, blockHom_le_klrwHom θ _ _ _ hu⟩
  obtain ⟨hsrc, hword⟩ := RawFamilyWitness.entry?_spec he
  obtain ⟨hbd, e1, e2⟩ := familyEntry_equations hsrc hword hchk
  have hx' : Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x = homPrecomp S U
      (Pi.single (M := fun b => KLRWCat.of θ _ ⟶ (𝕋).obj b) a
        ⟨shuffleMorph θ _ σ, shuffleMorph_mem_klrwHom θ _ σ⟩) := by
    rw [homPrecomp_single]
    exact congrArg _ (KLRWCat.hom_ext hx)
  have hh : familyHomotopy hcert fam Y (Pi.single a x) =
      homPrecomp S U (familyImage hcert fam a σ) := by
    rw [familyHomotopy_single]
    exact familyHomotopyAt_apply hcert fam ⟨σ, hσ⟩ ⟨_, U.2⟩ hu x hx
  rw [hh, hx',
    homD_homPrecomp, homD_homPrecomp, e1, familyHomotopy_homPrecomp_boundary U hu hbd,
    homIdem_homPrecomp, ← e2, map_add, familyImage_eq_of_entry? he]

/-- The identity `D h + h D = G` on the morphisms into the summand `a`. -/
theorem familyHomotopy_identity_single (hfam : checkFamilyWitness θ P cert fam = true)
    {Y : KLRWObject P} (hY : fam.contains Y.toList = true) (a : (𝕋).ι)
    (x : KLRWCat.of θ Y ⟶ (𝕋).obj a) :
    (𝕋).homD S _ (familyHomotopy hcert fam Y
        (Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x)) +
      familyHomotopy hcert fam Y ((𝕋).homD S _
        (Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x)) =
    (𝕋).homIdem S _ (Pi.single (M := fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a x) := by
  let L := LinearMap.single S (fun b => KLRWCat.of θ Y ⟶ (𝕋).obj b) a
  suffices key : ((𝕋).homD S _ ∘ₗ familyHomotopy hcert fam Y +
      familyHomotopy hcert fam Y ∘ₗ (𝕋).homD S _) ∘ₗ L = (𝕋).homIdem S _ ∘ₗ L from
    LinearMap.congr_fun key x
  refine linearMap_ext_of_shuffles (monotone_blockOfFin fam.blocks)
    fun σ hσ ds b hj x hx => ?_
  have hu := conormalMorph_mem_blockHom (θ := θ) (monotone_blockOfFin fam.blocks) hj
  obtain ⟨e, he, hchk⟩ := exists_checkFamilyEntry hfam a (mem_generators
    (sum_blocks_of_checkFamilyWitness hfam) hσ (contains_of_mem_blockIndexSet hY hj))
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, L, LinearMap.single_apply] using
    familyHomotopy_identity_single_of_entry hσ hu he hchk x hx

/-- **The homotopy identity** `D h + h D = G` for the homotopy of a checked family witness, at
a state of the family. -/
theorem familyHomotopy_homotopy (hfam : checkFamilyWitness θ P cert fam = true)
    {Y : KLRWObject P} (hY : fam.contains Y.toList = true) :
    (𝕋).homD S _ ∘ₗ familyHomotopy hcert fam Y + familyHomotopy hcert fam Y ∘ₗ (𝕋).homD S _ =
      (𝕋).homIdem S _ :=
  LinearMap.pi_ext fun a x => by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply] using
      familyHomotopy_identity_single hfam hY a x

/-- **Soundness of the check of a family witness.** If a family witness passes
`checkFamilyWitness`, then for every state `Y` of the family the complex of morphisms from `Y`
into the complex of the certificate has a contracting homotopy, hence is exact
(`CategoryTheory.IdempotentSumComplex.HasContractingHomotopy.isExactInDegree`). -/
theorem hasContractingHomotopy_of_checkFamilyWitness (hcert : cert.check θ P = true)
    {fam : RawFamilyWitness S V numRed} (hfam : checkFamilyWitness θ P cert fam = true)
    {Y : KLRWObject P} (hY : fam.contains Y.toList = true) :
    (cert.toIdempotentSumComplexOfCheck θ P hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) :=
  ⟨familyHomotopy hcert fam Y, fun z => by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply] using
      LinearMap.congr_fun (familyHomotopy_homotopy (hcert := hcert) hfam hY) z⟩

end Soundness

end KLRW.Certificate
