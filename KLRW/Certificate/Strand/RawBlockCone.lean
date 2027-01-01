/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.ReflectElt
public import KLRW.Certificate.RetractConeSoundness
public import KLRW.Certificate.Strand.BlockSum
public import KLRW.Certificate.Strand.RawPairBlock
public import KLRW.FreeStrand.BlockConeExistence

/-! # The test of a resolution whose blocks are built one strand at a time

The certificate gives one block for every state of a complete list of states with two red strands,
each with the raw towers of its two parts and a raw retract of their product (`RawPairBlock`), and
the components of the differential between different blocks. No exactness witness is given: the
blocks are resolutions of the standard modules by the theorem on blocks that are built one strand at
a time.

The differential of the whole complex has to satisfy the equations of a complex, and its components
between two blocks whose last parts differ by one strand have to be
`augmentation · moveElt · lift` in the lowest degree.

If only the existence of a projective resolution with the given summands is wanted, the components
between different blocks and the test of the whole complex are not needed
(`RawBlockCone.exists_projectiveResolution_of_blocks`).

## Main definitions

* `RawBlockCone P`: the blocks and the matrices between them.
* `RawBlockCone.cert`: the raw certificate of the whole complex.
* `RawBlockCone.check`: the test of the whole complex. The towers and the blocks have their own
  tests (`checkTower`, `RawPairBlock.check`).

## Main statements

* `RawBlockCone.exists_projectiveResolution`: soundness. The complex is the complex of a projective
  resolution of the cup module.
* `RawBlockCone.exists_projectiveResolution_of_blocks`: the cup module has a projective resolution
  with the summands of the blocks, if the towers and the blocks pass their tests.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening KLRWObject

/-! ## The equations of a complex -/

section IsComplex

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n : ℕ}
variable {P : KLRWStructure Γ n} [CommRing S] {θ : KLRWParams S Γ} [DecidableRel Γ.Adj]
variable [DecidableEq S]

/-- The comparison of rows for the equations of a complex: the idempotents are idempotent and
absorbed by the differential, and the differential squares to zero. -/
def RawCertificate.checkIsComplex (θ : KLRWParams S Γ) (P : KLRWStructure Γ n)
    (C : RawCertificate S V n) : Bool :=
  let e := C.idemMatrix 1
  let d := C.components
  checkRowsEq θ P C.summands [.comp e e] [.single e] &&
    (checkRowsEq θ P C.summands [.comp e d] [.single d] &&
    (checkRowsEq θ P C.summands [.comp d e] [.single d] &&
    checkRowsEq θ P C.summands [.comp d d] [.single []]))

/-- **Soundness of the test of the equations of a complex.** -/
lemma RawCertificate.isComplex_of_checkIsComplex {C : RawCertificate S V n}
    (hC : C.checkShape = true) (h : C.checkIsComplex θ P = true) : C.IsComplex θ P := by
  simp only [checkIsComplex, Bool.and_eq_true] at h
  have he (u) (hu : u ∈ C.idemMatrix 1) := tgt_lt_of_mem_idemMatrix hu
  have hd (u) (hu : u ∈ C.components) :=
    (src_lt_and_tgt_lt_of_isMapEntry (C.isMapEntry_of_checkShape hC hu)).2
  have hN := IsNumbering.fin_val C.summands.length
  exact ⟨leftMatrix_mul_eq_of_checkRowsEq Fin.isLt hN he h.1,
    leftMatrix_mul_eq_of_checkRowsEq Fin.isLt hN he h.2.1,
    leftMatrix_mul_eq_of_checkRowsEq Fin.isLt hN hd h.2.2.1,
    (leftMatrix_mul_eq_of_checkRowsEq Fin.isLt hN hd h.2.2.2).trans
      (Matrix.ext fun _ _ => RawMatrix.leftEntry_nil θ _ _)⟩

end IsComplex

/-! ## The certificate -/

variable {S V : Type*} [CommRing S] [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-- The raw data of a complex whose blocks are built one strand at a time: the blocks, and the
matrices between different blocks as triples of the number of the first block, the number of the
second block and the matrix, which uses the numbers of the summands inside of the blocks. -/
structure RawBlockCone (S : Type*) [CommRing S] (P : KLRWStructure Γ 2) where
  /-- The blocks. -/
  blocks : List (RawPairBlock P S)
  /-- The matrices between different blocks. -/
  maps : List (ℕ × ℕ × RawMatrix S V 2)

variable {P : KLRWStructure Γ 2}

/-- The raw certificate of a block, with the degrees raised by the length of the last part of its
state. -/
def RawPairBlock.raisedCert (b : RawPairBlock P S) : RawCertificate S V 2 :=
  ⟨b.retract.block.cert.summands.map fun s => { s with hdeg := b.state.lastBlockLength + s.hdeg },
    b.retract.block.cert.components⟩

namespace RawBlockCone

variable (c : RawBlockCone S P)

/-- The raw certificate of the whole complex. -/
def cert : RawCertificate S V 2 := .blockSum (c.blocks.map (·.raisedCert)) c.maps

/-- The test that the matrices go from a block to a block whose state has a shorter last part, and
use only numbers of summands of these blocks. -/
def checkMaps : Bool :=
  c.maps.all fun m => match c.blocks[m.1]?, c.blocks[m.2.1]? with
    | some b, some b' => decide (b'.state.lastBlockLength < b.state.lastBlockLength) &&
        m.2.2.all fun u => decide (u.src < b.retract.block.cert.summands.length ∧
          u.tgt < b'.retract.block.cert.summands.length)
    | _, _ => false

/-- The number in the whole complex of the summand `i` of the block `k`. -/
def number (k i : ℕ) : ℕ := RawCertificate.blockStart (c.blocks.map (·.raisedCert)) k + i

/-! ## The entries of the whole complex -/

section Entries

variable {c}

/-- What the test of the matrices between the blocks says. -/
lemma checkMaps_spec (h : c.checkMaps = true) {m : ℕ × ℕ × RawMatrix S V 2} (hm : m ∈ c.maps) :
    ∃ k l : Fin c.blocks.length, m.1 = k ∧ m.2.1 = l ∧
      c.blocks[l].state.lastBlockLength < c.blocks[k].state.lastBlockLength ∧
      ∀ u ∈ m.2.2, u.src < c.blocks[k].retract.block.cert.summands.length ∧
        u.tgt < c.blocks[l].retract.block.cert.summands.length := by
  have h := List.all_eq_true.1 h m hm
  split at h
  · rename_i b b' hb hb'
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hb'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨⟨_, hk⟩, ⟨_, hl⟩, rfl, rfl, h⟩
  · exact absurd h Bool.false_ne_true

/-- There is no matrix from a block to a block whose state does not have a shorter last part. -/
lemma mapsBetween_eq_nil (h : c.checkMaps = true) {k l : Fin c.blocks.length}
    (hkl : c.blocks[k].state.lastBlockLength ≤ c.blocks[l].state.lastBlockLength) :
    mapsBetween c.maps k l = [] := by
  rw [mapsBetween, List.filter_eq_nil_iff.2 fun m hm hm' => ?_, List.flatMap_nil]
  obtain ⟨k', l', hk, hl, hlt, -⟩ := checkMaps_spec h hm
  obtain ⟨h₁, h₂⟩ := of_decide_eq_true hm'
  obtain rfl := Fin.ext (hk.symm.trans h₁)
  obtain rfl := Fin.ext (hl.symm.trans h₂)
  exact hkl.not_gt hlt

variable {θ : KLRWParams S Γ} {D : Fin c.blocks.length → AugmentedBlock θ P}
variable {e : ∀ k, (D k).complex.ι → ℕ}
variable (hD : ∀ k : Fin c.blocks.length, c.blocks[k].retract.block.Describes (D k) (e k))
include hD

/-- The numbering of the summands of the whole complex. -/
lemma isNumbering_number :
    IsNumbering (fun p : Σ k, (D k).complex.ι => c.number p.1 (e p.1 p.2))
      c.cert.summands.length :=
  RawCertificate.isNumbering_blockStart (List.length_map _) fun k => by
    simpa [RawPairBlock.raisedCert] using (hD k).isGivenBy.numbering

/-- A summand of the whole complex. -/
lemma exists_getElem?_summands (k : Fin c.blocks.length) (i : (D k).complex.ι) :
    ∃ s, c.cert.summands[c.number k (e k i)]? = some s ∧
      s.hdeg = c.blocks[k].state.lastBlockLength + (D k).complex.deg i ∧
        s.idem.leftInterp θ P = leftIdem (D k).complex i := by
  obtain ⟨s, hs, hd, -, hi⟩ := (hD k).isGivenBy.exists_summand i
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  refine ⟨_, RawCertificate.getElem?_summands_blockSum (by simp)
    (by simpa [RawPairBlock.raisedCert] using hlt), ?_, ?_⟩
  · simp [RawPairBlock.raisedCert, hd]
  · simp [RawPairBlock.raisedCert, hi]

variable (hB : ∀ k : Fin c.blocks.length, c.blocks[k].retract.block.cert.checkShape = true)

omit hD in
include hB in
/-- The components of the blocks are in range. -/
lemma src_lt_and_tgt_lt_of_mem_raisedCert :
    ∀ C ∈ c.blocks.map (·.raisedCert), ∀ u ∈ C.components,
      u.src < C.summands.length ∧ u.tgt < C.summands.length := by
  intro C hC u hu
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hC
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  simpa [RawPairBlock.raisedCert] using src_lt_and_tgt_lt_of_isMapEntry
    (RawCertificate.isMapEntry_of_checkShape (hB ⟨k, hk⟩) hu)

include hB

/-- The components of the whole complex. -/
lemma leftEntry_cert (h : c.checkMaps = true) (k l : Fin c.blocks.length) (i : (D k).complex.ι)
    (j : (D l).complex.ι) :
    RawMatrix.leftEntry θ P c.cert.components (c.number k (e k i)) (c.number l (e l j)) =
      (if k.1 = l then RawMatrix.leftEntry θ P c.blocks[k].retract.block.cert.components (e k i)
        (e l j) else 0) + (mapsBetween c.maps k l).leftEntry θ P (e k i) (e l j) := by
  have hlen (k : Fin c.blocks.length) (i : (D k).complex.ι) :
      e k i < ((c.blocks.map RawPairBlock.raisedCert)[k.1]'(by simp)).summands.length := by
    simpa [RawPairBlock.raisedCert] using (hD k).isGivenBy.numbering.lt i
  refine (RawMatrix.leftEntry_append _ _ _ _ _).trans (congrArg₂ _ ?_ ?_)
  · refine (RawCertificate.leftEntry_flatMap_zipIdx (src_lt_and_tgt_lt_of_mem_raisedCert hB)
      (by simp) (by simp) (hlen k i) (hlen l j)).trans ?_
    simp [RawPairBlock.raisedCert]
  · refine RawCertificate.leftEntry_flatMap_maps (fun m hm => ?_) (by simp) (by simp) (hlen k i)
      (hlen l j)
    obtain ⟨k', l', hk, hl, -, hr⟩ := checkMaps_spec h hm
    exact ⟨by simp [hk], by simp [hl], by simpa [hk, hl, RawPairBlock.raisedCert] using hr⟩

/-- The components inside of a block. -/
lemma leftEntry_cert_self (h : c.checkMaps = true) (k : Fin c.blocks.length)
    (i j : (D k).complex.ι) :
    RawMatrix.leftEntry θ P c.cert.components (c.number k (e k i)) (c.number k (e k j)) =
      leftComponent (D k).complex i j := by
  rw [leftEntry_cert hD hB h, ite_eq_left rfl, mapsBetween_eq_nil h le_rfl,
    RawMatrix.leftEntry_nil, add_zero, (hD k).isGivenBy.leftComponent_eq]

/-- The components between different blocks. -/
lemma leftEntry_cert_of_ne (h : c.checkMaps = true) {k l : Fin c.blocks.length} (hkl : k ≠ l)
    (i : (D k).complex.ι) (j : (D l).complex.ι) :
    RawMatrix.leftEntry θ P c.cert.components (c.number k (e k i)) (c.number l (e l j)) =
      (mapsBetween c.maps k l).leftEntry θ P (e k i) (e l j) := by
  rw [leftEntry_cert hD hB h, ite_eq_right (Fin.val_ne_of_ne hkl), zero_add]

end Entries

/-! ## The test -/

variable [DecidableRel Γ.Adj] [DecidableEq S] [LinearOrder V]

/-- The test of the components of lowest degree from the block `b` to the block `b'`: in the rows of
degree zero the matrix `x` is `augmentation · moveElt · lift`. -/
def checkLeading (θ : KLRWParams S Γ) (b b' : RawPairBlock P S) (x : RawMatrix S V 2) : Bool :=
  match moveRawElt S b.state b'.state with
  | some m => checkZeroRowsEq θ P b.retract.block.cert.summands [.single x]
      [.comp (b.retract.block.augmentation.compElt (reflectElt m)) b'.retract.block.lift]
  | none => false

/-- The test `checkLeading` for all pairs of blocks whose last parts differ by one strand. -/
def checkAllLeading (θ : KLRWParams S Γ) : Bool :=
  (List.finRange c.blocks.length).all fun k => (List.finRange c.blocks.length).all fun l =>
    decide (c.blocks[k].state.lastBlockLength ≠ c.blocks[l].state.lastBlockLength + 1) ||
      checkLeading θ c.blocks[k] c.blocks[l] (mapsBetween c.maps k l)

/-- **The test of a complex whose blocks are built one strand at a time**, without the tests of the
towers and of the blocks. -/
def check (θ : KLRWParams S Γ) : Bool :=
  checkNamedStates (c.blocks.map (·.state)) && (c.cert.checkStates P && (c.cert.checkShape &&
    (c.cert.checkIsComplex θ P && (c.checkMaps && c.checkAllLeading θ))))

/-! ## Soundness -/

section Soundness

variable {c} {θ : KLRWParams S Γ} {D : Fin c.blocks.length → AugmentedBlock θ P}
variable {e : ∀ k, (D k).complex.ι → ℕ}

/-- **Soundness of the test of the components of lowest degree.** -/
lemma leftEntry_eq_of_checkLeading {b b' : RawPairBlock P S} {x : RawMatrix S V 2}
    (h : checkLeading θ b b' x = true) {E E' : AugmentedBlock θ P} {t : E.complex.ι → ℕ}
    {t' : E'.complex.ι → ℕ} (hE : b.retract.block.Describes E t)
    (hE' : b'.retract.block.Describes E' t') (hb : b.retract.block.checkShape = true)
    (i : E.complex.ι) (hi : E.complex.deg i = 0) (j : E'.complex.ι) :
    x.leftEntry θ P (t i) (t' j) =
      E.augmentation i * moveElt θ b.state b'.state * E'.lift j := by
  unfold checkLeading at h
  split at h
  · rename_i m hm
    obtain ⟨s, hs, hd, -⟩ := hE.isGivenBy.exists_summand i
    have hx (u) (hu : u ∈ b.retract.block.augmentation) : u.tgt < 1 :=
      (hE.isPlaceable_augmentation hb hu).2.2 ▸ Nat.zero_lt_one
    have h := leftEntry_eq_of_checkZeroRowsEq h hs (hd.symm.trans hi) (t' j)
    rw [RawTerm.rows_single, RawTerm.rows_comp] at h
    rw [h, leftEntry_rowComp_compElt hx,
      hE.augmentation_eq, hE'.lift_eq, RawElt.leftInterp, interp_reflectElt,
      KLRWAlg.unop_flip_unop_flip, interp_moveRawElt θ hm]
  · exact absurd h Bool.false_ne_true

/-- What the test of the whole complex says. -/
lemma check_iff : c.check θ = true ↔ checkNamedStates (c.blocks.map (·.state)) = true ∧
    c.cert.checkStates P = true ∧ c.cert.checkShape = true ∧ c.cert.checkIsComplex θ P = true ∧
      c.checkMaps = true ∧ ∀ k l : Fin c.blocks.length,
        c.blocks[k].state.lastBlockLength = c.blocks[l].state.lastBlockLength + 1 →
          checkLeading θ c.blocks[k] c.blocks[l] (mapsBetween c.maps k l) = true := by
  simp only [check, checkAllLeading, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, ne_eq, ← imp_iff_not_or]

/-- **The complex of the certificate is a cone over the blocks.** -/
theorem isBlockCone (hD : ∀ k : Fin c.blocks.length,
      c.blocks[k].retract.block.Describes (D k) (e k))
    (hs : ∀ k : Fin c.blocks.length, (D k).state = c.blocks[k].state)
    (hB : ∀ k : Fin c.blocks.length, c.blocks[k].retract.block.checkShape = true)
    (h : c.check θ = true) {T : IdempotentSumComplex (KLRWCat θ P)} {t : T.ι → ℕ}
    (hT : IsGivenBy T c.cert t) {emb : ∀ k, (D k).complex.ι → T.ι}
    (hemb : ∀ k i, t (emb k i) = c.number k (e k i)) : IsBlockCone T D emb := by
  obtain ⟨-, -, -, -, hm, hl⟩ := check_iff.1 h
  have hB' (k) := (RawBlock.checkShape_iff.1 (hB k)).1
  have hN := isNumbering_number hD
  refine ⟨⟨⟨fun p q hpq => hN.injective ?_, fun a => ?_⟩, fun k i => ?_, fun k i => ?_,
    fun k i j => ?_, fun k l hkl hlen i j => ?_⟩, fun k l hkl i hi => ⟨0, fun j _ => ?_⟩⟩
  · exact (hemb _ _).symm.trans ((congrArg t hpq).trans (hemb _ _))
  · obtain ⟨p, hp⟩ := hN.exists_eq (t a) (hT.numbering.lt a)
    exact ⟨p, hT.numbering.injective ((hemb _ _).trans hp)⟩
  · obtain ⟨s, hs', hd, -⟩ := exists_getElem?_summands hD k i
    obtain ⟨s', ht, hd', -⟩ := hT.exists_summand (emb k i)
    rw [hemb, hs', Option.some_inj] at ht
    rw [hd', ← ht, hd, hs]
  · obtain ⟨s, hs', -, hi⟩ := exists_getElem?_summands hD k i
    obtain ⟨s', ht, -, -, hi'⟩ := hT.exists_summand (emb k i)
    rw [hemb, hs', Option.some_inj] at ht
    rw [hi', ← ht, hi]
  · rw [hT.leftComponent_eq, hemb, hemb, leftEntry_cert_self hD hB' hm]
  · rw [hs, hs] at hlen
    rw [hT.leftComponent_eq, hemb, hemb, leftEntry_cert_of_ne hD hB' hm hkl,
      mapsBetween_eq_nil hm hlen, RawMatrix.leftEntry_nil]
  · rw [hs, hs] at hkl
    have hne : k ≠ l := by rintro rfl; omega
    rw [hT.leftComponent_eq, hemb, hemb, leftEntry_cert_of_ne hD hB' hm hne,
      leftEntry_eq_of_checkLeading (hl k l hkl) (hD k) (hD l) (hB k) i hi, hs, hs]
    simp

/-- **The complex of a certificate** that passes the test. -/
noncomputable def complexOfCheck (h : c.check θ = true) : IdempotentSumComplex (KLRWCat θ P) :=
  RawCertificate.toComplex (check_iff.1 h).2.1 (check_iff.1 h).2.2.1
    (RawCertificate.isComplex_of_checkIsComplex (check_iff.1 h).2.2.1 (check_iff.1 h).2.2.2.1)

/-- The complex of a certificate that passes the test is given by the certificate. -/
lemma isGivenBy_complexOfCheck (h : c.check θ = true) :
    IsGivenBy (complexOfCheck h) c.cert (Fin.val (n := c.cert.summands.length)) :=
  RawCertificate.isGivenBy_toComplex _ _ _

omit [DecidableEq S] [LinearOrder V] in
/-- The states of the blocks are a named family. -/
lemma isNamedFamily_state (h : checkNamedStates (c.blocks.map (·.state)) = true) :
    IsNamedFamily fun k : Fin c.blocks.length => c.blocks[k].state := by
  simpa [Function.comp_def] using (isNamedFamily_of_checkNamedStates h).comp_equiv
    (finCongr (List.length_map (as := c.blocks) (·.state)).symm)

omit [DecidableEq S] [LinearOrder V] in
/-- Only one state has an empty last part. -/
lemma eq_of_lastBlockLength_eq_zero (h : checkNamedStates (c.blocks.map (·.state)) = true)
    {k l : Fin c.blocks.length} (hk : c.blocks[k].state.lastBlockLength = 0)
    (hl : c.blocks[l].state.lastBlockLength = 0) : l = k := by
  have := eq_of_lastBlockLength_getElem_eq_zero_of_checkNamedStates h (k := ⟨l, by simp⟩)
    (l := ⟨k, by simp⟩) (by simpa using hl) (by simpa using hk)
  exact Fin.ext (Fin.mk.inj this)

/-- **The projective resolution of a cup module from blocks that are built one strand at a time.**
Let `P` have weight zero, and let the parameters be units. If the towers, the blocks and the whole
complex pass their tests, and `X` is the state of a block and has an empty last part, then the
complex of the certificate is the complex of a projective resolution of the cup module of `X`. -/
theorem exists_projectiveResolution (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (hw : P.weight = 0)
    (hT : ∀ b ∈ c.blocks, checkTower θ (P.redStrands 0) b.fst = true ∧
      checkTower θ (P.redStrands 1) b.snd = true ∧ b.check θ = true) (h : c.check θ = true)
    {X : KLRWObject P} (hX : X ∈ c.blocks.map (·.state)) (hX₀ : X.lastBlockLength = 0) :
    ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})),
      R.complex = leftChainComplex (complexOfCheck h) := by
  obtain ⟨_, hb₀, rfl⟩ := List.mem_map.1 hX
  obtain ⟨k₀, hk₀, rfl⟩ := List.getElem_of_mem hb₀
  have hb (k : Fin c.blocks.length) := hT _ (List.getElem_mem k.2)
  choose D e hD hs hG hR using fun k =>
    RawPairBlock.exists_isResolution hr ht hu (hb k).1 (hb k).2.1 (hb k).2.2
  have hG' := isGivenBy_complexOfCheck h
  choose emb hemb using fun k i =>
    hG'.numbering.exists_eq _ ((isNumbering_number hD).lt ⟨k, i⟩)
  have hC := isBlockCone hD hs (fun k => RawPairBlock.checkShape_block (hb k).2.2) h hG' hemb
  have hY : IsNamedFamily fun k => (D k).state :=
    (funext hs).symm ▸ isNamedFamily_state (check_iff.1 h).1
  have h₀ (l) (hl : (D l).state.lastBlockLength = 0) : l = ⟨k₀, hk₀⟩ :=
    eq_of_lastBlockLength_eq_zero (check_iff.1 h).1 hX₀ (hs l ▸ hl)
  exact hs ⟨k₀, hk₀⟩ ▸ hC.exists_projectiveResolution hr ht hu hY hG hR hw h₀

omit [DecidableEq S] [DecidableRel Γ.Adj] [LinearOrder V] in
/-- The numbered summands of the direct sum of the blocks are those of the raw certificate. -/
lemma exists_getElem?_summands_sigma {c : RawBlockCone S P}
    {D : Fin c.blocks.length → AugmentedBlock θ P} {e : ∀ k, (D k).complex.ι → ℕ}
    (hD : ∀ k : Fin c.blocks.length, c.blocks[k].retract.block.Describes (D k) (e k))
    (hs : ∀ k : Fin c.blocks.length, (D k).state = c.blocks[k].state)
    (a : Σ k, (D k).complex.ι) :
    ∃ s, c.cert.summands[c.number a.1 (e a.1 a.2)]? = some s ∧
      (D a.1).state.lastBlockLength + (D a.1).complex.deg a.2 = s.hdeg ∧
        leftIdem (D a.1).complex a.2 = s.idem.leftInterp θ P := by
  obtain ⟨s, hs', hd, hi⟩ := exists_getElem?_summands hD a.1 a.2
  exact ⟨s, hs', by rw [hd, hs], hi.symm⟩

/-- **The projective resolution of a cup module from the blocks alone.** Let `P` have weight zero,
and let the parameters be units. If the towers and the blocks pass their tests, the states of the
blocks are a complete list of named states, and `X` is one of them and has an empty last part, then
the cup module of `X` has a projective resolution whose summands are those of the blocks. Their
degrees and idempotents are read off from the raw certificate, where the degrees are raised by the
length of the last part of the state. No components between different blocks are given, and no
equation between different blocks is tested. -/
theorem exists_projectiveResolution_of_blocks {blocks : List (RawPairBlock P S)}
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hw : P.weight = 0) (hT : ∀ b ∈ blocks, checkTower θ (P.redStrands 0) b.fst = true ∧
      checkTower θ (P.redStrands 1) b.snd = true ∧ b.check θ = true)
    (hN : checkNamedStates (blocks.map (·.state)) = true)
    {X : KLRWObject P} (hX : X ∈ blocks.map (·.state)) (hX₀ : X.lastBlockLength = 0) :
    ∃ (T : IdempotentSumComplex (KLRWCat θ P)) (t : T.ι → ℕ),
      IsNumbering t (cert ⟨blocks, []⟩).summands.length ∧
      (∀ a, ∃ s, (cert ⟨blocks, []⟩).summands[t a]? = some s ∧ T.deg a = s.hdeg ∧
        leftIdem T a = s.idem.leftInterp θ P) ∧
      ∃ R : ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
          {(Submodule.Quotient.mk (idemMorph θ X) :
            KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})),
        R.complex = leftChainComplex T := by
  obtain ⟨_, hb₀, rfl⟩ := List.mem_map.1 hX
  obtain ⟨k₀, hk₀, rfl⟩ := List.getElem_of_mem hb₀
  have hb (k : Fin blocks.length) := hT _ (List.getElem_mem k.2)
  choose D e hD hs hG hR using fun k =>
    RawPairBlock.exists_isResolution hr ht hu (hb k).1 (hb k).2.1 (hb k).2.2
  have hY : IsNamedFamily fun k => (D k).state :=
    (funext hs).symm ▸ isNamedFamily_state (c := ⟨blocks, []⟩) hN
  have h₀ (l) (hl : (D l).state.lastBlockLength = 0) : l = ⟨k₀, hk₀⟩ :=
    eq_of_lastBlockLength_eq_zero (c := ⟨blocks, []⟩) hN hX₀ (hs l ▸ hl)
  obtain ⟨c, hc, -, -, hR⟩ := KLRW.exists_projectiveResolution_of_blocks hr ht hu hw D hY hG hR h₀
  exact ⟨_, _, isNumbering_number (c := ⟨blocks, []⟩) hD,
    exists_getElem?_summands_sigma (c := ⟨blocks, []⟩) hD hs, hs ⟨k₀, hk₀⟩ ▸ hR⟩

end Soundness

end RawBlockCone

end KLRW.Certificate
