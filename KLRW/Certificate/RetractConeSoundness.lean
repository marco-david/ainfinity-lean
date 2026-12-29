/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.BaseChange
public import KLRW.Certificate.CubeSoundness
public import KLRW.Certificate.RetractCone
public import KLRW.Certificate.RetractSoundness
public import KLRW.FreeStrand.CupResolution
public import KLRW.FreeStrand.RetractCone

/-! # Soundness of the check of a cone over retracts of cubes

Let `cert` be a certificate over a ring `S`, and let `blocks` be a list of named states with their
cubes, which are certificates over a ring `S₀` with a homomorphism `φ : S₀ →+* S`. If the cubes pass
their tests over `S₀`, and `cert` with the blocks passes `checkRetractCone` over `S`, then for every
homomorphism `S →+* R` the base change of the complex of `cert` to `R` is a projective resolution of
the cup module over `R`, for weight zero and parameters that are units in `R`. With `S₀ = ℤ` and
`S = ℚ`, this is a resolution over every commutative `ℚ`-algebra `R`.

## Main definitions

* `RetractBlock.complex`: the complex over `S` of the cube of a block.
* `retractConeResolution`: **the projective resolution of a cup module** by a cone over retracts.

## Main statements

* `isBlockRetract_of_checkBlockRows`: the soundness of the tests of a retract.
* `isRetractCone_of_checks`: the soundness of all tests of a cone over retracts, with one hypothesis
  for every block and for every pair of blocks. `isRetractCone_of_checkRetractCone` is the case of
  the single test `checkRetractCone`.
* `checkRetractCone_iff`: `checkRetractCone` succeeds if and only if these tests do. So the theorems
  about `checkRetractCone` apply to tests that were evaluated in separate modules.
* `isStandardResolution_map_complex`: over every ring in which the parameters are units, the cube
  of a block is a resolution of the standard module.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening KLRWObject

section Soundness

variable {S₀ S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable [CommRing S₀] [DecidableEq S₀] [CommRing S] [DecidableEq S] {φ : S₀ →+* S}
variable {θ₀ : KLRWParams S₀ Γ} {P : KLRWStructure Γ 2} {cert : RawCertificate S V 2}
variable {B : RetractBlock S₀ S P}

/-! ## The complex of a cube -/

/-- The complex over `S` of the cube of a block: the base change of the complex of the cube over
`S₀`. -/
noncomputable def RetractBlock.complex (φ : S₀ →+* S) (B : RetractBlock S₀ S P)
    (hB : B.cube.check θ₀ P = true) : IdempotentSumComplex (KLRWCat (θ₀.map φ) P) :=
  (B.cube.toIdempotentSumComplexOfCheck θ₀ P hB).map (KLRWCat.baseChange φ θ₀)

variable (hB : B.cube.check θ₀ P = true)

omit [DecidableEq S] in
/-- The left components of the complex of the cube are the entries of the matrix of its
components. -/
lemma leftComponent_complex (b c : Fin B.cube.summands.length) :
    leftComponent (B.complex φ hB) b c = (B.components φ).leftInterp (θ₀.map φ) P _ _ b c :=
  (leftComponent_map_baseChange φ (B.cube.toIdempotentSumComplexOfCheck θ₀ P hB) b c).trans <| by
    rw [leftComponent_eq_leftInterp hB b c, RetractBlock.components, RawMatrix.leftInterp_mapCoeff]

omit [DecidableEq S] in
/-- The idempotents of the complex of the cube. -/
lemma leftIdem_complex (b : Fin B.cube.summands.length) :
    leftIdem (B.complex φ hB) b = (KLRWAlg.flip (θ₀.map φ)
      (RawElt.interp (θ₀.map φ) P (B.cube.summands[b.1].idem.mapCoeff φ))).unop :=
  congrArg (fun z => (KLRWAlg.flip (θ₀.map φ) z).unop)
    (B.cube.map_baseChange_idem_val θ₀ P φ hB b)

include hB in
omit [DecidableEq S] in
/-- The targets of the components of the cube are summands. -/
lemma tgt_lt_of_mem_components_cube {u : RawComponent S V 2} (hu : u ∈ B.components φ) :
    u.tgt < B.cube.summands.length := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  exact tgt_lt_of_mem_components hB hv

/-! ## The entries of a block -/

section BlockEntries

omit [DecidableEq S₀] in
/-- What soundness uses of `checkInclusionEntry`. -/
lemma checkInclusionEntry_spec {x : RawComponent S V 2}
    (h : checkInclusionEntry φ (θ₀.map φ) P cert B x = true) :
    ∃ (a : Fin cert.summands.length) (b : Fin B.cube.summands.length), x.src = a ∧ x.tgt = b ∧
      (B.lo ≤ a.1 ∧ a.1 < B.hi) ∧
      cert.summands[a.1].hdeg = B.state.lastBlockLength + B.cube.summands[b.1].hdeg ∧
      (normalize (θ₀.map φ) P
        ((x.elt.comp (B.cube.summands[b.1].idem.mapCoeff φ)).sub x.elt)).isZero := by
  unfold checkInclusionEntry checkInclusionBetween at h
  split at h
  · rename_i s t hs ht
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, rfl, h.1.1, h.1.2, h.2⟩
  · simp at h

omit [CommRing S₀] [DecidableEq S₀] in
/-- What soundness uses of `checkRetractionEntry`. -/
lemma checkRetractionEntry_spec {θ : KLRWParams S Γ} {x : RawComponent S V 2}
    (h : checkRetractionEntry θ P cert B x = true) :
    ∃ (a : Fin cert.summands.length) (b : Fin B.cube.summands.length), x.tgt = a ∧ x.src = b ∧
      (B.lo ≤ a.1 ∧ a.1 < B.hi) ∧
      cert.summands[a.1].hdeg = B.state.lastBlockLength + B.cube.summands[b.1].hdeg ∧
      (normalize θ P ((x.elt.comp cert.summands[a.1].idem).sub x.elt)).isZero := by
  unfold checkRetractionEntry checkRetractionBetween at h
  split at h
  · rename_i s t hs ht
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 hs
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, rfl, h.1.1, h.1.2, h.2⟩
  · simp at h

omit [DecidableEq S₀] in
/-- The five tests of `checkBlockEntries`, as separate conditions. -/
lemma checkBlockEntries_iff : checkBlockEntries φ (θ₀.map φ) P cert B = true ↔
    (∀ x ∈ B.inclusion, checkInclusionEntry φ (θ₀.map φ) P cert B x = true) ∧
    (∀ x ∈ B.retraction, checkRetractionEntry (θ₀.map φ) P cert B x = true) ∧
    (∀ x ∈ B.homotopy, x.src = 0 ∧ B.cube.summands[x.tgt]?.any (·.hdeg = 1) = true) ∧
    (∀ x ∈ B.leading,
      cert.summands[x.src]?.any (·.hdeg = B.state.lastBlockLength + 1) = true ∧
        B.cube.summands[x.tgt]?.any (·.hdeg = 1) = true) ∧
    ∀ a ∈ List.range' B.lo (B.hi - B.lo),
      (cert.summands[a]?.any fun s => B.state.lastBlockLength ≤ s.hdeg) = true := by
  simp only [checkBlockEntries, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

omit [DecidableEq V] [Fintype V] in
/-- If a test of the entry of a list at an index succeeds, the index is in range. -/
lemma lt_length_of_any_getElem? {α : Type*} {l : List α} {i : ℕ} {p : α → Bool}
    (h : l[i]?.any p = true) : i < l.length := by
  obtain ⟨x, hx, -⟩ := (Option.any_eq_true _ _).1 h
  exact (List.getElem?_eq_some_iff.1 hx).1

omit [DecidableEq S₀] in
/-- The targets of the homotopy are summands of the cube. -/
lemma tgt_lt_of_mem_homotopy (h : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    {u : RawComponent S V 2} (hu : u ∈ B.homotopy) : u.tgt < B.cube.summands.length :=
  lt_length_of_any_getElem? ((checkBlockEntries_iff.1 h).2.2.1 u hu).2

omit [DecidableEq S₀] in
/-- The targets of the matrix `leading` are summands of the cube. -/
lemma tgt_lt_of_mem_leading (h : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    {u : RawComponent S V 2} (hu : u ∈ B.leading) : u.tgt < B.cube.summands.length :=
  lt_length_of_any_getElem? ((checkBlockEntries_iff.1 h).2.2.2.1 u hu).2

omit [DecidableEq S₀] in
/-- The targets of the inclusion are summands of the cube. -/
lemma tgt_lt_of_mem_inclusion (h : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    {u : RawComponent S V 2} (hu : u ∈ B.inclusion) : u.tgt < B.cube.summands.length := by
  obtain ⟨-, b, -, hb, -⟩ := checkInclusionEntry_spec ((checkBlockEntries_iff.1 h).1 u hu)
  exact hb ▸ b.isLt

omit [DecidableEq S₀] in
/-- The targets of the retraction are summands of the certificate. -/
lemma tgt_lt_of_mem_retraction (h : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    {u : RawComponent S V 2} (hu : u ∈ B.retraction) : u.tgt < cert.summands.length := by
  obtain ⟨a, -, ha, -⟩ := checkRetractionEntry_spec ((checkBlockEntries_iff.1 h).2.1 u hu)
  exact ha ▸ a.isLt

/-! ## The retract -/

variable (hcert : cert.check (θ₀.map φ) P = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck (θ₀.map φ) P hcert

omit [DecidableRel Γ.Adj] [DecidableEq S₀] [CommRing S₀] [CommRing S] [DecidableEq S] in
/-- An index in the interval of a block. -/
lemma mem_range'_block {a : ℕ} (h₁ : B.lo ≤ a) (h₂ : a < B.hi) :
    a ∈ List.range' B.lo (B.hi - B.lo) := List.mem_range'_1.2 ⟨h₁, by omega⟩

omit [DecidableRel Γ.Adj] [DecidableEq S₀] [DecidableEq S] in
/-- The components of the certificate that end in the block have the entries of all components, in
the columns of the block. -/
lemma leftInterp_filter_components {b c : Fin cert.summands.length} (h₁ : B.lo ≤ c.1)
    (h₂ : c.1 < B.hi) :
    RawMatrix.leftInterp (θ₀.map φ) P _ _
        (cert.components.filter fun x => B.lo ≤ x.tgt ∧ x.tgt < B.hi) b c =
      RawMatrix.leftInterp (θ₀.map φ) P _ _ cert.components b c := by
  rw [RawMatrix.leftInterp, RawMatrix.leftInterp, RawMatrix.entry, RawMatrix.entry,
    List.filter_filter]
  congr! 6 with u
  simp only [Bool.and_eq_left_iff_imp, decide_eq_true_eq]
  exact fun h => h.2 ▸ ⟨h₁, h₂⟩

/-- The rows of the inclusion commute with the differentials. -/
lemma inclusion_comm_of_checkInclusionRow (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (a : Fin cert.summands.length) (c : Fin B.cube.summands.length)
    (h : checkInclusionRow φ (θ₀.map φ) P cert B a = true) :
    ∑ b, B.inclusion.leftInterp (θ₀.map φ) P _ _ a b * leftComponent (B.complex φ hB) b c =
      ∑ b, leftComponent (𝕋) a b * B.inclusion.leftInterp (θ₀.map φ) P _ _ b c := by
  have hr := (Bool.and_eq_true_iff.1 h).1
  rw [List.getElem?_eq_getElem a.2, Option.any_some] at hr
  have h₁ := RawMatrix.sum_leftInterp_eq_of_checkRowEq (fun _ hu => tgt_lt_of_mem_inclusion he hu)
    (fun _ hu => tgt_lt_of_mem_components hcert hu) hr c
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (h₁.trans (Finset.sum_congr rfl fun b _ => ?_))
  · exact congrArg (_ * ·) (leftComponent_complex hB b c)
  · exact congrArg (· * _) (leftComponent_eq_leftInterp hcert a b).symm

/-- The rows of the retraction commute with the differentials, in the columns of the block. -/
lemma retraction_comm_of_checkRetractionRow (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (b : Fin B.cube.summands.length) (c : Fin cert.summands.length) (h₁ : B.lo ≤ c.1)
    (h₂ : c.1 < B.hi) (h : checkRetractionRow φ (θ₀.map φ) P cert B b = true) :
    ∑ a, B.retraction.leftInterp (θ₀.map φ) P _ _ b a * leftComponent (𝕋) a c =
      ∑ b', leftComponent (B.complex φ hB) b b' *
        B.retraction.leftInterp (θ₀.map φ) P _ _ b' c := by
  rw [checkRetractionRow, List.getElem?_eq_getElem b.2, Option.any_some] at h
  have h₃ := RawMatrix.sum_leftInterp_eq_of_checkRowEq (fun _ hu => tgt_lt_of_mem_retraction he hu)
    (fun _ hu => tgt_lt_of_mem_components_cube (φ := φ) hB hu) h c
  refine (Finset.sum_congr rfl fun a _ => ?_).trans (h₃.trans (Finset.sum_congr rfl fun a _ => ?_))
  · exact congrArg (_ * ·) ((leftComponent_eq_leftInterp hcert a c).trans
      (leftInterp_filter_components h₁ h₂).symm)
  · exact congrArg (· * _) (leftComponent_complex hB b a).symm

omit [DecidableEq S₀] in
/-- The degrees of the summands of a block are at least the degree of the state. -/
lemma le_hdeg_of_checkBlockEntries (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (a : Fin cert.summands.length) (h₁ : B.lo ≤ a.1) (h₂ : a.1 < B.hi) :
    B.state.lastBlockLength ≤ cert.summands[a.1].hdeg := by
  have h := (checkBlockEntries_iff.1 he).2.2.2.2 a (mem_range'_block h₁ h₂)
  rw [List.getElem?_eq_getElem a.isLt, Option.any_some] at h
  exact of_decide_eq_true h

omit [DecidableEq S₀] in
/-- The entries of the inclusion outside the block and between other degrees are zero. -/
lemma leftInterp_inclusion_eq_zero (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    {a : Fin cert.summands.length} {b : Fin B.cube.summands.length}
    (hab : ¬((B.lo ≤ a.1 ∧ a.1 < B.hi) ∧
      cert.summands[a.1].hdeg = B.state.lastBlockLength + B.cube.summands[b.1].hdeg)) :
    B.inclusion.leftInterp (θ₀.map φ) P _ _ a b = 0 := by
  refine RawMatrix.leftInterp_eq_zero fun u hu ha hb => hab ?_
  obtain ⟨a', b', ha', hb', h₁, h₂, -⟩ :=
    checkInclusionEntry_spec ((checkBlockEntries_iff.1 he).1 u hu)
  obtain rfl := Fin.ext (ha'.symm.trans ha)
  obtain rfl := Fin.ext (hb'.symm.trans hb)
  exact ⟨h₁, h₂⟩

omit [DecidableEq S₀] in
/-- The entries of the retraction outside the block and between other degrees are zero. -/
lemma leftInterp_retraction_eq_zero (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    {a : Fin cert.summands.length} {b : Fin B.cube.summands.length}
    (hab : ¬((B.lo ≤ a.1 ∧ a.1 < B.hi) ∧
      cert.summands[a.1].hdeg = B.state.lastBlockLength + B.cube.summands[b.1].hdeg)) :
    B.retraction.leftInterp (θ₀.map φ) P _ _ b a = 0 := by
  refine RawMatrix.leftInterp_eq_zero fun u hu hb ha => hab ?_
  obtain ⟨a', b', ha', hb', h₁, h₂, -⟩ :=
    checkRetractionEntry_spec ((checkBlockEntries_iff.1 he).2.1 u hu)
  obtain rfl := Fin.ext (ha'.symm.trans ha)
  obtain rfl := Fin.ext (hb'.symm.trans hb)
  exact ⟨h₁, h₂⟩

/-- The entries of the inclusion absorb the idempotents of the cube. -/
lemma leftInterp_inclusion_mul_leftIdem (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (a : Fin cert.summands.length) (b : Fin B.cube.summands.length) :
    B.inclusion.leftInterp (θ₀.map φ) P _ _ a b * leftIdem (B.complex φ hB) b =
      B.inclusion.leftInterp (θ₀.map φ) P _ _ a b := by
  refine (congrArg (_ * ·) (leftIdem_complex hB b)).trans
    (RawMatrix.leftInterp_mul_of_forall fun u hu hb => ?_)
  obtain ⟨-, b', -, hb', -, -, h⟩ := checkInclusionEntry_spec ((checkBlockEntries_iff.1 he).1 u hu)
  obtain rfl := Fin.ext (hb'.symm.trans hb)
  exact h

omit [DecidableEq S₀] in
/-- The entries of the retraction absorb the idempotents of the complex. -/
lemma leftInterp_retraction_mul_leftIdem (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (b : Fin B.cube.summands.length) (a : Fin cert.summands.length) :
    B.retraction.leftInterp (θ₀.map φ) P _ _ b a * leftIdem (𝕋) a =
      B.retraction.leftInterp (θ₀.map φ) P _ _ b a := by
  refine RawMatrix.leftInterp_mul_of_forall fun u hu ha => ?_
  obtain ⟨a', -, ha', -, -, -, h⟩ :=
    checkRetractionEntry_spec ((checkBlockEntries_iff.1 he).2.1 u hu)
  obtain rfl := Fin.ext (ha'.symm.trans ha)
  exact h

omit [DecidableEq S₀] in
/-- The rows of the inclusion followed by the retraction are those of the matrix of idempotents. -/
lemma sum_leftInterp_inclusion_mul_leftInterp_retraction
    (he : checkBlockEntries φ (θ₀.map φ) P cert B = true) (a c : Fin cert.summands.length)
    (h : checkInclusionRow φ (θ₀.map φ) P cert B a = true) :
    ∑ b, B.inclusion.leftInterp (θ₀.map φ) P _ B.cube.summands.length a b *
      B.retraction.leftInterp (θ₀.map φ) P _ _ b c = if a = c then leftIdem (𝕋) a else 0 :=
  sum_leftInterp_mul_leftInterp_of_checkCompEqIdemRow hcert
    (fun _ hu => tgt_lt_of_mem_inclusion he hu) a c (Bool.and_eq_true_iff.1 h).2

/-- **Soundness of the tests of a retract.** If a block passes `checkBlockEntries` and
`checkBlockRows`, it is a retract of its cube, with the degrees raised by the degree of the
state. -/
theorem isBlockRetract_of_checkBlockRows (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (h : checkBlockRows φ (θ₀.map φ) P cert B = true) :
    IsBlockRetract (𝕋) (B.complex φ hB) (Fin.val (n := cert.summands.length)) B.lo B.hi
      B.state.lastBlockLength (B.inclusion.leftInterp (θ₀.map φ) P _ _)
      (B.retraction.leftInterp (θ₀.map φ) P _ _) := by
  obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.1 h
  have hrow (a : Fin cert.summands.length) (h₁ : B.lo ≤ a.1) (h₂ : a.1 < B.hi) :=
    List.all_eq_true.1 hf a (mem_range'_block h₁ h₂)
  constructor
  case le_deg => exact le_hdeg_of_checkBlockEntries he
  case inclusion_mul_leftIdem => exact leftInterp_inclusion_mul_leftIdem hB he
  case retraction_mul_leftIdem => exact leftInterp_retraction_mul_leftIdem hcert he
  case inclusion_eq_zero => exact fun _ _ => leftInterp_inclusion_eq_zero he
  case retraction_eq_zero => exact fun _ _ => leftInterp_retraction_eq_zero he
  case inclusion_comm =>
    exact fun a h₁ h₂ c => inclusion_comm_of_checkInclusionRow hB hcert he a c (hrow a h₁ h₂)
  case retraction_comm =>
    exact fun b c h₁ h₂ => retraction_comm_of_checkRetractionRow hB hcert he b c h₁ h₂
      (List.all_eq_true.1 hg b.1 (List.mem_range'_1.2 ⟨Nat.zero_le _, by
        simpa using Fin.isLt (n := B.cube.summands.length) b⟩))
  case sum_mul_self =>
    exact fun a h₁ h₂ => (sum_leftInterp_inclusion_mul_leftInterp_retraction hcert he a a
      (hrow a h₁ h₂)).trans (ite_eq_left rfl)
  case sum_mul_of_ne =>
    exact fun a c h₁ h₂ hac => (sum_leftInterp_inclusion_mul_leftInterp_retraction hcert he a c
      (hrow a h₁ h₂)).trans (ite_eq_right hac)

/-! ## The standard modules -/

/-- The first summand of the cube. -/
def cubeFirst (φ : S₀ →+* S) (hB : B.cube.check θ₀ P = true)
    (h : 0 < B.cube.summands.length) : (B.complex φ hB).ι :=
  (⟨0, h⟩ : Fin B.cube.summands.length)

/-- **Soundness of `checkAugmentation`.** -/
theorem sum_retraction_mul_inclusion_of_checkAugmentation (h0 : 0 < B.cube.summands.length)
    (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (h : checkAugmentation φ (θ₀.map φ) P B = true) :
    ∑ a, B.retraction.leftInterp (θ₀.map φ) P _ cert.summands.length (cubeFirst φ hB h0) a *
        B.inclusion.leftInterp (θ₀.map φ) P _ _ a (cubeFirst φ hB h0) +
      ∑ c, B.homotopy.leftInterp (θ₀.map φ) P 1 _ 0 c *
        leftComponent (B.complex φ hB) c (cubeFirst φ hB h0) = idemMorph (θ₀.map φ) B.state := by
  have h₁ := RawMatrix.sum_leftInterp_mul_leftInterp (θ₀.map φ) P
    (fun u hu => tgt_lt_of_mem_retraction he hu) B.inclusion (⟨0, h0⟩ : Fin _) (⟨0, h0⟩ : Fin _)
  have h₂ := RawMatrix.sum_leftInterp_mul_leftInterp (θ₀.map φ) P (l := 1)
    (fun _ hu => tgt_lt_of_mem_homotopy he hu) (B.components φ) 0 (⟨0, h0⟩ : Fin _)
  have h₃ := congrArg (fun z => (KLRWAlg.flip (θ₀.map φ) z).unop)
    (interp_entry_eq_of_checkRowEq h 0)
  simp only [RawMatrix.interp_entry_append, map_add, MulOpposite.unop_add] at h₃
  refine (congrArg₂ (· + ·) h₁ ((Finset.sum_congr rfl fun c _ => ?_).trans h₂)).trans (h₃.trans ?_)
  · exact congrArg (_ * ·) (leftComponent_complex hB c _)
  · have he : RawMatrix.entry [⟨0, 0, [((1 : S), ⟨B.state.toList, []⟩)]⟩] 0 0 =
        [(1, ⟨B.state.toList, []⟩)] := by simp [RawMatrix.entry]
    rw [he, RawElt.interp_one_nil, KLRWAlg.flip_idemMorph, MulOpposite.unop_op]

variable [LinearOrder V] {B' : RetractBlock S₀ S P} (hB' : B'.cube.check θ₀ P = true)

omit [LinearOrder V] in
/-- The row of the inclusion followed by a single component between the first summands. -/
lemma leftInterp_rowComp_singleton (h0 : 0 < B.cube.summands.length)
    (he : checkBlockEntries φ (θ₀.map φ) P cert B = true) (a : Fin cert.summands.length)
    (x : RawElt S V 2) :
    (KLRWAlg.flip (θ₀.map φ) (RawElt.interp (θ₀.map φ) P
      ((B.inclusion.rowComp [⟨0, 0, reflectElt x⟩] a).entry a 0))).unop =
        B.inclusion.leftInterp (θ₀.map φ) P _ _ a (cubeFirst φ hB h0) *
          RawElt.interp (θ₀.map φ) P x := by
  have h := RawMatrix.sum_leftInterp_mul_leftInterp (θ₀.map φ) P (n := 1)
    (fun u hu => tgt_lt_of_mem_inclusion he hu) [⟨0, 0, reflectElt x⟩] a 0
  refine h.symm.trans ((Finset.sum_eq_single ⟨0, h0⟩ (fun b _ hb => ?_) (by simp)).trans ?_)
  · have hb' : (0 : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
    rw [RawMatrix.leftInterp_eq_zero (x := [⟨0, 0, reflectElt x⟩]) (by simpa using hb'), mul_zero]
  · refine congrArg (_ * ·) ?_
    simp [RawMatrix.leftInterp, RawMatrix.entry, interp_reflectElt, KLRWAlg.unop_flip_unop_flip]

/-- **Soundness of `checkLeading`.** -/
theorem sum_leftComponent_mul_inclusion_of_checkLeading (h0 : 0 < B.cube.summands.length)
    (h0' : 0 < B'.cube.summands.length) (he : checkBlockEntries φ (θ₀.map φ) P cert B = true)
    (he' : checkBlockEntries φ (θ₀.map φ) P cert B' = true)
    (h : checkLeading φ (θ₀.map φ) P cert B B' = true)
    (a : Fin cert.summands.length) (h₁ : B.lo ≤ a.1) (h₂ : a.1 < B.hi)
    (hd : cert.summands[a.1].hdeg = B.state.lastBlockLength) :
    ∑ b, leftComponent (𝕋) a b * B'.inclusion.leftInterp (θ₀.map φ) P _ _ b (cubeFirst φ hB' h0') =
      B.inclusion.leftInterp (θ₀.map φ) P _ _ a (cubeFirst φ hB h0) *
          moveElt (θ₀.map φ) B.state B'.state +
        ∑ c, B'.leading.leftInterp (θ₀.map φ) P _ _ a c *
          leftComponent (B'.complex φ hB') c (cubeFirst φ hB' h0') := by
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  have hr := List.all_eq_true.1 h a (mem_range'_block h₁ h₂)
  rw [List.getElem?_eq_getElem a.2, Option.any_some, Bool.or_eq_true] at hr
  have hr' := hr.resolve_left fun h => of_decide_eq_true h hd
  have h₃ := RawMatrix.sum_leftInterp_mul_leftInterp (θ₀.map φ) P
    (fun u hu => tgt_lt_of_mem_components hcert hu) B'.inclusion a (⟨0, h0'⟩ : Fin _)
  have h₄ := RawMatrix.sum_leftInterp_mul_leftInterp (θ₀.map φ) P
    (fun _ hu => tgt_lt_of_mem_leading he' hu) (B'.components φ) a (⟨0, h0'⟩ : Fin _)
  rw [interp_entry_eq_of_checkRowEq hr', RawMatrix.interp_entry_append, map_add,
    MulOpposite.unop_add, ← h₄, leftInterp_rowComp_singleton hB h0 he a x,
    interp_moveRawElt (θ₀.map φ) hx] at h₃
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (h₃.trans (congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl fun c _ => ?_)))
  · exact congrArg (· * _) (leftComponent_eq_leftInterp hcert a b)
  · exact congrArg (_ * ·) (leftComponent_complex hB' c _).symm

end BlockEntries

/-! ## The cubes -/

section Cube

omit [CommRing S] [DecidableEq S]

variable (hc : checkCube θ₀ P B.cube B.state B.state.blackCrossings = true)
include hc

/-- A cube has a summand. -/
lemma length_cube_pos : 0 < B.cube.summands.length :=
  (length_summands_of_checkCubeShape (checkCube_iff.1 hc).1.1).symm ▸ Nat.two_pow_pos _

include hB in
/-- The first summand of the cube has degree zero. -/
lemma hdeg_cubeFirst : (B.cube.summands[0]'(length_cube_pos hc)).hdeg = 0 := by
  have h : (B.cube.toIdempotentSumComplexOfCheck θ₀ P hB).deg
      (⟨0, length_cube_pos hc⟩ : Fin B.cube.summands.length) = 0 :=
    (isCubeShape_of_checkCubeShape hB (checkCube_iff.1 hc).1.1).deg_of_rank_eq rfl
  exact h

end Cube

variable (hc : checkCube θ₀ P B.cube B.state B.state.blackCrossings = true)

omit [DecidableEq S] in
/-- The first summand of the cube is the module of the idempotent of the state. -/
lemma leftIdem_cubeFirst : leftIdem (B.complex φ hB) (cubeFirst φ hB (length_cube_pos hc)) =
    idemMorph (θ₀.map φ) B.state := by
  have hs := isCubeShape_of_checkCubeShape hB (checkCube_iff.1 hc).1.1
  have h := leftIdem_eq_idemMorph (T := B.cube.toIdempotentSumComplexOfCheck θ₀ P hB)
    (a := (⟨0, length_cube_pos hc⟩ : Fin B.cube.summands.length))
    (idem_eq_of_checkCubeShape hB (checkCube_iff.1 hc).1.1 _)
  rw [hs.obj_of_rank_eq (a := (⟨0, length_cube_pos hc⟩ : Fin B.cube.summands.length)) rfl] at h
  exact (leftIdem_map_baseChange φ _ _).trans ((congrArg _ h).trans
    (KLRWAlg.baseChange_idemMorph φ θ₀ _))

omit [DecidableEq S] in
/-- **The cube of a block is a resolution of the standard module over every ring** in which the
parameters are units. -/
theorem isStandardResolution_map_complex {R : Type*} [CommRing R] (ψ : S →+* R)
    (hr : ∀ i, IsUnit (((θ₀.map φ).map ψ).r i)) (ht : ∀ d, IsUnit (((θ₀.map φ).map ψ).t d))
    (hu : ∀ i, IsUnit (((θ₀.map φ).map ψ).u i)) (hY : B.state.IsBlockMinuscule) :
    IsStandardResolution ((B.complex φ hB).map (KLRWCat.baseChange ψ (θ₀.map φ))) B.state
      (cubeFirst φ hB (length_cube_pos hc)) := by
  obtain ⟨⟨hs, ht'⟩, hm⟩ := checkCube_iff.1 hc
  refine ⟨hdeg_cubeFirst hB hc, ?_, Fin.val (n := B.cube.summands.length),
    2 ^ B.state.blackCrossings.card, fun b =>
      (Fin.isLt b).trans_eq (length_summands_of_checkCubeShape hs), ?_⟩
  · rw [leftIdem_map_baseChange, leftIdem_cubeFirst hB hc, KLRWAlg.baseChange_idemMorph]
  have h := hY.isResolutionOn_standardIdeal (v := cubeFirst φ hB (length_cube_pos hc)) hr ht hu
    (((isTriangular_of_checkTriangular hB ht').map_baseChange φ).map_baseChange ψ)
    (((isCubeShape_of_checkCubeShape hB hs).map_baseChange φ).map_baseChange ψ)
    (((hasCubeMaps_of_checkCubeMaps hB hm).map_baseChange φ).map_baseChange ψ) rfl
  rwa [Nat.zero_add] at h

end Soundness

/-! ## The cone and the projective resolution -/

section Cone

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S₀ S : Type*} {R : Type v} [CommRing S₀] [DecidableEq S₀]
variable [CommRing S] [DecidableEq S] [CommRing R]
variable {φ : S₀ →+* S} {θ₀ : KLRWParams S₀ Γ} {P : KLRWStructure Γ 2}
variable {cert : RawCertificate S V 2} {blocks : List (RetractBlock S₀ S P)}

omit [DecidableEq S₀] in
/-- **The tests of `checkRetractCone`, as separate conditions**: three tests of the whole
certificate, one for every block, and one for every pair of blocks of consecutive degrees. -/
lemma checkRetractCone_iff : checkRetractCone φ (θ₀.map φ) P cert blocks = true ↔
    checkNamedStates (blocks.map (·.state)) = true ∧ checkTriangular cert = true ∧
      checkBlockOrder cert blocks = true ∧
        (∀ k : Fin blocks.length, checkRetractBlock φ (θ₀.map φ) P cert blocks[k] = true) ∧
          ∀ k l : Fin blocks.length,
            blocks[k].state.lastBlockLength = blocks[l].state.lastBlockLength + 1 →
              checkLeading φ (θ₀.map φ) P cert blocks[k] blocks[l] = true := by
  simp only [checkRetractCone, checkAllLeading, Bool.and_eq_true, and_assoc, List.all_eq_true,
    List.forall_mem_iff_forall_getElem, Fin.forall_iff, Fin.getElem_fin, List.mem_finRange,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, ne_eq, ← imp_iff_not_or]

omit [LinearOrder V] [CommRing S₀] [CommRing S] [DecidableEq S₀]
  [DecidableEq S] in
/-- **Soundness of the test of the named states**: they are a named family. -/
lemma isNamedFamily_of_checkNamedStates {Ys : List (KLRWObject P)}
    (h : checkNamedStates Ys = true) : IsNamedFamily fun k : Fin Ys.length => Ys[k] :=
  ⟨isBlockMinuscule_getElem_of_checkNamedStates h,
    fun _ _ => eq_of_isFarReachable_getElem_of_checkNamedStates h,
    exists_isFarReachable_getElem_of_checkNamedStates h⟩

omit [LinearOrder V] [CommRing S₀] [CommRing S] [DecidableEq S₀]
  [DecidableEq S] in
/-- The states of the blocks are a named family. -/
lemma isNamedFamily_state_of_checkNamedStates
    (h : checkNamedStates (blocks.map (·.state)) = true) :
    IsNamedFamily fun k : Fin blocks.length => blocks[k].state := by
  simpa [Function.comp_def] using (isNamedFamily_of_checkNamedStates h).comp_equiv
    (finCongr (List.length_map (as := blocks) (·.state)).symm)

omit [LinearOrder V] [DecidableRel Γ.Adj] [CommRing S₀] [CommRing S] [DecidableEq S₀]
  [DecidableEq S] in
/-- What the test `checkBlockOrder` says. -/
lemma checkBlockOrder_spec (h : checkBlockOrder cert blocks = true) :
    (∀ a < cert.summands.length, ∃ k : Fin blocks.length, blocks[k].lo ≤ a ∧ a < blocks[k].hi) ∧
    ∀ k l : Fin blocks.length,
      (k ≠ l → blocks[k].hi ≤ blocks[l].lo ∨ blocks[l].hi ≤ blocks[k].lo) ∧
      (blocks[k].state.lastBlockLength < blocks[l].state.lastBlockLength →
        blocks[k].hi ≤ blocks[l].lo) ∧
      (k ≠ l → blocks[k].state.lastBlockLength = blocks[l].state.lastBlockLength →
        ∀ x ∈ cert.components, ¬((blocks[k].lo ≤ x.src ∧ x.src < blocks[k].hi) ∧
          blocks[l].lo ≤ x.tgt ∧ x.tgt < blocks[l].hi)) := by
  simp only [checkBlockOrder, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    List.mem_finRange, true_and, true_implies, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun k l => ⟨fun hkl => ?_, fun hkl => ?_, fun hkl he => ?_⟩⟩
  · exact ((h.2 k l).1.1.imp_left fun h' => h'.resolve_left hkl)
  · exact (h.2 k l).1.2.resolve_left hkl.not_ge
  · exact (h.2 k l).2.resolve_left fun h' => h'.elim hkl fun h' => h' he

variable (hcert : cert.check (θ₀.map φ) P = true)
variable (hB : ∀ k : Fin blocks.length, blocks[k].cube.check θ₀ P = true)
variable (hc : ∀ k : Fin blocks.length,
  checkCube θ₀ P blocks[k].cube blocks[k].state blocks[k].state.blackCrossings = true)

/-- **Soundness of the tests of a cone over retracts**, with a separate hypothesis for every block
and for every pair of blocks, so that the tests of a large certificate can be evaluated in separate
modules. The complex of the certificate is a cone over retracts of the complexes of the cubes. -/
theorem isRetractCone_of_checks (hT : checkTriangular cert = true)
    (ho : checkBlockOrder cert blocks = true)
    (hb : ∀ k : Fin blocks.length, checkRetractBlock φ (θ₀.map φ) P cert blocks[k] = true)
    (hl : ∀ k l : Fin blocks.length,
      blocks[k].state.lastBlockLength = blocks[l].state.lastBlockLength + 1 →
        checkLeading φ (θ₀.map φ) P cert blocks[k] blocks[l] = true) :
    IsRetractCone (cert.toIdempotentSumComplexOfCheck (θ₀.map φ) P hcert)
      (Fin.val (n := cert.summands.length)) (fun k : Fin blocks.length => blocks[k].state)
      (fun k => blocks[k].lo) (fun k => blocks[k].hi) (fun k => blocks[k].complex φ (hB k))
      (fun k => cubeFirst φ (hB k) (length_cube_pos (hc k)))
      (fun k => blocks[k].inclusion.leftInterp (θ₀.map φ) P _ _)
      (fun k => blocks[k].retraction.leftInterp (θ₀.map φ) P _ _)
      (fun k => blocks[k].homotopy.leftInterp (θ₀.map φ) P 1 _ 0)
      (fun k => blocks[k].leading.leftInterp (θ₀.map φ) P _ _) := by
  obtain ⟨hm, ho⟩ := checkBlockOrder_spec ho
  simp only [checkRetractBlock, Bool.and_eq_true] at hb
  constructor
  case exists_mem => exact fun a => hm _ (Fin.isLt (n := cert.summands.length) a)
  case disjoint => exact fun k l => (ho k l).1
  case hi_le_lo => exact fun k l => (ho k l).2.1
  case isTriangular => exact isTriangular_of_checkTriangular hcert hT
  case leftComponent_eq_zero =>
    exact fun k l hkl he a b ha ha' hb hb' => leftComponent_eq_zero_of_forall_ne hcert a b
      fun x hx hxa hxb => (ho k l).2.2 hkl he x hx (by rw [hxa, hxb]; exact ⟨⟨ha, ha'⟩, hb, hb'⟩)
  case isBlockRetract =>
    exact fun k => isBlockRetract_of_checkBlockRows (hB k) hcert (hb k).1.1 (hb k).1.2
  case sum_retraction_mul_inclusion =>
    exact fun k => sum_retraction_mul_inclusion_of_checkAugmentation (hB k) _ (hb k).1.1 (hb k).2
  case sum_leftComponent_mul_inclusion =>
    exact fun k l hkl => sum_leftComponent_mul_inclusion_of_checkLeading (hB k) hcert (hB l) _ _
      (hb k).1.1 (hb l).1.1 (hl k l hkl)

/-- **Soundness of `checkRetractCone`.** The complex of the certificate is a cone over retracts of
the complexes of the cubes. -/
theorem isRetractCone_of_checkRetractCone
    (h : checkRetractCone φ (θ₀.map φ) P cert blocks = true) :
    IsRetractCone (cert.toIdempotentSumComplexOfCheck (θ₀.map φ) P hcert)
      (Fin.val (n := cert.summands.length)) (fun k : Fin blocks.length => blocks[k].state)
      (fun k => blocks[k].lo) (fun k => blocks[k].hi) (fun k => blocks[k].complex φ (hB k))
      (fun k => cubeFirst φ (hB k) (length_cube_pos (hc k)))
      (fun k => blocks[k].inclusion.leftInterp (θ₀.map φ) P _ _)
      (fun k => blocks[k].retraction.leftInterp (θ₀.map φ) P _ _)
      (fun k => blocks[k].homotopy.leftInterp (θ₀.map φ) P 1 _ 0)
      (fun k => blocks[k].leading.leftInterp (θ₀.map φ) P _ _) :=
  have ⟨_, hT, ho, hb, hl⟩ := checkRetractCone_iff.1 h
  isRetractCone_of_checks hcert hB hc hT ho hb hl

variable (ψ : S →+* R) (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (((θ₀.map φ).map ψ).r i)) (ht : ∀ d, IsUnit (((θ₀.map φ).map ψ).t d))
variable (hu : ∀ i, IsUnit (((θ₀.map φ).map ψ).u i))
variable (h : checkRetractCone φ (θ₀.map φ) P cert blocks = true) (k₀ : Fin blocks.length)
variable (hk₀ : blocks[k₀].state.lastBlockLength = 0)

omit [LinearOrder V] [CommRing S₀] [CommRing S] [DecidableEq S₀]
  [DecidableEq S] in
include hk₀ in
/-- Only one named state has degree zero. -/
lemma eq_of_lastBlockLength_state_eq_zero (h : checkNamedStates (blocks.map (·.state)) = true)
    (l : Fin blocks.length) (hl : blocks[l].state.lastBlockLength = 0) : l = k₀ := by
  have := eq_of_lastBlockLength_getElem_eq_zero_of_checkNamedStates h (k := ⟨l, by simp⟩)
    (l := ⟨k₀, by simp⟩) (by simpa using hl) (by simpa using hk₀)
  exact Fin.ext (Fin.mk.inj this)

/-- **The projective resolution of a cup module by a cone over retracts of cubes.** Let `P` have
weight zero. Let the cubes of the blocks pass `RawCertificate.check` and `checkCube` over `S₀`, and
let `cert` pass `RawCertificate.check` and `checkRetractCone` over `S`. Then for every homomorphism
`ψ : S →+* R` to a commutative ring in which the images of the parameters are units, the complex of
projective left modules of the base change of `cert` is a projective resolution of the cup module
over `R` of the named state of degree zero. If the tests were evaluated separately,
`checkRetractCone_iff` gives the hypothesis `h`. For `S = ℚ` and `ψ = algebraMap ℚ R` this is a
resolution over the `ℚ`-algebra `R`. -/
noncomputable def retractConeResolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg ((θ₀.map φ).map ψ) P)
      (Submodule.span (KLRWAlg ((θ₀.map φ).map ψ) P)
        {(Submodule.Quotient.mk (idemMorph ((θ₀.map φ).map ψ) blocks[k₀].state) :
          KLRWAlg ((θ₀.map φ).map ψ) P ⧸
            (TwoSidedIdeal.span {violatedIdem ((θ₀.map φ).map ψ) P}).asIdeal)})) :=
  have hN := (checkRetractCone_iff.1 h).1
  have hY := isNamedFamily_state_of_checkNamedStates hN
  ((isRetractCone_of_checkRetractCone hcert hB hc h).map_baseChange ψ).projectiveResolution
    (fun k => isStandardResolution_map_complex (hB k) (hc k) ψ hr ht hu (hY.isBlockMinuscule k))
    hY hw hr ht hu (eq_of_lastBlockLength_state_eq_zero k₀ hk₀ hN)

/-- The complex of `retractConeResolution` is the complex of projective left modules of the base
change of the complex of the certificate. -/
@[simp] lemma retractConeResolution_complex :
    (retractConeResolution hcert hB hc ψ hw hr ht hu h k₀ hk₀).complex =
      leftChainComplex ((cert.toIdempotentSumComplexOfCheck (θ₀.map φ) P hcert).map
        (KLRWCat.baseChange ψ (θ₀.map φ))) := rfl

end Cone

end KLRW.Certificate
