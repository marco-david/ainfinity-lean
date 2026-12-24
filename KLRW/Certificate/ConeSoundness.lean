/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Cone
public import KLRW.FreeStrand.NamedCone

/-! # A certificate that is an iterated cone of cubes is a projective resolution

Let `cert` be a raw certificate that passes `RawCertificate.check`, with the complex `T`, and let
`Ys` be a list of named states. This file proves that `checkCone` (`KLRW/Certificate/Cone.lean`) is
sound: if it succeeds, `T` is an iterated cone over the named states (`KLRW.IsNamedCone`). If the
weight is zero, the parameters are units and the named state `Ys[k₀]` ends with a red strand, then
the complex of `cert` is a projective resolution of the cup module of `Ys[k₀]`. Exactness needs no
computation.

## Main definitions

* `coneFirst`: the first summand of the block of a named state.
* `coneCertificateResolution`: the projective resolution of a cup module that a certificate
  describes.

## Main statements

* `isCubeShape_of_checkConeShape`, `hasCubeMaps_of_checkConeMaps`,
  `pairwise_lastBlockLength_of_checkConeOrder`, `leftComponent_eq_zero_of_checkConeOrder`,
  `leftComponent_eq_moveElt_of_checkConeMoves`: the soundness of the tests of `checkCone`. Each one
  uses only one test, so the tests can be evaluated separately.
* `isNamedCone_of_checks`: the six tests together give an iterated cone.
* `isNamedCone_of_checkCone`: the soundness of `checkCone`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening KLRWObject

/-- If the certificate has no component from the summand `a` to the summand `b`, the entry of its
differential is the empty sum. -/
lemma RawCertificate.dElt_eq_nil {S V : Type*} {numRed : ℕ} {cert : RawCertificate S V numRed}
    {a b : ℕ} (h : ∀ x ∈ cert.components, x.src = a → x.tgt ≠ b) : cert.dElt a b = [] := by
  rw [RawCertificate.dElt, List.filter_eq_nil_iff.2 fun x hx hxb => ?_, List.flatMap_nil]
  obtain ⟨hmem, ha, hb⟩ := RawCertificate.mem_filter_outgoing.1 (List.mem_filter.2 ⟨hx, hxb⟩)
  exact h x hmem ha hb

section Soundness

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable [CommRing S] [DecidableEq S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ 2}
variable {cert : RawCertificate S V 2} {Ys : List (KLRWObject P)}
variable (hcert : cert.check θ P = true)

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-! ## The shape -/

section Shape

variable (h : checkConeShape θ P cert Ys = true)
include h

/-- The certificate has as many summands as the cone. -/
lemma length_summands_of_checkConeShape : cert.summands.length = (coneStates Ys).length := by
  simp only [checkConeShape, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa using congrArg List.length h.1

/-- The blocks lie in the list of the summands. -/
lemma coneOffset_add_le_length (k : Fin Ys.length) :
    coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card ≤ cert.summands.length := by
  rw [length_summands_of_checkConeShape h, length_coneStates]
  exact coneOffset_add_le k.isLt k.isLt

/-- The first summand of the block of the `k`-th named state. -/
def coneFirst (k : Fin Ys.length) : Fin cert.summands.length :=
  ⟨coneOffset Ys k, (Nat.lt_add_of_pos_right (by positivity)).trans_le
    (coneOffset_add_le_length h k)⟩

/-- The summands of the block of `k` have the states and the degrees of the cube, raised by the
length of the last block of the `k`-th named state. -/
lemma getElem_summands_of_checkConeShape (k : Fin Ys.length) {i j : ℕ}
    (hi : i < cert.summands.length) (hij : i = coneOffset Ys k + j)
    (hj : j < (Ys[k].cubeStates Ys[k].blackCrossings).length) :
    (cert.summands[i].state, cert.summands[i].hdeg) =
      ((Ys[k].cubeStates Ys[k].blackCrossings)[j].1.toList,
        Ys[k].lastBlockLength + (Ys[k].cubeStates Ys[k].blackCrossings)[j].2) := by
  subst hij
  simp only [checkConeShape, Bool.and_eq_true, decide_eq_true_eq] at h
  have := congrArg (·[coneOffset Ys k + j]?) h.1
  simp only [List.getElem?_map, getElem?_coneStates k.isLt hj, List.getElem?_eq_getElem hi] at this
  exact Option.some.inj this

/-- The idempotents of the summands are identities. -/
lemma idem_eq_of_checkConeShape (a : (𝕋).ι) : (𝕋).idem a = 𝟙 _ := by
  simp only [checkConeShape, Bool.and_eq_true] at h
  exact KLRWCat.hom_ext ((cert.idem_val_eq_idemMorph hcert h.2 a).trans (KLRWCat.id_val _).symm)

/-- **Soundness of the test of the shape.** The block of every named state has the shape of its
cube, with the degrees raised by the length of the last block. -/
theorem isCubeShape_of_checkConeShape (k : Fin Ys.length) :
    IsCubeShape (𝕋) (Fin.val (n := cert.summands.length)) (coneOffset Ys k)
      Ys[k].lastBlockLength Ys[k] Ys[k].blackCrossings := by
  have hle := coneOffset_add_le_length h k
  refine ⟨fun a a' _ _ h => Fin.ext h,
    fun j hj => ⟨⟨_, (Nat.add_lt_add_left hj _).trans_le hle⟩, rfl⟩,
    fun a j hj ha => toList_injective ?_, fun a j hj ha => ?_,
    fun a _ _ => idem_eq_of_checkConeShape hcert h a⟩
  all_goals have hs := getElem_summands_of_checkConeShape h k (Fin.isLt a) ha hj
  · exact (cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert a).trans (congrArg Prod.fst hs)
  · exact congrArg Prod.snd hs

/-- Every summand lies in the block of a named state. -/
lemma exists_coneOffset_le (a : Fin cert.summands.length) : ∃ k : Fin Ys.length,
    coneOffset Ys k ≤ a ∧ a < coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card := by
  obtain ⟨hk, h₁, h₂⟩ := coneBlock_spec (a.isLt.trans_eq (length_summands_of_checkConeShape h))
  exact ⟨⟨_, hk⟩, h₁, h₂.trans_eq (coneOffset_add_one hk)⟩

end Shape

/-! ## The leading maps of the cubes -/

/-- **Soundness of the test of the leading maps** of the cubes. -/
theorem hasCubeMaps_of_checkConeMaps (h : checkConeMaps θ P cert Ys = true)
    (k : Fin Ys.length) : HasCubeMaps (𝕋) (Fin.val (n := cert.summands.length))
      (coneOffset Ys k) Ys[k] Ys[k].blackCrossings :=
  hasCubeMaps_of_checkCubeMaps hcert (List.all_eq_true.1 h k (List.mem_finRange k))

/-! ## The order of the blocks -/

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- The degrees of the named states are weakly increasing. -/
lemma pairwise_lastBlockLength_of_checkConeOrder (h : checkConeOrder cert Ys = true) :
    Ys.Pairwise fun Y Y' => Y.lastBlockLength ≤ Y'.lastBlockLength := by
  simp only [checkConeOrder, Bool.and_eq_true, decide_eq_true_eq] at h
  exact List.pairwise_map.1 h.1

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- The block of a named state ends before the block of a named state of larger degree starts. -/
lemma coneOffset_add_le_of_checkConeOrder (h : checkConeOrder cert Ys = true)
    {k l : Fin Ys.length} (hkl : Ys[k].lastBlockLength < Ys[l].lastBlockLength) :
    coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card ≤ coneOffset Ys l := by
  refine coneOffset_add_le k.isLt (lt_of_not_ge fun hle => ?_)
  obtain rfl | hlt := (Fin.le_def.2 hle).eq_or_lt
  · exact hkl.false
  · exact hkl.not_ge (List.pairwise_iff_getElem.1
      (pairwise_lastBlockLength_of_checkConeOrder h) l k l.isLt k.isLt hlt)

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- A component between the blocks of two named states of the same degree stays in one block. -/
lemma eq_of_mem_components_of_checkConeOrder (h : checkConeOrder cert Ys = true)
    {x : RawComponent S V 2} (hx : x ∈ cert.components) {k l : Fin Ys.length}
    (hk : coneBlock Ys x.src = k) (hl : coneBlock Ys x.tgt = l)
    (hkl : Ys[k].lastBlockLength = Ys[l].lastBlockLength) : k = l := by
  simp only [checkConeOrder, Bool.and_eq_true, List.all_eq_true] at h
  simpa [hk, hl, Fin.val_inj, show Ys[k.1].lastBlockLength = _ from hkl] using h.2 x hx

/-- **Soundness of the test of the order.** There are no components between the blocks of different
named states of the same degree. -/
theorem leftComponent_eq_zero_of_checkConeOrder (h : checkConeOrder cert Ys = true)
    {k l : Fin Ys.length} (hne : k ≠ l) (hkl : Ys[k].lastBlockLength = Ys[l].lastBlockLength)
    (a b : Fin cert.summands.length) (ha₁ : coneOffset Ys k ≤ a)
    (ha₂ : a < coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card) (hb₁ : coneOffset Ys l ≤ b)
    (hb₂ : b < coneOffset Ys l + 2 ^ Ys[l].blackCrossings.card) :
    leftComponent (𝕋) a b = 0 := by
  have hnil : cert.dElt a b = [] := RawCertificate.dElt_eq_nil fun x hx ha hb =>
    hne (eq_of_mem_components_of_checkConeOrder h hx (ha ▸ coneBlock_eq k.isLt ha₁ ha₂)
      (hb ▸ coneBlock_eq l.isLt hb₁ hb₂) hkl)
  rw [leftComponent_eq_unop_flip_interp_dElt hcert a b rfl rfl, hnil, RawElt.interp_nil, map_zero,
    MulOpposite.unop_zero]

variable [LinearOrder V]

/-! ## The components between the blocks -/

/-- **Soundness of the test of the components between the blocks.** -/
theorem leftComponent_eq_moveElt_of_checkConeMoves (h : checkConeMoves θ P cert Ys = true)
    {k l : Fin Ys.length} (hkl : Ys[k].lastBlockLength = Ys[l].lastBlockLength + 1)
    (a b : (𝕋).ι) (ha : Fin.val (n := cert.summands.length) a = coneOffset Ys k)
    (hb : Fin.val (n := cert.summands.length) b = coneOffset Ys l) :
    leftComponent (𝕋) a b = moveElt θ Ys[k] Ys[l] := by
  have h' := List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_finRange k)) l
    (List.mem_finRange l)
  exact leftComponent_eq_moveElt_of_checkMoveElt hcert a b ha hb
    ((Bool.or_eq_true_iff.1 h').resolve_left fun hne => of_decide_eq_true hne hkl)

end Soundness

/-! ## The iterated cone and the projective resolution -/

section Resolution

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] [LinearOrder V] {Γ : SimpleGraph V}
variable [DecidableRel Γ.Adj] {S : Type v} [CommRing S] [DecidableEq S] {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ 2} {cert : RawCertificate S V 2} {Ys : List (KLRWObject P)}
variable (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable (hcert : cert.check θ P = true)

section NamedCone

include hr ht hu

/-- **The six tests of `checkCone` give an iterated cone.** Each test is a separate hypothesis, so
that the tests of a large certificate can be evaluated in separate modules. -/
theorem isNamedCone_of_checks (hYs : checkNamedStates Ys = true)
    (hs : checkConeShape θ P cert Ys = true) (hT : checkTriangular cert = true)
    (hc : checkConeMaps θ P cert Ys = true) (ho : checkConeOrder cert Ys = true)
    (hm : checkConeMoves θ P cert Ys = true) :
    IsNamedCone (cert.toIdempotentSumComplexOfCheck θ P hcert)
      (Fin.val (n := cert.summands.length)) (fun k : Fin Ys.length => Ys[k])
      (fun k => coneOffset Ys k) (fun k => coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card)
      (coneFirst hs) where
  isBlockMinuscule := isBlockMinuscule_getElem_of_checkNamedStates hYs
  eq_of_isFarReachable _ _ := eq_of_isFarReachable_getElem_of_checkNamedStates hYs
  exists_isFarReachable := exists_isFarReachable_getElem_of_checkNamedStates hYs
  rank_eq _ := rfl
  lo_lt_hi _ := Nat.lt_add_of_pos_right (by positivity)
  obj_eq k := (isCubeShape_of_checkConeShape hcert hs k).obj_of_rank_eq rfl
  idem_eq _ := idem_eq_of_checkConeShape hcert hs _
  deg_eq k := (isCubeShape_of_checkConeShape hcert hs k).deg_of_rank_eq rfl
  eq_of_deg_eq k _ := (isCubeShape_of_checkConeShape hcert hs k).eq_of_deg_eq rfl
  exists_mem := exists_coneOffset_le hs
  disjoint k l h := (lt_or_gt_of_ne h).imp (coneOffset_add_le k.isLt) (coneOffset_add_le l.isLt)
  hi_le_lo _ _ := coneOffset_add_le_of_checkConeOrder ho
  isTriangular := isTriangular_of_checkTriangular hcert hT
  isResolutionOn_block k :=
    (isBlockMinuscule_getElem_of_checkNamedStates hYs k).isResolutionOn_standardIdeal hr ht hu
      (isTriangular_of_checkTriangular hcert hT) (isCubeShape_of_checkConeShape hcert hs k)
      (hasCubeMaps_of_checkConeMaps hcert hc k) rfl
  leftComponent_eq_zero _ _ := leftComponent_eq_zero_of_checkConeOrder hcert ho
  leftComponent_eq_moveElt _ _ h :=
    leftComponent_eq_moveElt_of_checkConeMoves hcert hm h _ _ rfl rfl

/-- **Soundness of `checkCone`.** If a certificate passes `RawCertificate.check` and `checkCone` for
the named states `Ys`, and the parameters are units, its complex is an iterated cone over the named
states. -/
theorem isNamedCone_of_checkCone (h : checkCone θ P cert Ys = true) :
    IsNamedCone (cert.toIdempotentSumComplexOfCheck θ P hcert)
      (Fin.val (n := cert.summands.length)) (fun k : Fin Ys.length => Ys[k])
      (fun k => coneOffset Ys k) (fun k => coneOffset Ys k + 2 ^ Ys[k].blackCrossings.card)
      (coneFirst (checkCone_iff.1 h).2.1) :=
  have ⟨hYs, hs, hT, hc, ho, hm⟩ := checkCone_iff.1 h
  isNamedCone_of_checks hr ht hu hcert hYs hs hT hc ho hm

end NamedCone

variable (h : checkCone θ P cert Ys = true) (k₀ : Fin Ys.length)
  (hk₀ : Ys[k₀].lastBlockLength = 0)

/-- **The projective resolution of a cup module from a certificate.** Let `P` have weight zero, and
let the parameters be units. If a certificate passes `RawCertificate.check`, and `checkCone` for the
named states `Ys`, and the last strand of `Ys[k₀]` is red, then its complex of projective left
modules is a projective resolution of the cup module of `Ys[k₀]`, the submodule of `A / A f A`
generated by the class of the idempotent of `Ys[k₀]`. Here `f` is the violated idempotent. -/
noncomputable def coneCertificateResolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (Submodule.span (KLRWAlg θ P)
      {(Submodule.Quotient.mk (idemMorph θ Ys[k₀]) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)})) :=
  (isNamedCone_of_checkCone hr ht hu hcert h).projectiveResolution hw hr ht hu
    fun _ hl => eq_of_lastBlockLength_getElem_eq_zero_of_checkNamedStates
      (checkCone_iff.1 h).1 hl hk₀

/-- The complex of `coneCertificateResolution` is the complex of projective left modules of the
certificate. -/
@[simp] lemma coneCertificateResolution_complex :
    (coneCertificateResolution hw hr ht hu hcert h k₀ hk₀).complex =
      leftChainComplex (cert.toIdempotentSumComplexOfCheck θ P hcert) := rfl

end Resolution

end KLRW.Certificate
