/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.Enumeration
public import KLRW.Certificate.Cube
public import KLRW.Certificate.RawMatrixSoundness
public import KLRW.FreeStrand.CubeResolution

/-! # A certificate that is a cube is a projective resolution

Let `cert` be a raw certificate that passes `RawCertificate.check`, with the complex `T`. This file
proves that `checkCube` (`KLRW/Certificate/Cube.lean`) is sound: if it succeeds for a state `Y` and
a set `B` of glued crossings, then `T` has a triangular differential, and the shape and the leading
maps of the cube of `(Y, B)`. With `KLRW.standardModuleResolution` this gives a projective
resolution of the standard module of `Y`, if the blocks of `Y` are minuscule words, the parameters
are units and `B` is the set of all crossings with a black right strand. Exactness needs no
computation.

## Main definitions

* `cubeCertificateResolution`: the projective resolution of a standard module that a certificate
  describes.

## Main statements

* `isCubeShape_of_checkCubeShape`, `isTriangular_of_checkTriangular`,
  `hasCubeMaps_of_checkCubeMaps`: the soundness of the three tests of `checkCube`.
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

variable {S V : Type*} [DecidableEq V] [Fintype V] {numRed : ℕ} {Γ : SimpleGraph V}
variable [CommRing S] {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}

/-- The raw word `pushRightWord` is the diagram in which one strand moves to the right. -/
lemma interp_pushRightWord (Y : KLRWObject P) (a q : ℕ) :
    (pushRightWord Y a q).interp θ P = pushRightMorph θ Y a q := by
  rw [pushRightWord, RawWord.interp_mk_toList, interpGens_of_toOps?_eq_some θ (toOps?_map_cross _),
    pushRightMorph_eq_wordMorph]

variable [DecidableRel Γ.Adj] [DecidableEq S] {cert : RawCertificate S V numRed}
variable (hcert : cert.check θ P = true) {lo : ℕ} {Y : KLRWObject P}
variable {B : Finset (Fin (P.numStrands - 1))}

local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The left components of the complex of a certificate are the reflections of the entries of its
differential. -/
lemma leftComponent_eq_unop_flip_interp_dElt (a b : (𝕋).ι) {i j : ℕ}
    (ha : Fin.val (n := cert.summands.length) a = i)
    (hb : Fin.val (n := cert.summands.length) b = j) :
    leftComponent (𝕋) a b = (KLRWAlg.flip θ (RawElt.interp θ P (cert.dElt i j))).unop := by
  subst ha hb
  rfl

/-- **Soundness of the test of triangularity.** The index of a summand is a rank function for which
the differential is triangular. -/
theorem isTriangular_of_checkTriangular (h : checkTriangular cert = true) :
    IsTriangular (𝕋) (Fin.val (n := cert.summands.length)) := fun a b hab => by
  have hnil : cert.dElt (Fin.val (n := cert.summands.length) a)
      (Fin.val (n := cert.summands.length) b) = [] :=
    RawCertificate.dElt_eq_nil fun x hx ha hb => by
      have := of_decide_eq_true (List.all_eq_true.1 h x hx)
      omega
  rw [leftComponent_eq_unop_flip_interp_dElt hcert a b rfl rfl, hnil, RawElt.interp_nil, map_zero,
    MulOpposite.unop_zero]

/-- If all idempotents of the certificate pass `checkIdemEqOne`, they are identities. -/
lemma idem_eq_of_all_checkIdemEqOne (h : cert.summands.all (checkIdemEqOne θ P) = true)
    (a : (𝕋).ι) : (𝕋).idem a = 𝟙 _ :=
  KLRWCat.hom_ext ((cert.idem_val_eq_idemMorph hcert h a).trans (KLRWCat.id_val _).symm)

section Shape

variable (h : checkCubeShape θ P cert Y B = true)
include h

/-- The certificate has as many summands as the cube. -/
lemma length_summands_of_checkCubeShape : cert.summands.length = 2 ^ B.card := by
  simp only [checkCubeShape, Bool.and_eq_true, decide_eq_true_eq] at h
  simpa using congrArg List.length h.1

/-- The summands of the certificate have the states and the degrees of the cube. -/
lemma getElem_summands_of_checkCubeShape {j : ℕ} (hj : j < cert.summands.length)
    (hj' : j < (Y.cubeStates B).length) :
    (cert.summands[j].state, cert.summands[j].hdeg) =
      ((Y.cubeStates B)[j].1.toList, (Y.cubeStates B)[j].2) := by
  simp only [checkCubeShape, Bool.and_eq_true, decide_eq_true_eq] at h
  have := List.getElem_of_eq h.1 (by simpa using hj)
  rwa [List.getElem_map, List.getElem_map] at this

/-- The idempotents of the summands are identities. -/
lemma idem_eq_of_checkCubeShape (a : (𝕋).ι) : (𝕋).idem a = 𝟙 _ :=
  idem_eq_of_all_checkIdemEqOne hcert (Bool.and_eq_true_iff.1 h).2 a

/-- **Soundness of the test of the shape.** The summands of the certificate are those of the
cube. -/
theorem isCubeShape_of_checkCubeShape :
    IsCubeShape (𝕋) (Fin.val (n := cert.summands.length)) 0 0 Y B := by
  have hlen := length_summands_of_checkCubeShape h
  refine ⟨fun a a' _ _ h => Fin.ext h, fun j hj => ⟨⟨j, hlen ▸ hj⟩, (Nat.zero_add j).symm⟩,
    fun a j hj ha => toList_injective ?_, fun a j hj ha => ?_,
    fun a _ _ => idem_eq_of_checkCubeShape hcert h a⟩
  all_goals
    obtain rfl := ha.trans (Nat.zero_add j)
    have hs := getElem_summands_of_checkCubeShape h (Fin.isLt a) hj
  · exact (cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert a).trans (congrArg Prod.fst hs)
  · exact (congrArg Prod.snd hs).trans (Nat.zero_add _).symm

end Shape

/-- **Soundness of the test of the leading maps.** -/
theorem hasCubeMaps_of_checkCubeMaps (h : checkCubeMaps θ P cert lo Y B = true) :
    HasCubeMaps (𝕋) (Fin.val (n := cert.summands.length)) lo Y B := by
  induction Y, B using cubeStates.induct generalizing lo with
  | case1 Y B hB ih₀ ih₁ =>
    rw [checkCubeMaps, dite_eq_left hB, Bool.and_eq_true, Bool.and_eq_true] at h
    refine .cone lo Y B hB (ih₀ h.1.1) (ih₁ h.1.2) fun v w hv hw => ?_
    have h0 := interp_eq_zero_of_isZero_normalize θ h.2
    rw [RawElt.interp_sub, sub_eq_zero, RawElt.interp_singleton, one_smul,
      interp_pushRightWord] at h0
    rw [leftComponent_eq_unop_flip_interp_dElt hcert w v hw hv, h0, unop_flip_pushRightMorph]
  | case2 Y B hB =>
    obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hB
    exact .nil lo Y

end Soundness

/-! ## The projective resolution -/

section Resolution

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type v} [CommRing S] [DecidableEq S] {θ : KLRWParams S Γ} {numRed : ℕ}
variable {P : KLRWStructure Γ numRed} {cert : RawCertificate S V numRed} {Y : KLRWObject P}
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable (hcert : cert.check θ P = true) (hY : Y.IsBlockMinuscule)
  (h : checkCube θ P cert Y Y.blackCrossings = true)

/-- **The projective resolution of a standard module from a certificate.** Let the blocks of `Y` be
minuscule words, and let the parameters be units. If a certificate passes `RawCertificate.check`,
and `checkCube` for `Y` and all crossings with a black right strand, then its complex of projective
left modules is a projective resolution of the standard module of `Y`. -/
noncomputable def cubeCertificateResolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ P) (standardModule θ Y)) :=
  have h' : (checkCubeShape θ P cert Y Y.blackCrossings = true ∧ checkTriangular cert = true) ∧
      checkCubeMaps θ P cert 0 Y Y.blackCrossings = true := by
    simpa only [checkCube, Bool.and_eq_true] using h
  standardModuleResolution hr ht hu hY (isTriangular_of_checkTriangular hcert h'.1.2)
    (isCubeShape_of_checkCubeShape hcert h'.1.1) (hasCubeMaps_of_checkCubeMaps hcert h'.2)
    fun a => (Fin.isLt a).trans_eq (length_summands_of_checkCubeShape h'.1.1)

/-- The complex of `cubeCertificateResolution` is the complex of projective left modules of the
certificate. -/
@[simp] lemma cubeCertificateResolution_complex :
    (cubeCertificateResolution hr ht hu hcert hY h).complex =
      leftChainComplex (cert.toIdempotentSumComplexOfCheck θ P hcert) := rfl

end Resolution

end KLRW.Certificate
