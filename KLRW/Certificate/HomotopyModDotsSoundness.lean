/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.DotsSpan
public import KLRW.Certificate.HomFromWeight
public import KLRW.Certificate.HomotopySoundness
public import KLRW.Exactness.NilpotentLift

/-! # Soundness of the check of a homotopy modulo the dots

`KLRW/Certificate/HomotopyModDots.lean` defines the check `checkStateHomotopyModDots` of a
contracting homotopy modulo the dots at a state `Y`. This file proves that a homotopy that passes
the check gives a contracting homotopy of the complex `M` of morphisms from `Y` into the complex
of the certificate.

The span `𝔪M` of the basis elements with dots is studied in `KLRW/Certificate/DotsSpan.lean`, and
the weights are in `KLRW/Certificate/HomFromWeight.lean`.

## Main statements

* `KLRW.Certificate.isNilpotent_error`: the error `ε = G (G - D h̃ - h̃ D) G` of the map `h̃` given
  by the images of the entries is nilpotent.
* `KLRW.Certificate.hasContractingHomotopy_of_checkStateHomotopyModDots`: **soundness**. A
  homotopy modulo the dots that passes the check gives a contracting homotopy of `M`.
  `hasContractingHomotopy_of_checkStateHomotopyModDotsAuto` is the same for the check with
  boundaries computed by Lean.

## Proof

Let `h̃` be the map that commutes with the dots and is given on the basis elements without dots by
the images of the entries (`dotsExtension`), and `E = G - (D h̃ + h̃ D)`. The two tests modulo the
dots (tests 3 and 4 of `checkEntryModDots`) say that `E` maps the basis elements without dots into
`𝔪M`; since `E` commutes with the dots, `E` maps `M` into `𝔪M`, and so does `ε = G E G`. The test of
the weights (test 2) says that `h̃` preserves the weight, so `ε` does. A family of weight `n` in
`𝔪M` is a combination of basis elements of weight `n` with at least one dot, whose weight without
dots is smaller than `n`. So `ε` lowers the weight without dots of the basis elements, which is
bounded because there are finitely many basis elements without dots: `ε` is nilpotent. Then
`exists_mul_add_mul_eq_of_isNilpotent` (`KLRW/Exactness/NilpotentLift.lean`) gives the contracting
homotopy `G h̃ G (1 + ε + ε² + ⋯)`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening KLRWAlg

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## Reading off the check -/

section Check

variable {hcert : cert.check θ P = true} {Y : KLRWObject P}
  {hom : RawStateHomotopy S V numRed}

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The table of straightened basis elements of the check. -/
local notation "𝕥" => straightTable θ P hom.state (hom.entries.map RawHomotopyEntry.word)

/-- The map `B` that commutes with the dots and is given on the basis elements without dots by
the boundaries of the entries. -/
local notation "𝔹" => dotsExtension hcert Y fun a v => boundaryVec hom.state (hom.boundaryTerms a v)

/-- The map `h̃` that commutes with the dots and is given on the basis elements without dots by
the images of the entries. -/
local notation "𝕙" => dotsExtension hcert Y hom.image

/-- A checked homotopy modulo the dots has a checked entry for every basis element without
dots. -/
lemma exists_checkEntryModDots (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ en, hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en ∧
      checkEntryModDots θ P cert hom 𝕥 en = true := by
  simp only [checkStateHomotopyModDots, checkEntriesModDots, allAsync_eq_all,
    Bool.and_eq_true] at hhom
  exact exists_entry_of_all_basisWords (test := fun _ e => checkEntryModDots θ P cert hom _ e)
    hY hhom.2 a i

/-- **Test 3 of `checkEntryModDots`.** The differential and the map of the boundaries agree
modulo the dots. -/
lemma homD_sub_boundaries_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    ((𝕋).homD S (KLRWCat.of θ Y) - 𝔹 : Module.End S _) z ∈ dotsSpan Y (𝕋) := by
  refine CommutesWithDots.apply_mem_dotsSpan_of_dotless
    ((commutesWithDots_homD Y (𝕋)).sub (commutesWithDots_dotsExtension _)) (fun a i hi => ?_) z
  obtain ⟨en, hen, hchk⟩ := exists_checkEntryModDots hY hhom a i
  simp only [checkEntryModDots, Bool.and_eq_true] at hchk
  have h1 := RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots (hcert := hcert) hY hchk.1.2
  rw [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyD, toHomFrom_straightAt_eq_homBasis hY hi hen,
    RawVec.toHomFrom_termsVec] at h1
  rwa [LinearMap.sub_apply, dotsExtension_homBasis_of_dotless _ hi,
    RawStateHomotopy.boundaryTerms_eq_of_entry? hen]

/-- **Test 4 of `checkEntryModDots`.** `B h̃ + h̃ B` is the idempotent modulo the dots, on the
basis elements without dots. -/
lemma boundaries_homotopy_sub_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0) :
    𝔹 (𝕙 (homBasis Y (𝕋) ⟨a, i⟩)) + 𝕙 (𝔹 (homBasis Y (𝕋) ⟨a, i⟩)) -
      (𝕋).homIdem S _ (homBasis Y (𝕋) ⟨a, i⟩) ∈ dotsSpan Y (𝕋) := by
  obtain ⟨en, hen, hchk⟩ := exists_checkEntryModDots hY hhom a i
  simp only [checkEntryModDots, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨him, -⟩, hbd⟩, -⟩, -⟩, h2⟩ := hchk
  have e2 := RawVec.toHomFrom_mem_dotsSpan_of_isZeroModDots (hcert := hcert) hY h2
  rwa [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyIdem, toHomFrom_straightAt_eq_homBasis hY hi hen,
    toHomFrom_termsVec_dotsExtendTerms hY hi hen him hbd] at e2

/-- **Test 2 of `checkEntryModDots`.** `h̃` maps a basis element to a family of its weight. -/
lemma dotsExtension_image_mem_weightSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true)
    (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    𝕙 (homBasis Y (𝕋) β) ∈ weightSpan hcert Y (basisWeight hcert Y β) := by
  obtain ⟨a, i⟩ := β
  rw [(commutesWithDots_dotsExtension _).apply_homBasis]
  refine homPrecomp_dotsHom_mem_weightSpan ?_ _
  obtain ⟨en, hen, hchk⟩ := exists_checkEntryModDots hY hhom a (dotlessIndex i)
  simp only [checkEntryModDots, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec hen
  rw [dotsExtension_homBasis_of_dotless _ rfl, RawStateHomotopy.image_eq_of_entry? hen, ← hY]
  refine RawVec.toHomFrom_boundaryVec_mem_weightSpan fun t ht => ?_
  rw [hY, hchk.1.1.2 t ht, termWeight, hsrc, hword, ← hY]
  rfl

/-! ## The error is nilpotent -/

/-- The differential. -/
local notation "𝔻" => IdempotentSumComplex.homD S
  (cert.toIdempotentSumComplexOfCheck θ P hcert) (KLRWCat.of θ Y)

/-- The idempotent. -/
local notation "𝔾" => IdempotentSumComplex.homIdem S
  (cert.toIdempotentSumComplexOfCheck θ P hcert) (KLRWCat.of θ Y)

/-- The error `E = G - (D h̃ + h̃ D)`. -/
local notation "𝔼" => 𝔾 - (𝔻 * 𝕙 + 𝕙 * 𝔻)

/-- The error `E = G - (D h̃ + h̃ D)` commutes with the dots. -/
lemma commutesWithDots_error : CommutesWithDots Y (𝕋) (𝔼) :=
  (commutesWithDots_homIdem Y _).sub
    (((commutesWithDots_homD Y _).mul (commutesWithDots_dotsExtension _)).add
      ((commutesWithDots_dotsExtension _).mul (commutesWithDots_homD Y _)))

/-- The error `ε = G E G` commutes with the dots. -/
lemma commutesWithDots_errorMap : CommutesWithDots Y (𝕋) (𝔾 * 𝔼 * 𝔾) :=
  ((commutesWithDots_homIdem Y _).mul commutesWithDots_error).mul (commutesWithDots_homIdem Y _)

/-- The error `G - (D * k + k * D)` of `k` in terms of an approximation `B` of `D`. -/
lemma sub_mul_add_mul_eq {A : Type*} [Ring A] (B D G k : A) :
    G - (D * k + k * D) = -(B * k + k * B - G) - (D - B) * k - k * (D - B) := by
  simp only [sub_mul, mul_sub]
  abel

/-- **The error is zero modulo the dots.** The error `E = G - (D h̃ + h̃ D)` maps everything into
`𝔪M`. -/
lemma error_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) : (𝔼) z ∈ dotsSpan Y (𝕋) := by
  refine commutesWithDots_error.apply_mem_dotsSpan_of_dotless (fun a i hi => ?_) z
  have h1 := neg_mem (boundaries_homotopy_sub_mem_dotsSpan hY hhom hi)
  have h2 := homD_sub_boundaries_mem_dotsSpan hY hhom (𝕙 (homBasis Y (𝕋) ⟨a, i⟩))
  have h3 := (commutesWithDots_dotsExtension hom.image).apply_mem_dotsSpan
    (homD_sub_boundaries_mem_dotsSpan hY hhom (homBasis Y (𝕋) ⟨a, i⟩))
  rw [sub_mul_add_mul_eq 𝔹]
  exact sub_mem (sub_mem h1 h2) h3

/-- The error `ε = G E G` maps everything into `𝔪M`. -/
lemma errorMap_mem_dotsSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) : (𝔾 * 𝔼 * 𝔾) z ∈ dotsSpan Y (𝕋) :=
  (commutesWithDots_homIdem Y _).apply_mem_dotsSpan (error_mem_dotsSpan hY hhom _)

/-- The error `ε = G E G` preserves the weight. -/
lemma errorMap_mem_weightSpan (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true) {n : ℤ}
    {z : (𝕋).HomFrom (KLRWCat.of θ Y)} (hz : z ∈ weightSpan hcert Y n) :
    (𝔾 * 𝔼 * 𝔾) z ∈ weightSpan hcert Y n := by
  have hk {w : (𝕋).HomFrom (KLRWCat.of θ Y)} (hw : w ∈ weightSpan hcert Y n) :
      𝕙 w ∈ weightSpan hcert Y n :=
    apply_mem_weightSpan_of_homBasis (dotsExtension_image_mem_weightSpan hY hhom) hw
  have hG := homIdem_mem_weightSpan hz
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply]
  exact homIdem_mem_weightSpan (sub_mem (homIdem_mem_weightSpan hG)
    (add_mem (homD_mem_weightSpan (hk hG)) (hk (homD_mem_weightSpan hG))))

/-- **The error lowers the weight without dots.** -/
lemma errorMap_homBasis_mem_span (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true)
    (β : Σ a : (𝕋).ι, normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    (𝔾 * 𝔼 * 𝔾) (homBasis Y (𝕋) β) ∈ Submodule.span S
      (homBasis Y (𝕋) '' {γ | dotlessWeight hcert Y γ < dotlessWeight hcert Y β}) := by
  obtain ⟨a, i⟩ := β
  rw [commutesWithDots_errorMap.apply_homBasis]
  refine homPrecomp_dotsHom_mem_span_lt (color_ne_red_of_mem_flatMap Y i.2.2.2.2) ?_
  have hw : basisWeight hcert Y ⟨a, dotlessIndex i⟩ = dotlessWeight hcert Y ⟨a, i⟩ := by
    simp [basisWeight, dotlessIndex, dotlessWeight]
  have h := mem_span_inter_of_mem_weightSpan (errorMap_mem_dotsSpan hY hhom _)
    (errorMap_mem_weightSpan hY hhom (homBasis_mem_weightSpan ⟨a, dotlessIndex i⟩))
  refine Submodule.span_mono (Set.image_mono fun γ hγ => ?_) h
  rw [Set.mem_ofPred_eq, ← hw, ← hγ.2]
  exact dotlessWeight_lt_basisWeight hγ.1

/-- The weights without dots of the basis elements are bounded: there are finitely many basis
elements without dots. -/
lemma exists_bounds_dotlessWeight (hY : Y.toList = hom.state) : ∃ L U : ℤ,
    ∀ β, L ≤ dotlessWeight hcert Y β ∧ dotlessWeight hcert Y β ≤ U := by
  -- The bounds do not depend on the homotopy; `hY` is kept because the statement is public.
  have _ := hY
  obtain ⟨L, hL⟩ := (finite_range_dotlessWeight (hcert := hcert) (Y := Y)).bddBelow
  obtain ⟨U, hU⟩ := (finite_range_dotlessWeight (hcert := hcert) (Y := Y)).bddAbove
  exact ⟨L, U, fun β => ⟨hL (Set.mem_range_self β), hU (Set.mem_range_self β)⟩⟩

/-- **The error is nilpotent.** For a checked homotopy modulo the dots, the error
`G (G - (D h̃ + h̃ D)) G` of the map `h̃` given by the images of the entries is nilpotent. -/
theorem isNilpotent_error (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true) :
    IsNilpotent (𝔾 * 𝔼 * 𝔾) := by
  obtain ⟨L, U, hb⟩ := exists_bounds_dotlessWeight (hcert := hcert) hY
  exact LinearMap.isNilpotent_of_lt (homBasis Y (𝕋)).span_eq hb
    (errorMap_homBasis_mem_span hY hhom)

end Check

/-! ## Soundness -/

/-- **Soundness of the check of a homotopy modulo the dots.** If a homotopy modulo the dots at
the state of `Y` passes `checkStateHomotopyModDots`, then the complex of the morphisms from `Y`
into the complex of the certificate has a contracting homotopy: an `S`-linear `h` with
`D h + h D = G`. Hence it is exact
(`CategoryTheory.IdempotentSumComplex.HasContractingHomotopy.isExactInDegree`). -/
theorem hasContractingHomotopy_of_checkStateHomotopyModDots (hcert : cert.check θ P = true)
    {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopyModDots θ P cert hom = true) :
    (cert.toIdempotentSumComplexOfCheck θ P hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) := by
  obtain ⟨h, hh⟩ := exists_mul_add_mul_eq_of_isNilpotent (LinearMap.ext fun z => homD_homD z)
    (LinearMap.ext fun z => homIdem_homIdem z) (LinearMap.ext fun z => homD_homIdem z)
    (LinearMap.ext fun z => homIdem_homD z) (isNilpotent_error hY hhom)
  exact ⟨h, LinearMap.congr_fun hh⟩

/-- **Soundness of the check of a homotopy modulo the dots with computed boundaries.** If a
homotopy modulo the dots at the state of `Y` passes `checkStateHomotopyModDotsAuto`, which
replaces its boundaries by the candidates of `boundaryModDots` and checks the result, then the
complex of the morphisms from `Y` into the complex of the certificate has a contracting
homotopy. The candidates are not trusted. -/
theorem hasContractingHomotopy_of_checkStateHomotopyModDotsAuto
    (hcert : cert.check θ P = true) {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P}
    (hY : Y.toList = hom.state) (hhom : checkStateHomotopyModDotsAuto θ P cert hom = true) :
    (cert.toIdempotentSumComplexOfCheck θ P hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) :=
  hasContractingHomotopy_of_checkStateHomotopyModDots
    (hom := hom.withBoundariesModDots θ P cert _) hcert hY
    ((checkStateHomotopyModDotsAuto_eq θ P cert hom).symm.trans hhom)

end KLRW.Certificate
