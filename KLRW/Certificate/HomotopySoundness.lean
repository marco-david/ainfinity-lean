/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.HomotopyTerms

/-! # Soundness of the homotopy check

`KLRW/Certificate/Homotopy.lean` defines the data of a homotopy at a state `Y` on the morphisms
from `Y` into the complex of a raw certificate (`KLRW.Certificate.RawStateHomotopy`) and the
finite check `KLRW.Certificate.checkStateHomotopy`. This file proves that a homotopy that passes
the check gives a contracting homotopy (with defects, in general) of the complex of morphisms
from `Y` into the complex `T` of the certificate.

The interpretation of raw families is in `KLRW/Certificate/HomotopyVec.lean`, the basis `homBasis`
of the families of morphisms and the maps `dotsExtension` given by their values on the basis
elements without dots are in `KLRW/Certificate/HomotopyBasis.lean`, and the collecting of terms is
in `KLRW/Certificate/HomotopyTerms.lean`.

## Main statements

* `KLRW.Certificate.homD_eq_dotsExtension`: for a checked homotopy, the differential is given on
  the basis by the boundaries of the entries, extended by the dots.
* `KLRW.Certificate.toHomFrom_termsVec_dotsExtendTerms`: the raw family `D (image) + h (boundary)`
  that the check of an entry computes is the value of these maps on its basis element.
* `KLRW.Certificate.homotopy_dotsExtension`: the identity `D h + h D + r = G` for the maps given
  by a checked homotopy.
* `KLRW.Certificate.exists_homotopy_add_defect_of_checkStateHomotopy`: a checked homotopy gives
  `S`-linear maps `h` and `r` with `D h + h D + r = G`, given on the basis by the images and the
  defects of the homotopy.
* `KLRW.Certificate.hasContractingHomotopy_of_checkStateHomotopy`: if all defects are empty,
  `h` is a contracting homotopy, `D h + h D = G`.

## Proof

The identity `D h + h D + r = G` is linear, so it suffices to check it on the basis elements
$ψ_{\bar v}\, y^e$. All maps involved commute with the dots $y^e$ at `Y`: `D` and `G` by
associativity, `h` and `r` by construction. So it suffices to check it on the basis elements
$ψ_{\bar v}$ without dots (`CommutesWithDots.ext_dotless`). There the check of the
entry of `(a, v)` gives, after interpretation, that `D ψ_{\bar v}` is the combination of basis
elements of the boundary, and that `D (image) + h (boundary) + defect = G ψ_{\bar v}`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
  [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## Reading off the check -/

section Check

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.entry?_spec {hom : RawStateHomotopy S V numRed} {a : ℕ} {v : List ℕ}
    {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    en ∈ hom.entries ∧ en.src = a ∧ en.word = v := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp⟩

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.image_eq_of_entry? {hom : RawStateHomotopy S V numRed} {a : ℕ}
    {v : List ℕ} {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    hom.image a v = basisTermsVec hom.state en.image := by
  rw [RawStateHomotopy.image, RawStateHomotopy.imageTerms, h]
  rfl

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.boundaryTerms_eq_of_entry? {hom : RawStateHomotopy S V numRed} {a : ℕ}
    {v : List ℕ} {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    hom.boundaryTerms a v = en.boundary := by
  rw [RawStateHomotopy.boundaryTerms, h]
  rfl

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.defect_eq_of_entry? {hom : RawStateHomotopy S V numRed} {a : ℕ}
    {v : List ℕ} {en : RawHomotopyEntry S V numRed} (h : hom.entry? a v = some en) :
    hom.defect a v = en.defect := by
  rw [RawStateHomotopy.defect, h]
  rfl

omit [Fintype V] [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- A term passes `checkBasisTerm` if and only if its target is a summand, its word is a basis
word from the state of the summand, and its dots are at black positions. -/
lemma checkBasisTerm_eq_true_iff {st : List (StrandData V numRed)} {t : RawBasisTerm S} :
    checkBasisTerm cert st t = true ↔ ∃ s, cert.summands[t.tgt]? = some s ∧
      isBasisWord s.state st t.word = true ∧
        ∀ p ∈ t.dots, p < st.length ∧ isRedAt st p = false := by
  unfold checkBasisTerm
  cases cert.summands[t.tgt]? <;> simp

@[deprecated (since := "2026-12-28")]
alias checkBoundaryTerm_eq_true_iff := checkBasisTerm_eq_true_iff

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {hcert Y} {hom : RawStateHomotopy S V numRed}

/-- The loop of `RawStateHomotopy.allEntries` and `checkKoszulComparison`: if every basis word from
the state of a summand to the state of `hom` has an entry that passes the test `test`, then every
basis element without dots has an entry that passes `test`. -/
lemma exists_entry_of_all_basisWords (hY : Y.toList = hom.state)
    {test : RawSummand S V numRed → RawHomotopyEntry S V numRed → Bool}
    (h : ((List.range cert.summands.length).all fun a =>
      match cert.summands[a]? with
      | some s => (basisWords s.state hom.state).all fun v =>
          match hom.entry? a v with
          | some e => test s e
          | none => false
      | none => false) = true) (a : (𝕋).ι) (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ e, hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some e ∧
      test cert.summands[Fin.val (n := cert.summands.length) a] e = true := by
  have h1 := List.all_eq_true.1 h _ (List.mem_range.2 a.2)
  rw [List.getElem?_eq_getElem a.2, List.all_eq_true] at h1
  have h2 := h1 _ (map_val_mem_basisWords hY a i)
  cases he : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) with
  | none => simp [he] at h2
  | some en => exact ⟨en, rfl, by simpa [he] using h2⟩

/-- A checked homotopy has a checked entry for every basis element without dots. -/
lemma exists_checkEntry (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ en, hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en ∧
      checkEntry θ P cert hom
        (straightTable θ P hom.state (hom.entries.map (·.word))) en = true := by
  simp only [checkStateHomotopy, checkEntries, RawStateHomotopy.allEntries, allAsync_eq_all,
    Bool.and_eq_true] at hhom
  exact exists_entry_of_all_basisWords (test := fun _ e => checkEntry θ P cert hom _ e) hY
    hhom.2 a i

omit [DecidableRel Γ.Adj] [CommRing S] [DecidableEq S] in
/-- A list of dots at positions that are not red has no dot at a red position. -/
lemma count_eq_zero_of_isRedAt_eq_false {ds : List (Fin P.numStrands)}
    (h : ∀ p ∈ ds, isRedAt Y.toList p.val = false) {p : Fin P.numStrands}
    (hp : (Y.strandSeq p).color = .red) : ds.count p = 0 :=
  List.count_eq_zero_of_not_mem fun hm => by simpa [isRedAt_toList Y p p.2, hp] using h p hm

/-- A checked term of a boundary is a multiple of a basis element. -/
lemma exists_homBasis_of_checkBasisTerm (hY : Y.toList = hom.state) {t : RawBasisTerm S}
    (ht : checkBasisTerm cert hom.state t = true) :
    ∃ (a : (𝕋).ι) (j : normalIndexSet ((𝕋).obj a).toKLRWObject Y) (ds : List (Fin P.numStrands)),
      Fin.val (n := cert.summands.length) a = t.tgt ∧ j.1.2.map (·.val) = t.word ∧
        ds.map (·.val) = t.dots ∧ ∀ p, ds.count p = j.1.1 p := by
  obtain ⟨tgt, coeff, dots, word⟩ := t
  obtain ⟨s, hs, hw, hd⟩ := checkBasisTerm_eq_true_iff.1 ht
  dsimp only at hs hw hd ⊢
  obtain ⟨htgt, rfl⟩ := List.getElem?_eq_some_iff.1 hs
  obtain ⟨a, rfl⟩ : ∃ a : (𝕋).ι, Fin.val (n := cert.summands.length) a = tgt :=
    ⟨⟨tgt, htgt⟩, rfl⟩
  rw [isBasisWord_iff_mem, ← cert.toIdempotentSumComplexOfCheck_obj_toList θ P hcert, ← hY,
    mem_basisWords_toList_iff] at hw
  obtain ⟨w, hw, hn, hc, he⟩ := hw
  lift dots to List (Fin P.numStrands) using fun p hp =>
    (KLRWObject.length_toList Y) ▸ hY ▸ (hd p hp).1 with ds
  exact ⟨a, ⟨(fun p => ds.count p, w), hn, hc, he, fun p => count_eq_zero_of_isRedAt_eq_false
    fun q hq => hY ▸ (hd q.val (List.mem_map_of_mem hq)).2⟩, ds, rfl, hw, rfl, fun p => rfl⟩

@[deprecated (since := "2026-12-28")]
alias exists_homBasis_of_checkBoundaryTerm := exists_homBasis_of_checkBasisTerm

end Check

/-! ## The homotopy -/

section Homotopy

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {hcert Y} {hom : RawStateHomotopy S V numRed}

/-- The basis element of an entry, straightened through the table, has the family of the basis
element. -/
lemma toHomFrom_straightAt_eq_homBasis (hY : Y.toList = hom.state) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0)
    {en : RawHomotopyEntry S V numRed} {ws : List (List ℕ)}
    (hen : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en) :
    RawVec.toHomFrom hcert Y
        [(en.src, straightAt θ P (straightTable θ P hom.state ws) hom.state en.word)] =
      homBasis Y (𝕋) ⟨a, i⟩ := by
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec hen
  rw [RawVec.toHomFrom_straightAt, hsrc, hword, ← hY, RawVec.toHomFrom_conormalWord_nil a i hi,
    one_smul]

/-- The first test of `checkEntry`: the differential of a basis element without dots is the
family of the boundary of its entry. -/
lemma homD_homBasis_eq_toHomFrom_basisTermsVec (hY : Y.toList = hom.state) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0)
    {en : RawHomotopyEntry S V numRed} {ws : List (List ℕ)}
    (hen : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en)
    (hchk : checkEntry θ P cert hom (straightTable θ P hom.state ws) en = true) :
    (𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩) =
      RawVec.toHomFrom hcert Y (basisTermsVec hom.state en.boundary) := by
  simp only [checkEntry, Bool.and_eq_true] at hchk
  have e1 := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert) (Y := Y) hchk.1.2
  rwa [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyD, toHomFrom_straightAt_eq_homBasis hY hi hen,
    RawVec.toHomFrom_termsVec, sub_eq_zero] at e1

@[deprecated (since := "2026-12-28")]
alias homD_homBasis_eq_toHomFrom_boundaryVec := homD_homBasis_eq_toHomFrom_basisTermsVec

/-- The map that commutes with the dots and is given on the basis elements without dots by
expansions `f`, on a checked term: the family of its terms in `dotsExtendTerms`. -/
lemma dotsExtension_toHomFrom_basisTerm (hY : Y.toList = hom.state)
    (f : ℕ → List ℕ → List (RawBasisTerm S)) {t : RawBasisTerm S}
    (ht : checkBasisTerm cert hom.state t = true) :
    dotsExtension hcert Y (fun a v => basisTermsVec hom.state (f a v))
        (RawVec.toHomFrom hcert Y [(t.tgt, [(t.coeff, conormalWord hom.state t.dots t.word)])]) =
      RawVec.toHomFrom hcert Y (basisTermsVec hom.state ((f t.tgt t.word).map
        fun u => ⟨u.tgt, t.coeff * u.coeff, u.dots ++ t.dots, u.word⟩)) := by
  rw [← RawVec.precomp_basisTermsVec]
  obtain ⟨a, j, ds, ha, hj, hds, hc⟩ := exists_homBasis_of_checkBasisTerm hY ht
  rw [← ha, ← hj, ← hds, ← hY, RawVec.toHomFrom_conormalWord a j hc, map_smul,
    dotsExtension_homBasis _ a j hc, ← homPrecomp_smul, RawVec.toHomFrom_precomp]
  rw [RawElt.interp_singleton, interp_mk_map_dot]
  rfl

@[deprecated (since := "2026-12-28")]
alias dotsExtension_toHomFrom_boundaryTerm := dotsExtension_toHomFrom_basisTerm

/-- The map that commutes with the dots and is given on the basis elements without dots by
expansions `f`, on a checked expansion: the family of `dotsExtendTerms f`. -/
lemma dotsExtension_toHomFrom_basisTermsVec (hY : Y.toList = hom.state)
    (f : ℕ → List ℕ → List (RawBasisTerm S)) {bd : List (RawBasisTerm S)}
    (hbd : ∀ t ∈ bd, checkBasisTerm cert hom.state t = true) :
    dotsExtension hcert Y (fun a v => basisTermsVec hom.state (f a v))
        (RawVec.toHomFrom hcert Y (basisTermsVec hom.state bd)) =
      RawVec.toHomFrom hcert Y (basisTermsVec hom.state (dotsExtendTerms f bd)) := by
  induction bd with
  | nil =>
    rw [basisTermsVec, List.map_nil, RawVec.toHomFrom_nil, map_zero, dotsExtendTerms,
      List.flatMap_nil, basisTermsVec, List.map_nil, RawVec.toHomFrom_nil]
  | cons t bd ih =>
    have hab : dotsExtendTerms f (t :: bd) = (f t.tgt t.word).map (fun u =>
        ⟨u.tgt, t.coeff * u.coeff, u.dots ++ t.dots, u.word⟩) ++ dotsExtendTerms f bd :=
      List.flatMap_cons
    rw [hab, basisTermsVec_append, RawVec.toHomFrom_append, basisTermsVec_cons,
      RawVec.toHomFrom_cons, map_add, ih fun s hs => hbd s (List.mem_cons_of_mem t hs),
      dotsExtension_toHomFrom_basisTerm hY f (hbd t List.mem_cons_self)]

@[deprecated (since := "2026-12-28")]
alias dotsExtension_toHomFrom_boundaryVec := dotsExtension_toHomFrom_basisTermsVec

/-- **The differential from the boundaries.** For a checked homotopy, the differential is the
map that commutes with the dots and is given on the basis elements without dots by the
boundaries of the entries. -/
lemma homD_eq_dotsExtension (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) :
    (𝕋).homD S _ =
      dotsExtension hcert Y fun a v => basisTermsVec hom.state (hom.boundaryTerms a v) := by
  refine (commutesWithDots_homD Y _).ext_dotless (commutesWithDots_dotsExtension _) fun a i hi => ?_
  obtain ⟨en, hen, hchk⟩ := exists_checkEntry hY hhom a i
  rw [dotsExtension_homBasis_of_dotless _ hi, RawStateHomotopy.boundaryTerms_eq_of_entry? hen,
    homD_homBasis_eq_toHomFrom_basisTermsVec hY hi hen hchk]

/-- The raw family `D (image) + h (boundary)` that the check of an entry computes is the value of
`B h + h B` on its basis element, for the maps `B` and `h` given on the basis elements without
dots by the boundaries and the images of the entries. -/
lemma toHomFrom_termsVec_dotsExtendTerms (hY : Y.toList = hom.state) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0)
    {en : RawHomotopyEntry S V numRed} {ws : List (List ℕ)}
    (hen : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en)
    (him : ∀ t ∈ en.image, checkBasisTerm cert hom.state t = true)
    (hbd : ∀ t ∈ en.boundary, checkBasisTerm cert hom.state t = true) :
    RawVec.toHomFrom hcert Y (termsVec θ P (straightTable θ P hom.state ws) hom.state
        (collectTerms (dotsExtendTerms hom.boundaryTerms en.image ++
          dotsExtendTerms hom.imageTerms en.boundary))) =
      dotsExtension hcert Y (fun a v => basisTermsVec hom.state (hom.boundaryTerms a v))
          (dotsExtension hcert Y hom.image (homBasis Y (𝕋) ⟨a, i⟩)) +
        dotsExtension hcert Y hom.image
          (dotsExtension hcert Y (fun a v => basisTermsVec hom.state (hom.boundaryTerms a v))
            (homBasis Y (𝕋) ⟨a, i⟩)) := by
  rw [RawVec.toHomFrom_termsVec, RawVec.toHomFrom_collectTerms, basisTermsVec_append,
    RawVec.toHomFrom_append, dotsExtension_homBasis_of_dotless _ hi,
    dotsExtension_homBasis_of_dotless _ hi, RawStateHomotopy.image_eq_of_entry? hen,
    RawStateHomotopy.boundaryTerms_eq_of_entry? hen, dotsExtension_toHomFrom_basisTermsVec hY _ him,
    show hom.image = fun a v => basisTermsVec hom.state (hom.imageTerms a v) from rfl,
    dotsExtension_toHomFrom_basisTermsVec hY _ hbd]

/-- The identity `D h + h D + r = G` on a basis element without dots, from the check of its
entry. -/
lemma homotopy_homBasis_of_eq_zero (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) (hi : i.1.1 = 0) :
    (𝕋).homD S _ (dotsExtension hcert Y hom.image (homBasis Y (𝕋) ⟨a, i⟩)) +
        dotsExtension hcert Y hom.image ((𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩)) +
        dotsExtension hcert Y hom.defect (homBasis Y (𝕋) ⟨a, i⟩) =
      (𝕋).homIdem S _ (homBasis Y (𝕋) ⟨a, i⟩) := by
  obtain ⟨en, hen, hchk⟩ := exists_checkEntry hY hhom a i
  simp only [checkEntry, Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨him, -⟩, hbd⟩, -⟩, h2⟩ := hchk
  have e2 := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert) (Y := Y) h2
  rwa [RawVec.toHomFrom_sub, RawVec.toHomFrom_append, RawVec.toHomFrom_applyIdem,
    toHomFrom_straightAt_eq_homBasis hY hi hen,
    toHomFrom_termsVec_dotsExtendTerms hY hi hen him hbd,
    ← homD_eq_dotsExtension hY hhom, ← RawStateHomotopy.defect_eq_of_entry? hen,
    ← dotsExtension_homBasis_of_dotless hom.defect hi, sub_eq_zero] at e2

/-- **The homotopy identity.** The maps `h` and `r` given on the basis by the images and the
defects of a checked homotopy satisfy `D h + h D + r = G`. -/
theorem homotopy_dotsExtension (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    (𝕋).homD S _ (dotsExtension hcert Y hom.image z) +
        dotsExtension hcert Y hom.image ((𝕋).homD S _ z) + dotsExtension hcert Y hom.defect z =
      (𝕋).homIdem S _ z := by
  have hh := commutesWithDots_dotsExtension (hcert := hcert) (Y := Y) hom.image
  have hD := commutesWithDots_homD Y (𝕋)
  exact LinearMap.congr_fun ((((hD.mul hh).add (hh.mul hD)).add
    (commutesWithDots_dotsExtension hom.defect)).ext_dotless (commutesWithDots_homIdem Y _)
      (homotopy_homBasis_of_eq_zero hY hhom)) z

end Homotopy

/-! ## Soundness -/

section Soundness

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawStateHomotopy.defect_eq_nil {hom : RawStateHomotopy S V numRed}
    (hdef : ∀ e ∈ hom.entries, e.defect = []) (a : ℕ) (v : List ℕ) : hom.defect a v = [] := by
  cases h : hom.entry? a v with
  | none => rw [RawStateHomotopy.defect, h]; rfl
  | some en =>
    rw [RawStateHomotopy.defect_eq_of_entry? h, hdef en (RawStateHomotopy.entry?_spec h).1]

/-- If all defects of a homotopy are empty, the map `r` of its defects is zero. -/
lemma dotsExtension_defect_eq_zero {hcert : cert.check θ P = true} {Y : KLRWObject P}
    {hom : RawStateHomotopy S V numRed} (hdef : ∀ e ∈ hom.entries, e.defect = []) :
    dotsExtension hcert Y hom.defect = 0 :=
  (homBasis Y _).ext fun ⟨a, i⟩ => by
    rw [dotsExtension_homBasis _ a i (count_flatMap_finRange_replicate i.1.1),
      RawStateHomotopy.defect_eq_nil hdef, RawVec.toHomFrom_nil, map_zero, LinearMap.zero_apply]

/-- **Soundness of the homotopy check, with defects.** If a homotopy at the state `Y` passes
`checkStateHomotopy`, there are `S`-linear maps `h` and `r` on the families of morphisms from
`Y` into the complex of the certificate with `D h + h D + r = G`. On the basis element
$ψ_{\bar v}\, y^e$ at the summand `a` (`homBasis`), `h` and `r` are the families of the image
and of the defect of the entry of `(a, v)`, composed with dots `ds` with `e p` dots at each
position `p`. -/
theorem exists_homotopy_add_defect_of_checkStateHomotopy (hcert : cert.check θ P = true)
    {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true) :
    ∃ h r : (cert.toIdempotentSumComplexOfCheck θ P hcert).HomFrom (KLRWCat.of θ Y) →ₗ[S]
        (cert.toIdempotentSumComplexOfCheck θ P hcert).HomFrom (KLRWCat.of θ Y),
      (∀ z, (cert.toIdempotentSumComplexOfCheck θ P hcert).homD S _ (h z) +
          h ((cert.toIdempotentSumComplexOfCheck θ P hcert).homD S _ z) + r z =
        (cert.toIdempotentSumComplexOfCheck θ P hcert).homIdem S _ z) ∧
      ∀ (a : (cert.toIdempotentSumComplexOfCheck θ P hcert).ι)
        (i : normalIndexSet ((cert.toIdempotentSumComplexOfCheck θ P hcert).obj a).toKLRWObject
          Y) (ds : List (Fin P.numStrands)), (∀ p, ds.count p = i.1.1 p) →
        h (homBasis Y _ ⟨a, i⟩) = RawVec.toHomFrom hcert Y
          (RawVec.precomp [(1, ⟨hom.state, (ds.map (·.val)).map RawGen.dot⟩)]
            (hom.image (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)))) ∧
        r (homBasis Y _ ⟨a, i⟩) = RawVec.toHomFrom hcert Y
          (RawVec.precomp [(1, ⟨hom.state, (ds.map (·.val)).map RawGen.dot⟩)]
            (hom.defect (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)))) :=
  ⟨dotsExtension hcert Y hom.image, dotsExtension hcert Y hom.defect,
    homotopy_dotsExtension hY hhom, fun a i _ hds =>
      ⟨by rw [dotsExtension_homBasis_eq_toHomFrom _ a i hds, hY],
        by rw [dotsExtension_homBasis_eq_toHomFrom _ a i hds, hY]⟩⟩

/-- **Soundness of the homotopy check.** If a homotopy at the state `Y` with empty defects
passes `checkStateHomotopy`, then the complex of the morphisms from `Y` into the complex of the
certificate has a contracting homotopy: an `S`-linear `h` with `D h + h D = G`. Hence it is exact
(`CategoryTheory.IdempotentSumComplex.HasContractingHomotopy.isExactInDegree`). -/
theorem hasContractingHomotopy_of_checkStateHomotopy (hcert : cert.check θ P = true)
    {hom : RawStateHomotopy S V numRed} {Y : KLRWObject P} (hY : Y.toList = hom.state)
    (hhom : checkStateHomotopy θ P cert hom = true)
    (hdef : ∀ e ∈ hom.entries, e.defect = []) :
    (cert.toIdempotentSumComplexOfCheck θ P hcert).HasContractingHomotopy S
      (KLRWCat.of θ Y) :=
  ⟨dotsExtension hcert Y hom.image, fun z => by
    simpa [dotsExtension_defect_eq_zero hdef] using homotopy_dotsExtension hY hhom z⟩

end Soundness

end KLRW.Certificate
