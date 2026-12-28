/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.KoszulInterpretation
public import KLRW.Exactness.KoszulComparison

/-! # Soundness of the Koszul comparison check

`KLRW/Certificate/Koszul.lean` defines the data of a comparison, at a state `Y`, of the complex
`Q` of the morphisms from `Y` into the complex `T` of a raw certificate with the Koszul complex
`K` of the dots on the black strands of `Y` (`KLRW.Certificate.RawKoszulComparison`), and the
finite check `KLRW.Certificate.checkKoszulComparison`. This file proves that a comparison that
passes the check shows that `Q` is exact in positive degrees, on the image of the idempotent.

## Main definitions

* `KLRW.Certificate.koszulLift`: the map `g : K → Q` of a comparison.
* `KLRW.Certificate.koszulProj`: the map `p : Q → K` of a comparison.

## Main statements

* `KLRW.Certificate.dotsExtension_defect_eq`: the defects of the homotopy of a checked comparison
  are `g ∘ p`.
* `KLRW.Certificate.homD_koszulLift`, `KLRW.Certificate.koszulProj_homD`: `g` and `p` are chain
  maps.
* `KLRW.Certificate.hasKoszulComparison_of_checkKoszulComparison`: the maps `h`, `g` and `p`
  are a comparison with the Koszul complex
  (`CategoryTheory.IdempotentSumComplex.HasKoszulComparison`), so every cycle of positive degree
  in the image of the idempotent is a boundary.

## Proof

Let `h` and `r` be the maps of the homotopy of the comparison, so that `D h + h D + r = G`
(`KLRW.Certificate.homotopy_dotsExtension`). The check gives `r = g ∘ p`, and that `g` and `p`
are chain maps; `p` maps the degree `n` to the sets with `n` elements. Exactness follows by
`CategoryTheory.IdempotentSumComplex.HasKoszulComparison.isExactInDegree_succ`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening MvPolynomial

variable {S V : Type*} {numRed : ℕ} [CommRing S] [DecidableEq V] [Fintype V]
  {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed}
variable {cert : RawCertificate S V numRed}

/-! ## Reading off the check -/

section Check

variable {c : RawKoszulComparison S V numRed}

omit [CommRing S] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma mem_blackPositions_of_checkBasisTerm {st : List (StrandData V numRed)}
    {t : RawBasisTerm S} (ht : checkBasisTerm cert st t = true) {p : ℕ} (hp : p ∈ t.dots) :
    p ∈ blackPositions st := by
  obtain ⟨-, -, -, hd⟩ := checkBasisTerm_eq_true_iff.1 ht
  exact mem_blackPositions.2 (hd p hp)

@[deprecated (since := "2026-12-28")]
alias mem_blackPositions_of_checkBoundaryTerm := mem_blackPositions_of_checkBasisTerm

omit [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawKoszulComparison.toStateHomotopy_entry? (a : ℕ) (v : List ℕ) :
    c.toStateHomotopy.entry? a v = (c.hom.entry? a v).map fun e =>
      { e with defect := c.applyLift (c.projAt e.src e.word) } := by
  simp only [RawStateHomotopy.entry?, RawKoszulComparison.toStateHomotopy, List.find?_map]
  rfl

omit [Fintype V] [DecidableEq S] in
lemma RawKoszulComparison.toStateHomotopy_defect {a : ℕ} {v : List ℕ}
    {e : RawHomotopyEntry S V numRed} (h : c.hom.entry? a v = some e) :
    c.toStateHomotopy.defect a v = c.applyLift (c.projAt a v) := by
  obtain ⟨-, rfl, rfl⟩ := RawStateHomotopy.entry?_spec h
  rw [RawStateHomotopy.defect, RawKoszulComparison.toStateHomotopy_entry?, h]
  rfl

omit [Fintype V] in
lemma RawKoszulComparison.checkProj_spec {hdeg : ℕ} {e : RawHomotopyEntry S V numRed}
    (h : c.checkProj θ P hdeg e = true) :
    (c.projAt e.src e.word).isValid c.hom.state = true ∧
      (∀ t ∈ c.projAt e.src e.word, t.1.length = hdeg) ∧
      RawKoszulVec.isZero θ P c.hom.state
        (((c.projAt e.src e.word).applyD).sub (c.applyProj e.boundary)) = true := by
  simp only [RawKoszulComparison.checkProj, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma checkStateHomotopy_of_checkKoszulComparison
    (hc : checkKoszulComparison θ P cert c = true) :
    checkStateHomotopy θ P cert c.toStateHomotopy = true := by
  simp only [checkKoszulComparison, Bool.and_eq_true] at hc
  exact hc.1.1

lemma checkLift_of_checkKoszulComparison (hc : checkKoszulComparison θ P cert c = true)
    {J : List ℕ} (hJ : J ∈ (blackPositions c.hom.state).sublists) :
    c.checkLift θ P cert J = true := by
  simp only [checkKoszulComparison, Bool.and_eq_true, List.all_eq_true] at hc
  exact hc.1.2 J hJ

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

variable {hcert Y}

/-- A checked comparison has an entry, which passes `checkProj`, for every basis element without
dots. -/
lemma exists_checkProj (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ e, c.hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some e ∧
      c.checkProj θ P cert.summands[Fin.val (n := cert.summands.length) a].hdeg e = true := by
  simp only [checkKoszulComparison, Bool.and_eq_true] at hc
  exact exists_entry_of_all_basisWords (test := fun s e => c.checkProj θ P s.hdeg e) hY
    hc.2 a i

/-- The image under `p` of a basis element without dots at the summand `a` is valid, and is a
combination of the $e_J$ with `|J|` the degree of `a`. -/
lemma projAt_spec (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    (c.projAt (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val))).isValid Y.toList = true ∧
      ∀ t ∈ c.projAt (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)),
        t.1.length = (𝕋).deg a := by
  obtain ⟨e, he, hchk⟩ := exists_checkProj hY hc a i
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec he
  obtain ⟨hv, hdeg, -⟩ := RawKoszulComparison.checkProj_spec hchk
  rw [← hsrc, ← hword, hY]
  exact ⟨hv, hdeg⟩

/-- The image under `p` of a basis element without dots is valid. -/
lemma isValid_projAt (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    (c.projAt (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val))).isValid Y.toList =
      true :=
  (projAt_spec hY hc a i).1

/-- The image under `p` of a basis element without dots at the summand `a` is a combination of
the $e_J$ with `|J|` the degree of `a`. -/
lemma length_of_mem_projAt (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∀ t ∈ c.projAt (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)),
      t.1.length = (𝕋).deg a :=
  (projAt_spec hY hc a i).2

end Check

/-! ## The maps `g` and `p` -/

section Maps

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

/-- The map `g` of a comparison, from the Koszul complex of the black dots of `Y` to the families
of morphisms from `Y` into the summands of `T`: it is linear over the polynomials in the dots,
and takes $e_F$ to the family of the raw family `c.liftAt (positionsOf F)`. -/
noncomputable def koszulLift (c : RawKoszulComparison S V numRed) :
    (Finset 𝔹 → MvPolynomial 𝔹 S) →ₗ[S] (𝕋).HomFrom (KLRWCat.of θ Y) :=
  ∑ F : Finset 𝔹, ((dotPolyAct θ Y 𝕋).flip
    (RawVec.toHomFrom hcert Y (c.liftAt (positionsOf F)))).comp (LinearMap.proj F)

/-- The map `p` of a comparison, from the families of morphisms from `Y` into the summands of `T`
to the Koszul complex of the black dots of `Y`: it takes the basis element $ψ_{\bar v}\, y^e$ at
the summand `a` to $y^e$ times the element of the raw element `c.projAt a v`. -/
noncomputable def koszulProj (c : RawKoszulComparison S V numRed) :
    (𝕋).HomFrom (KLRWCat.of θ Y) →ₗ[S] (Finset 𝔹 → MvPolynomial 𝔹 S) :=
  (homBasis Y (𝕋)).constr S fun β => dotMono S Y β.2.1.1 •
    RawKoszulVec.toKoszul Y (c.projAt (Fin.val (n := cert.summands.length) β.1)
      (β.2.1.2.map (·.val)))

variable {hcert Y} {c : RawKoszulComparison S V numRed}

lemma koszulLift_apply (x : Finset 𝔹 → MvPolynomial 𝔹 S) :
    koszulLift hcert Y c x =
      ∑ F, dotPolyAct θ Y 𝕋 (x F) (RawVec.toHomFrom hcert Y (c.liftAt (positionsOf F))) := by
  simp [koszulLift]

lemma koszulLift_single (F : Finset 𝔹) (m : MvPolynomial 𝔹 S) :
    koszulLift hcert Y c (Pi.single F m) =
      dotPolyAct θ Y 𝕋 m (RawVec.toHomFrom hcert Y (c.liftAt (positionsOf F))) := by
  rw [koszulLift_apply, Finset.sum_eq_single F (fun G _ hG => by
    rw [Pi.single_eq_of_ne hG, map_zero, LinearMap.zero_apply]) (by simp), Pi.single_eq_same]

/-- `g` is linear over the polynomials in the dots. -/
lemma koszulLift_smul (m : MvPolynomial 𝔹 S) (x : Finset 𝔹 → MvPolynomial 𝔹 S) :
    koszulLift hcert Y c (m • x) = dotPolyAct θ Y 𝕋 m (koszulLift hcert Y c x) := by
  simp only [koszulLift_apply, Pi.smul_apply, smul_eq_mul, map_sum, dotPolyAct_mul]

/-- Composing a raw family after a valid raw polynomial in the dots is the action of its
polynomial. -/
lemma RawVec.toHomFrom_precomp_toElt {f : RawPoly S} (hf : f.isValid Y.toList = true)
    (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.precomp (f.toElt Y.toList) x) =
      dotPolyAct θ Y 𝕋 (f.toPoly Y) (RawVec.toHomFrom hcert Y x) :=
  RawVec.toHomFrom_precomp (RawPoly.interp_toElt θ hf).symm x

/-- `g` on the element of a valid raw element is the family of `applyLift`. -/
lemma koszulLift_toKoszul (hY : Y.toList = c.hom.state) {x : RawKoszulVec S}
    (hx : x.isValid Y.toList = true) :
    koszulLift hcert Y c (RawKoszulVec.toKoszul Y x) =
      RawVec.toHomFrom hcert Y (c.applyLift x) := by
  rw [RawKoszulVec.isValid_iff] at hx
  rw [RawKoszulComparison.applyLift, RawVec.toHomFrom_flatMap, RawKoszulVec.toKoszul,
    map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  obtain ⟨hJ, hb, hf⟩ := hx t ht
  rw [Function.comp_apply, koszulLift_single, positionsOf_finsetOfPositions hJ hb, ← hY,
    RawVec.toHomFrom_precomp_toElt hf]

lemma koszulProj_homBasis (a : (𝕋).ι) (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    koszulProj hcert Y c (homBasis Y (𝕋) ⟨a, i⟩) = dotMono S Y i.1.1 •
      RawKoszulVec.toKoszul Y (c.projAt (Fin.val (n := cert.summands.length) a)
        (i.1.2.map (·.val))) :=
  Module.Basis.constr_basis _ _ _ _

/-- `p` commutes with the dots at black positions of `Y`. -/
lemma koszulProj_homPrecomp_dotsHom {ds : List (Fin P.numStrands)}
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    koszulProj hcert Y c (homPrecomp S (dotsHom θ Y ds) z) =
      dotMono S Y (fun p => ds.count p) • koszulProj hcert Y c z := by
  suffices key : (koszulProj hcert Y c).comp (homPrecomp S (dotsHom θ Y ds)) =
      dotMono S Y (fun p => ds.count p) • koszulProj hcert Y c from LinearMap.congr_fun key z
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  obtain ⟨j, hj, he⟩ := homPrecomp_dotsHom_homBasis Y (𝕋) a i hds
  rw [LinearMap.comp_apply, he, LinearMap.smul_apply, koszulProj_homBasis, koszulProj_homBasis,
    smul_smul, ← dotMono_add, hj, add_comm (fun p => ds.count p)]
  rfl

end Maps

/-! ## The identities of a checked comparison -/

section Identities

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

variable {hcert Y} {c : RawKoszulComparison S V numRed}

/-- **The defects are `g ∘ p`.** The defects of the homotopy of a checked comparison are the
composite of `p` and `g`. -/
theorem dotsExtension_defect_eq (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) :
    dotsExtension hcert Y c.toStateHomotopy.defect =
      koszulLift hcert Y c ∘ₗ koszulProj hcert Y c := by
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  have hL := count_flatMap_finRange_replicate i.1.1
  have hblack := color_ne_red_of_mem_flatMap Y i.2.2.2.2
  obtain ⟨e, he, -⟩ := exists_checkProj hY hc a i
  rw [dotsExtension_homBasis _ a i hL, RawKoszulComparison.toStateHomotopy_defect he,
    ← koszulLift_toKoszul hY (isValid_projAt hY hc a i), ← dotPolyHom_dotMono θ hblack,
    ← dotPolyAct_apply, ← koszulLift_smul, LinearMap.comp_apply, koszulProj_homBasis]
  simp only [hL]

/-- Composing a raw family after one dot at a black position, with a coefficient, is the action
of the variable of the dot. -/
lemma RawVec.toHomFrom_precomp_dot {st : List (StrandData V numRed)} (hY : Y.toList = st)
    (q : 𝔹) (s : S) (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.precomp [(s, ⟨st, [.dot q.1.1]⟩)] x) =
      s • dotPolyAct θ Y 𝕋 (X q) (RawVec.toHomFrom hcert Y x) := by
  have hv : RawPoly.isValid Y.toList [(s, [q.1.1])] = true :=
    RawPoly.isValid_iff.2 (by simp [val_mem_blackPositions_toList q])
  subst hY
  refine (RawVec.toHomFrom_precomp_toElt hv x).trans ?_
  rw [RawPoly.toPoly_cons, RawPoly.toPoly_nil, add_zero, List.map_singleton, List.prod_singleton,
    dotVar_val, C_mul', map_smul, LinearMap.smul_apply]

/-- `g` is a chain map at $e_F$: $D\, g(e_F) = \sum_{q ∈ F} ± y_q\, g(e_{F ∖ \{q\}})$. -/
lemma homD_toHomFrom_liftAt (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (F : Finset 𝔹) :
    (𝕋).homD S _ (RawVec.toHomFrom hcert Y (c.liftAt (positionsOf F))) =
      ∑ q ∈ F, Finset.koszulSign q (F.erase q) •
        dotPolyAct θ Y 𝕋 (X q) (RawVec.toHomFrom hcert Y (c.liftAt (positionsOf (F.erase q)))) := by
  have hJ := checkLift_of_checkKoszulComparison hc (J := positionsOf F)
    (by rw [List.mem_sublists, ← hY]; exact positionsOf_sublist_blackPositions F)
  have e := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert) (Y := Y) hJ
  rw [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyD, sub_eq_zero, RawVec.toHomFrom_flatMap,
    sum_map_positionsOf] at e
  rw [e]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [RawVec.toHomFrom_precomp_dot hY, ← positionsOf_erase, koszulSign_positionsOf,
    Int.cast_smul_eq_zsmul]

/-- **`g` is a chain map.** -/
theorem homD_koszulLift (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (x : Finset 𝔹 → MvPolynomial 𝔹 S) :
    (𝕋).homD S _ (koszulLift hcert Y c x) = koszulLift hcert Y c (koszulD x) := by
  suffices key : (𝕋).homD S _ ∘ₗ koszulLift hcert Y c =
      koszulLift hcert Y c ∘ₗ koszulD.restrictScalars S from LinearMap.congr_fun key x
  refine LinearMap.pi_ext fun F m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, koszulLift_single, homD_dotPolyAct,
    homD_toHomFrom_liftAt hY hc, LinearMap.restrictScalars_apply, koszulD_single_eq, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_zsmul, map_zsmul, koszulLift_single, mul_comm, dotPolyAct_mul]

/-- `p` maps a checked term of a boundary to the image of its basis element without dots,
multiplied by the coefficient and the dots of the term. -/
lemma koszulProj_toHomFrom_basisTerm (hY : Y.toList = c.hom.state) {t : RawBasisTerm S}
    (ht : checkBasisTerm cert c.hom.state t = true) :
    koszulProj hcert Y c
        (RawVec.toHomFrom hcert Y [(t.tgt, [(t.coeff, conormalWord c.hom.state t.dots t.word)])]) =
      RawKoszulVec.toKoszul Y ((c.projAt t.tgt t.word).map fun u =>
        (u.1, u.2.mulMonomial t.coeff t.dots)) := by
  obtain ⟨a, j, ds, ha, hj, hds, hcnt⟩ :=
    exists_homBasis_of_checkBasisTerm (hcert := hcert) hY ht
  have hblack := color_ne_red_of_count_eq Y hcnt j.2.2.2.2
  rw [← ha, ← hj, ← hds, ← hY, RawVec.toHomFrom_conormalWord a j hcnt, map_smul,
    koszulProj_homBasis, RawKoszulVec.toKoszul_map_mulMonomial, ← dotMono_count hblack,
    show (fun p => ds.count p) = j.1.1 from funext hcnt, mul_smul, ← algebraMap_eq,
    algebraMap_smul]

@[deprecated (since := "2026-12-28")]
alias koszulProj_toHomFrom_boundaryTerm := koszulProj_toHomFrom_basisTerm

/-- `p` on a checked boundary is `applyProj`. -/
lemma koszulProj_toHomFrom_basisTermsVec (hY : Y.toList = c.hom.state)
    {bd : List (RawBasisTerm S)} (hbd : ∀ t ∈ bd, checkBasisTerm cert c.hom.state t = true) :
    koszulProj hcert Y c (RawVec.toHomFrom hcert Y (basisTermsVec c.hom.state bd)) =
      RawKoszulVec.toKoszul Y (c.applyProj bd) := by
  induction bd with
  | nil =>
    rw [basisTermsVec, List.map_nil, RawVec.toHomFrom_nil, map_zero,
      RawKoszulComparison.applyProj, List.flatMap_nil, RawKoszulVec.toKoszul_nil]
  | cons t bd ih =>
    have he : c.applyProj (t :: bd) = (c.projAt t.tgt t.word).map (fun u =>
        (u.1, u.2.mulMonomial t.coeff t.dots)) ++ c.applyProj bd := List.flatMap_cons
    rw [basisTermsVec_cons, RawVec.toHomFrom_cons, map_add,
      ih fun s hs => hbd s (List.mem_cons_of_mem t hs),
      koszulProj_toHomFrom_basisTerm hY (hbd t List.mem_cons_self), he,
      RawKoszulVec.toKoszul_append]

@[deprecated (since := "2026-12-28")]
alias koszulProj_toHomFrom_boundaryVec := koszulProj_toHomFrom_basisTermsVec

include hcert in
/-- `applyProj` of a checked boundary is valid. -/
lemma isValid_applyProj (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) {bd : List (RawBasisTerm S)}
    (hbd : ∀ t ∈ bd, checkBasisTerm cert c.hom.state t = true) :
    (c.applyProj bd).isValid Y.toList = true := by
  rw [RawKoszulVec.isValid_iff]
  intro u hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨a, j, -, ha, hj, -, -⟩ :=
    exists_homBasis_of_checkBasisTerm (hcert := hcert) hY (hbd t ht)
  have hv := RawKoszulVec.isValid_map_mulMonomial (isValid_projAt hY hc a j) t.coeff
    (ds := t.dots) fun p hp => hY ▸ mem_blackPositions_of_checkBasisTerm (hbd t ht) hp
  rw [ha, hj] at hv
  exact RawKoszulVec.isValid_iff.1 hv u hu

/-- The entry of a basis element without dots in a checked comparison has a checked boundary,
which is the differential of the basis element. -/
lemma homD_homBasis_of_checkKoszulComparison (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) {a : (𝕋).ι}
    {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y} (hi : i.1.1 = 0)
    {e : RawHomotopyEntry S V numRed}
    (he : c.hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some e) :
    (∀ t ∈ e.boundary, checkBasisTerm cert c.hom.state t = true) ∧
      (𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩) =
        RawVec.toHomFrom hcert Y (basisTermsVec c.hom.state e.boundary) := by
  obtain ⟨en, hen, hchk⟩ := exists_checkEntry (hom := c.toStateHomotopy) hY
    (checkStateHomotopy_of_checkKoszulComparison hc) a i
  have hen2 := hen
  rw [RawKoszulComparison.toStateHomotopy_entry?, he, Option.map_some, Option.some_inj] at hen2
  subst hen2
  refine ⟨?_, homD_homBasis_eq_toHomFrom_basisTermsVec (hom := c.toStateHomotopy)
    (en := { e with defect := c.applyLift (c.projAt e.src e.word) }) hY hi hen hchk⟩
  simp only [checkEntry, Bool.and_eq_true, List.all_eq_true] at hchk
  exact hchk.1.1.2

/-- `p` commutes with the differentials on a basis element without dots, by the check of `p`. -/
lemma koszulProj_homD_homBasis_of_eq_zero (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) (hi : i.1.1 = 0) :
    koszulProj hcert Y c ((𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩)) =
      koszulD (koszulProj hcert Y c (homBasis Y (𝕋) ⟨a, i⟩)) := by
  obtain ⟨e, he, hchk⟩ := exists_checkProj hY hc a i
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec he
  obtain ⟨hv, -, hz⟩ := RawKoszulComparison.checkProj_spec hchk
  obtain ⟨hbd, hD⟩ := homD_homBasis_of_checkKoszulComparison hY hc hi he
  rw [← hY] at hv hz
  have e0 := RawKoszulVec.toKoszul_eq_zero_of_isZero θ (RawKoszulVec.isValid_sub
    (RawKoszulVec.isValid_applyD hv) (isValid_applyProj (hcert := hcert) hY hc hbd)) hz
  rw [RawKoszulVec.toKoszul_sub, sub_eq_zero, RawKoszulVec.toKoszul_applyD hv] at e0
  rw [hD, koszulProj_toHomFrom_basisTermsVec hY hbd, koszulProj_homBasis, hi, dotMono_zero,
    one_smul, ← hsrc, ← hword, e0]

end Identities

/-! ## Soundness -/

section Soundness

variable (hcert : cert.check θ P = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P hcert

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

variable {hcert Y} {c : RawKoszulComparison S V numRed}

/-- **`p` is a chain map.** -/
theorem koszulProj_homD (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    koszulProj hcert Y c ((𝕋).homD S _ z) = koszulD (koszulProj hcert Y c z) := by
  suffices key : koszulProj hcert Y c ∘ₗ (𝕋).homD S _ =
      koszulD.restrictScalars S ∘ₗ koszulProj hcert Y c from LinearMap.congr_fun key z
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  have hblack := color_ne_red_of_mem_flatMap Y i.2.2.2.2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    homBasis_eq_homPrecomp_dotlessIndex Y (𝕋) a i,
    homD_homPrecomp, koszulProj_homPrecomp_dotsHom hblack, koszulProj_homPrecomp_dotsHom hblack,
    map_smul, koszulProj_homD_homBasis_of_eq_zero hY hc a _ rfl]

lemma homRestrict_homBasis (n : ℕ) (a : (𝕋).ι) (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    (𝕋).homRestrict S _ n (homBasis Y (𝕋) ⟨a, i⟩) =
      if (𝕋).deg a = n then homBasis Y (𝕋) ⟨a, i⟩ else 0 := by
  funext b
  rw [homRestrict_apply, homBasis_apply]
  by_cases hb : b = a
  · subst hb
    split_ifs <;> rfl
  · rw [Pi.single_eq_of_ne hb]
    split_ifs <;> simp [Pi.single_eq_of_ne hb]

/-- `p` maps the degree `n` to the sets with `n` elements. -/
lemma koszulProj_homRestrict_apply (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) {n : ℕ} {F : Finset 𝔹} (hF : F.card ≠ n)
    (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    koszulProj hcert Y c ((𝕋).homRestrict S _ n z) F = 0 := by
  suffices key : LinearMap.proj F ∘ₗ koszulProj hcert Y c ∘ₗ (𝕋).homRestrict S _ n = 0 from
    LinearMap.congr_fun key z
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, homRestrict_homBasis, LinearMap.zero_apply]
  split_ifs with ha
  · rw [koszulProj_homBasis, LinearMap.proj_apply, Pi.smul_apply,
      RawKoszulVec.toKoszul_apply_eq_zero (isValid_projAt hY hc a i)
        (fun t ht => (length_of_mem_projAt hY hc a i t ht).trans ha) hF, smul_zero]
  · rw [map_zero, map_zero]

end Soundness

/-- **Soundness of the Koszul comparison check.** At a state `Y` with a checked comparison, the
complex of the morphisms from `Y` into the complex of the certificate has a comparison with the
Koszul complex of the black dots of `Y`: the maps `h`, `g` and `p` of the comparison. Hence it
is exact in positive degrees
(`CategoryTheory.IdempotentSumComplex.HasKoszulComparison.isExactInDegree_succ`). -/
theorem hasKoszulComparison_of_checkKoszulComparison (hcert : cert.check θ P = true)
    {c : RawKoszulComparison S V numRed} {Y : KLRWObject P} (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P cert c = true) :
    (cert.toIdempotentSumComplexOfCheck θ P hcert).HasKoszulComparison S (KLRWCat.of θ Y)
      {p : Fin P.numStrands // (Y.strandSeq p).color = .black} :=
  ⟨dotsExtension hcert Y c.toStateHomotopy.image, koszulLift hcert Y c, koszulProj hcert Y c,
    fun z => by
      have key := homotopy_dotsExtension (hom := c.toStateHomotopy) hY
        (checkStateHomotopy_of_checkKoszulComparison hc) z
      rwa [dotsExtension_defect_eq hY hc, LinearMap.comp_apply] at key,
    koszulProj_homD hY hc, homD_koszulLift hY hc,
    fun _ _ hF z => koszulProj_homRestrict_apply hY hc hF z⟩

end KLRW.Certificate
