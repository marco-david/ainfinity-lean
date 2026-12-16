/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.KoszulInterpretation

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
* `KLRW.Certificate.exists_homD_eq_of_checkKoszulComparison`: every cycle of positive degree in
  the image of the idempotent is a boundary.

## Proof

Let `h` and `r` be the maps of the homotopy of the comparison, so that `D h + h D + r = G`
(`KLRW.Certificate.homotopy_dotsExtension`). The check gives `r = g ∘ p`, and that `g` and `p`
are chain maps; `p` maps the degree `n` to the sets with `n` elements. A cycle `z` of degree
`n + 1` in the image of `G` is then `z = D (h z) + g (p z)`, and `p z` is a Koszul cycle that
vanishes at `∅`, hence a Koszul boundary `koszulD y` (`MvPolynomial.exists_koszulD_eq`). So
`z = D (h z + g y)`.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening MvPolynomial

variable {S V : Type*} {numRed : ℕ} [CommRing S] [DecidableEq V] [Fintype V]
  {Γ : SimpleGraph V} [DecidableRel Γ.Adj] [DecidableEq S]
variable {θ : KLRWParams S Γ} {P : KLRWStructure Γ numRed} {fuel : ℕ}
variable {cert : RawCertificate S V numRed}

/-! ## Reading off the check -/

section Check

variable {c : RawKoszulComparison S V numRed}

omit [CommRing S] [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma mem_blackPositions {st : List (StrandData V numRed)} {p : ℕ} :
    p ∈ blackPositions st ↔ p < st.length ∧ isRedAt st p = false := by
  simp [blackPositions]

omit [CommRing S] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma mem_blackPositions_of_checkBoundaryTerm {st : List (StrandData V numRed)}
    {t : RawBoundaryTerm S} (ht : checkBoundaryTerm cert st t = true) {p : ℕ} (hp : p ∈ t.dots) :
    p ∈ blackPositions st := by
  unfold checkBoundaryTerm at ht
  cases hs : cert.summands[t.tgt]? with
  | none => simp [hs] at ht
  | some s =>
    simp only [hs, Bool.and_eq_true, List.all_eq_true] at ht
    simpa [mem_blackPositions] using ht.2 p hp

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
    (h : c.checkProj θ P fuel hdeg e = true) :
    (c.projAt e.src e.word).IsValid c.hom.state = true ∧
      (∀ t ∈ c.projAt e.src e.word, t.1.length = hdeg) ∧
      RawKoszulVec.IsZero θ P fuel c.hom.state
        (((c.projAt e.src e.word).applyD).sub (c.applyProj e.boundary)) = true := by
  simp only [RawKoszulComparison.checkProj, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma checkStateHomotopy_of_checkKoszulComparison
    (hc : checkKoszulComparison θ P fuel cert c = true) :
    checkStateHomotopy θ P fuel cert c.toStateHomotopy = true := by
  simp only [checkKoszulComparison, Bool.and_eq_true] at hc
  exact hc.1.1

lemma checkLift_of_checkKoszulComparison (hc : checkKoszulComparison θ P fuel cert c = true)
    {J : List ℕ} (hJ : J ∈ (blackPositions c.hom.state).sublists) :
    c.checkLift θ P fuel cert J = true := by
  simp only [checkKoszulComparison, Bool.and_eq_true, List.all_eq_true] at hc
  exact hc.1.2 J hJ

variable (hcert : cert.check θ P fuel = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

variable {hcert Y}

/-- A checked comparison has an entry, which passes `checkProj`, for every basis element without
dots. -/
lemma exists_checkProj (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∃ e, c.hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some e ∧
      c.checkProj θ P fuel cert.summands[Fin.val (n := cert.summands.length) a].hdeg e = true := by
  have hv : i.1.2.map (·.val) ∈
      basisWords cert.summands[Fin.val (n := cert.summands.length) a].state c.hom.state := by
    rw [← obj_toList_of_check (hcert := hcert), ← hY]
    exact (mem_basisWords_toList_iff _ _ _).2 ⟨i.1.2, rfl, i.2.1, i.2.2.1, i.2.2.2.1⟩
  simp only [checkKoszulComparison, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have h := hc.2 _ a.2
  rw [List.getElem?_eq_getElem a.2, List.all_eq_true] at h
  have h2 := h _ hv
  cases he : c.hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) with
  | none => simp [he] at h2
  | some en => exact ⟨en, rfl, by simpa [he] using h2⟩

/-- The image under `p` of a basis element without dots is valid. -/
lemma isValid_projAt (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    (c.projAt (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val))).IsValid Y.toList =
      true := by
  obtain ⟨e, he, hchk⟩ := exists_checkProj hY hc a i
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec he
  rw [← hsrc, ← hword, hY]
  exact (RawKoszulComparison.checkProj_spec hchk).1

/-- The image under `p` of a basis element without dots at the summand `a` is a combination of
the $e_J$ with `|J|` the degree of `a`. -/
lemma length_of_mem_projAt (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    ∀ t ∈ c.projAt (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)),
      t.1.length = (𝕋).deg a := by
  obtain ⟨e, he, hchk⟩ := exists_checkProj hY hc a i
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec he
  rw [← hsrc, ← hword]
  exact (RawKoszulComparison.checkProj_spec hchk).2.1

/-- The first test of `checkEntry`: the differential of a basis element without dots is the
family of the boundary of its entry. -/
lemma homD_homBasis_eq_toHomFrom_boundaryVec {hom : RawStateHomotopy S V numRed}
    (hY : Y.toList = hom.state) {a : (𝕋).ι} {i : normalIndexSet ((𝕋).obj a).toKLRWObject Y}
    (hi : i.1.1 = 0) {en : RawHomotopyEntry S V numRed}
    (hen : hom.entry? (Fin.val (n := cert.summands.length) a) (i.1.2.map (·.val)) = some en)
    (hchk : checkEntry θ P fuel cert hom en = true) :
    (𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩) =
      RawVec.toHomFrom hcert Y (boundaryVec hom.state en.boundary) := by
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec hen
  simp only [checkEntry, Bool.and_eq_true] at hchk
  have h0 : ∀ p, ([] : List (Fin P.numStrands)).count p = i.1.1 p := fun p => by simp [hi]
  have hb : RawVec.toHomFrom hcert Y [(en.src, [(1, conormalWord hom.state [] en.word)])] =
      homBasis Y (𝕋) ⟨a, i⟩ := by
    rw [hsrc, hword, ← hY, ← List.map_nil (f := fun p : Fin P.numStrands => p.val),
      RawVec.toHomFrom_conormalWord a i h0, one_smul]
  have e1 := RawVec.toHomFrom_eq_zero_of_isZero (hcert := hcert) (Y := Y) hchk.1.2
  rwa [RawVec.toHomFrom_sub, RawVec.toHomFrom_applyD, hb, sub_eq_zero] at e1

end Check

/-! ## The maps `g` and `p` -/

section Maps

variable (hcert : cert.check θ P fuel = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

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
lemma RawVec.toHomFrom_precomp_toElt {f : RawPoly S} (hf : f.IsValid Y.toList = true)
    (x : RawVec S V numRed) :
    RawVec.toHomFrom hcert Y (RawVec.precomp (f.toElt Y.toList) x) =
      dotPolyAct θ Y 𝕋 (f.toPoly Y) (RawVec.toHomFrom hcert Y x) :=
  RawVec.toHomFrom_precomp (RawPoly.interp_toElt θ hf).symm x

/-- `g` on the element of a valid raw element is the family of `applyLift`. -/
lemma koszulLift_toKoszul (hY : Y.toList = c.hom.state) {x : RawKoszulVec S}
    (hx : x.IsValid Y.toList = true) :
    koszulLift hcert Y c (RawKoszulVec.toKoszul Y x) =
      RawVec.toHomFrom hcert Y (c.applyLift x) := by
  induction x with
  | nil =>
    rw [RawKoszulVec.toKoszul_nil, map_zero, RawKoszulComparison.applyLift, List.flatMap_nil,
      RawVec.toHomFrom_nil]
  | cons t x ih =>
    rw [RawKoszulVec.isValid_iff, List.forall_mem_cons] at hx
    have he : c.applyLift (t :: x) =
        RawVec.precomp (t.2.toElt c.hom.state) (c.liftAt t.1) ++ c.applyLift x :=
      List.flatMap_cons
    rw [RawKoszulVec.toKoszul_cons, map_add, ih (RawKoszulVec.isValid_iff.2 hx.2), he,
      RawVec.toHomFrom_append, koszulLift_single, positionsOf_finsetOfPositions hx.1.1 hx.1.2.1,
      ← hY, RawVec.toHomFrom_precomp_toElt hx.1.2.2]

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

variable (hcert : cert.check θ P fuel = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

variable {hcert Y} {c : RawKoszulComparison S V numRed}

/-- **The defects are `g ∘ p`.** The defects of the homotopy of a checked comparison are the
composite of `p` and `g`. -/
theorem dotsExtension_defect_eq (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) :
    dotsExtension hcert Y c.toStateHomotopy.defect =
      koszulLift hcert Y c ∘ₗ koszulProj hcert Y c := by
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  have hL := count_flatMap_finRange_replicate i.1.1
  have hblack := fun p hp => color_ne_red_of_mem_flatMap Y i.2.2.2.2 (p := p) hp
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
  have hv : RawPoly.IsValid Y.toList [(s, [q.1.1])] = true :=
    RawPoly.isValid_iff.2 (by simp [val_mem_blackPositions_toList q])
  subst hY
  refine (RawVec.toHomFrom_precomp_toElt hv x).trans ?_
  rw [RawPoly.toPoly_cons, RawPoly.toPoly_nil, add_zero, List.map_singleton, List.prod_singleton,
    dotVar_val, C_mul', map_smul, LinearMap.smul_apply]

/-- The check of `g` at $e_F$: the differential of `g (e_F)`. -/
lemma homD_toHomFrom_liftAt (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) (F : Finset 𝔹) :
    (𝕋).homD S _ (RawVec.toHomFrom hcert Y (c.liftAt (positionsOf F))) =
      ∑ q ∈ F, MvPolynomial.koszulSign q (F.erase q) •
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
    (hc : checkKoszulComparison θ P fuel cert c = true) (x : Finset 𝔹 → MvPolynomial 𝔹 S) :
    (𝕋).homD S _ (koszulLift hcert Y c x) = koszulLift hcert Y c (koszulD x) := by
  suffices key : (𝕋).homD S _ ∘ₗ koszulLift hcert Y c =
      koszulLift hcert Y c ∘ₗ koszulD.restrictScalars S from LinearMap.congr_fun key x
  refine LinearMap.pi_ext fun F m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, koszulLift_single, homD_dotPolyAct,
    homD_toHomFrom_liftAt hY hc, LinearMap.restrictScalars_apply, koszulD_single_eq, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_zsmul, map_zsmul, koszulLift_single, mul_comm, dotPolyAct_mul]

/-- `p` on a checked term of a boundary. -/
lemma koszulProj_toHomFrom_boundaryTerm (hY : Y.toList = c.hom.state) {t : RawBoundaryTerm S}
    (ht : checkBoundaryTerm cert c.hom.state t = true) :
    koszulProj hcert Y c
        (RawVec.toHomFrom hcert Y [(t.tgt, [(t.coeff, conormalWord c.hom.state t.dots t.word)])]) =
      RawKoszulVec.toKoszul Y ((c.projAt t.tgt t.word).map fun u =>
        (u.1, u.2.mulMonomial t.coeff t.dots)) := by
  obtain ⟨a, j, ds, ha, hj, hds, hcnt⟩ :=
    exists_homBasis_of_checkBoundaryTerm (hcert := hcert) hY ht
  have hblack : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red := fun p hp hr => by
    have h := List.count_pos_iff.2 hp
    rw [hcnt, j.2.2.2.2 p hr] at h
    exact Nat.lt_irrefl 0 h
  rw [← ha, ← hj, ← hds, ← hY, RawVec.toHomFrom_conormalWord a j hcnt, map_smul,
    koszulProj_homBasis, RawKoszulVec.toKoszul_map_mulMonomial, ← dotMono_count hblack,
    show (fun p => ds.count p) = j.1.1 from funext hcnt, mul_smul, ← algebraMap_eq,
    algebraMap_smul]

/-- `p` on a checked boundary is `applyProj`. -/
lemma koszulProj_toHomFrom_boundaryVec (hY : Y.toList = c.hom.state)
    {bd : List (RawBoundaryTerm S)} (hbd : ∀ t ∈ bd, checkBoundaryTerm cert c.hom.state t = true) :
    koszulProj hcert Y c (RawVec.toHomFrom hcert Y (boundaryVec c.hom.state bd)) =
      RawKoszulVec.toKoszul Y (c.applyProj bd) := by
  induction bd with
  | nil =>
    rw [boundaryVec, List.map_nil, RawVec.toHomFrom_nil, map_zero,
      RawKoszulComparison.applyProj, List.flatMap_nil, RawKoszulVec.toKoszul_nil]
  | cons t bd ih =>
    have he : c.applyProj (t :: bd) = (c.projAt t.tgt t.word).map (fun u =>
        (u.1, u.2.mulMonomial t.coeff t.dots)) ++ c.applyProj bd := List.flatMap_cons
    rw [boundaryVec, List.map_cons, RawVec.toHomFrom_cons, map_add, ← boundaryVec,
      ih fun s hs => hbd s (List.mem_cons_of_mem t hs),
      koszulProj_toHomFrom_boundaryTerm hY (hbd t List.mem_cons_self), he,
      RawKoszulVec.toKoszul_append]

include hcert in
/-- `applyProj` of a checked boundary is valid. -/
lemma isValid_applyProj (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) {bd : List (RawBoundaryTerm S)}
    (hbd : ∀ t ∈ bd, checkBoundaryTerm cert c.hom.state t = true) :
    (c.applyProj bd).IsValid Y.toList = true := by
  rw [RawKoszulVec.isValid_iff]
  intro u hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨a, j, -, ha, hj, -, -⟩ :=
    exists_homBasis_of_checkBoundaryTerm (hcert := hcert) hY (hbd t ht)
  have hv := RawKoszulVec.isValid_map_mulMonomial (isValid_projAt hY hc a j) t.coeff
    (ds := t.dots) fun p hp => hY ▸ mem_blackPositions_of_checkBoundaryTerm (hbd t ht) hp
  rw [ha, hj] at hv
  exact RawKoszulVec.isValid_iff.1 hv u hu

/-- `p` commutes with the differentials on a basis element without dots, by the check of `p`. -/
lemma koszulProj_homD_homBasis_of_eq_zero (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) (a : (𝕋).ι)
    (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) (hi : i.1.1 = 0) :
    koszulProj hcert Y c ((𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩)) =
      koszulD (koszulProj hcert Y c (homBasis Y (𝕋) ⟨a, i⟩)) := by
  obtain ⟨e, he, hchk⟩ := exists_checkProj hY hc a i
  obtain ⟨-, hsrc, hword⟩ := RawStateHomotopy.entry?_spec he
  obtain ⟨hv, -, hz⟩ := RawKoszulComparison.checkProj_spec hchk
  obtain ⟨en, hen, hen'⟩ := exists_checkEntry (hom := c.toStateHomotopy) hY
    (checkStateHomotopy_of_checkKoszulComparison hc) a i
  have hen2 := hen
  rw [RawKoszulComparison.toStateHomotopy_entry?, he, Option.map_some, Option.some_inj] at hen2
  subst hen2
  have hbd := hen'
  simp only [checkEntry, Bool.and_eq_true, List.all_eq_true] at hbd
  rw [← hY] at hv hz
  have e0 := RawKoszulVec.toKoszul_eq_zero_of_isZero θ (RawKoszulVec.isValid_sub
    (RawKoszulVec.isValid_applyD hv) (isValid_applyProj (hcert := hcert) hY hc hbd.1.1.2)) hz
  rw [RawKoszulVec.toKoszul_sub, sub_eq_zero, RawKoszulVec.toKoszul_applyD hv] at e0
  have hD : (𝕋).homD S _ (homBasis Y (𝕋) ⟨a, i⟩) =
      RawVec.toHomFrom hcert Y (boundaryVec c.hom.state e.boundary) :=
    homD_homBasis_eq_toHomFrom_boundaryVec (hom := c.toStateHomotopy)
      (en := { e with defect := c.applyLift (c.projAt e.src e.word) }) hY hi hen hen'
  rw [hD, koszulProj_toHomFrom_boundaryVec hY hbd.1.1.2, koszulProj_homBasis, hi, dotMono_zero,
    one_smul, ← hsrc, ← hword, e0]

end Identities

/-! ## Soundness -/

section Soundness

variable (hcert : cert.check θ P fuel = true) (Y : KLRWObject P)

/-- The complex of the checked certificate. -/
local notation "𝕋" => cert.toIdempotentSumComplexOfCheck θ P fuel hcert

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

variable {hcert Y} {c : RawKoszulComparison S V numRed}

/-- **`p` is a chain map.** -/
theorem koszulProj_homD (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) (z : (𝕋).HomFrom (KLRWCat.of θ Y)) :
    koszulProj hcert Y c ((𝕋).homD S _ z) = koszulD (koszulProj hcert Y c z) := by
  suffices key : koszulProj hcert Y c ∘ₗ (𝕋).homD S _ =
      koszulD.restrictScalars S ∘ₗ koszulProj hcert Y c from LinearMap.congr_fun key z
  refine (homBasis Y (𝕋)).ext fun ⟨a, i⟩ => ?_
  have hL := count_flatMap_finRange_replicate i.1.1
  have hblack := fun p hp => color_ne_red_of_mem_flatMap Y i.2.2.2.2 (p := p) hp
  obtain ⟨j, hj, he⟩ := homPrecomp_dotsHom_homBasis Y (𝕋) a
    ⟨(0, i.1.2), i.2.1, i.2.2.1, i.2.2.2.1, fun _ _ => rfl⟩ hblack
  obtain rfl : j = i := Subtype.ext (hj.trans (Prod.ext (funext fun p => by simp [hL]) rfl))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← he,
    homD_homPrecomp, koszulProj_homPrecomp_dotsHom hblack, koszulProj_homPrecomp_dotsHom hblack,
    map_smul, koszulProj_homD_homBasis_of_eq_zero hY hc a _ rfl]

lemma homRestrict_homBasis (n : ℕ) (a : (𝕋).ι) (i : normalIndexSet ((𝕋).obj a).toKLRWObject Y) :
    (𝕋).homRestrict S _ n (homBasis Y (𝕋) ⟨a, i⟩) =
      if (𝕋).deg a = n then homBasis Y (𝕋) ⟨a, i⟩ else 0 := by
  classical
  funext b
  rw [homRestrict_apply, homBasis_apply]
  by_cases hb : b = a
  · subst hb
    split_ifs <;> rfl
  · rw [Pi.single_eq_of_ne hb]
    split_ifs <;> simp [Pi.single_eq_of_ne hb]

/-- `p` maps the degree `n` to the sets with `n` elements. -/
lemma koszulProj_homRestrict_apply (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) {n : ℕ} {F : Finset 𝔹} (hF : F.card ≠ n)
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

/-- **Soundness of the Koszul comparison check.** At a state `Y` with a checked comparison with
the Koszul complex, every cycle of degree `n + 1 ≥ 1` in the image of the idempotent, in the
complex of the morphisms from `Y` into the complex of the certificate, is the boundary of an
element of degree `n + 2` in the image of the idempotent. -/
theorem exists_homD_eq_of_checkKoszulComparison (hcert : cert.check θ P fuel = true)
    {c : RawKoszulComparison S V numRed} {Y : KLRWObject P} (hY : Y.toList = c.hom.state)
    (hc : checkKoszulComparison θ P fuel cert c = true) {n : ℕ}
    {z : (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).HomFrom (KLRWCat.of θ Y)}
    (hn : ∀ a, (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).deg a ≠ n + 1 → z a = 0)
    (hz : (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).homIdem S _ z = z)
    (hD : (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).homD S _ z = 0) :
    ∃ w : (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).HomFrom (KLRWCat.of θ Y),
      (∀ a, (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).deg a ≠ n + 1 + 1 → w a = 0) ∧
      (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).homIdem S _ w = w ∧
      (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).homD S _ w = z := by
  have key := homotopy_dotsExtension (hom := c.toStateHomotopy) hY
    (checkStateHomotopy_of_checkKoszulComparison hc) z
  rw [hD, map_zero, add_zero, hz, dotsExtension_defect_eq hY hc, LinearMap.comp_apply] at key
  have hp0 : koszulProj hcert Y c z ∅ = 0 := by
    rw [← homRestrict_eq_self (R := S) hn]
    exact koszulProj_homRestrict_apply hY hc (by simp) z
  obtain ⟨y, hy⟩ := exists_koszulD_eq _ (by rw [← koszulProj_homD hY hc, hD, map_zero]) hp0
  have hw : (cert.toIdempotentSumComplexOfCheck θ P fuel hcert).homD S _
      (dotsExtension hcert Y c.toStateHomotopy.image z + koszulLift hcert Y c y) = z := by
    rw [map_add, homD_koszulLift hY hc, hy, key]
  refine ⟨(cert.toIdempotentSumComplexOfCheck θ P fuel hcert).homRestrict S _ (n + 1 + 1)
    ((cert.toIdempotentSumComplexOfCheck θ P fuel hcert).homIdem S _
      (dotsExtension hcert Y c.toStateHomotopy.image z + koszulLift hcert Y c y)),
    fun a ha => homRestrict_apply_of_ne _ ha, ?_, ?_⟩
  · rw [homIdem_homRestrict, homIdem_homIdem]
  · rw [homD_homRestrict_succ, homD_homIdem, hw, homRestrict_eq_self hn]


end KLRW.Certificate
