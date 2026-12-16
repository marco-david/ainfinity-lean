/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.Koszul
public import KLRW.Certificate.HomotopySoundness
public import KLRW.Exactness.Koszul

/-! # Interpretation of raw polynomials and raw elements of the Koszul complex

Let `Y` be an object of the KLRW category and `R` the polynomial ring over `S` in the variables
$y_q$, one for each black position `q` of `Y`. This file interprets the raw data of
`KLRW/Certificate/Koszul.lean`:

* a raw polynomial (`KLRW.Certificate.RawPoly`) as an element of `R`;
* a set of positions, given as a strictly increasing list, as a `Finset` of black positions, and
  back;
* a raw element of the Koszul complex (`KLRW.Certificate.RawKoszulVec`) as an element of the
  Koszul complex `Finset _ → R` of `KLRW/Exactness/Koszul.lean`.

It also lets `R` act on the families of morphisms from `Y` into the summands of a complex, by
precomposition with polynomials in the dots.

## Main definitions

* `KLRW.Certificate.dotVar`: the variable of the dot at a position.
* `KLRW.Certificate.RawPoly.toPoly`: the polynomial of a raw polynomial.
* `KLRW.Certificate.finsetOfPositions`, `KLRW.Certificate.positionsOf`: sets of black positions
  as lists of positions and back.
* `KLRW.Certificate.RawKoszulVec.toKoszul`: the element of the Koszul complex of a raw element.
* `KLRW.Certificate.dotPolyHom`, `KLRW.Certificate.dotPolyAct`: a polynomial in the dots as an
  endomorphism of `Y`, and its action on the families of morphisms from `Y`.
* `KLRW.Certificate.dotMono`: the monomial in the black dots with given exponents.

## Main statements

* `KLRW.Certificate.RawPoly.interp_toElt`: a valid raw polynomial is the polynomial `toPoly` in
  the dots.
* `KLRW.Certificate.RawPoly.toPoly_eq_zero_of_isZero`: a valid raw polynomial that straightens to
  zero is the zero polynomial.
* `KLRW.Certificate.RawKoszulVec.toKoszul_applyD`: the raw Koszul differential is the Koszul
  differential `MvPolynomial.koszulD`.
* `KLRW.Certificate.RawKoszulVec.toKoszul_eq_zero_of_isZero`: a valid raw element of the Koszul
  complex that straightens to zero is zero.
* `KLRW.Certificate.dotPolyHom_dotMono`: the monomial of a list of black dots is the word of these
  dots.
-/

@[expose] public section

namespace CategoryTheory.IdempotentSumComplex

variable {C : Type*} [Category C] [Preadditive C] {R : Type*} [Semiring R] [Linear R C]
variable {T : IdempotentSumComplex C} {Y : C}

lemma homPrecomp_add (u v : Y ⟶ Y) (z : T.HomFrom Y) :
    homPrecomp R (u + v) z = homPrecomp R u z + homPrecomp R v z := by
  ext a
  simp only [homPrecomp_apply, Preadditive.add_comp, Pi.add_apply]

end CategoryTheory.IdempotentSumComplex

namespace KLRW.Certificate

open CategoryTheory IdempotentSumComplex KLRW.Straightening MvPolynomial

variable {S V : Type*} {numRed : ℕ} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {P : KLRWStructure Γ numRed}

/-! ## Black positions -/

section BlackPositions

variable {Y : KLRWObject P}

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

lemma color_eq_black_of_ne_red {p : Fin P.numStrands} (h : (Y.strandSeq p).color ≠ .red) :
    (Y.strandSeq p).color = .black := by
  cases hc : (Y.strandSeq p).color
  · rfl
  · exact absurd hc h

lemma mem_blackPositions_toList {p : ℕ} :
    p ∈ blackPositions Y.toList ↔
      ∃ hp : p < P.numStrands, (Y.strandSeq ⟨p, hp⟩).color = .black := by
  rw [blackPositions, List.mem_filter, List.mem_range, KLRWObject.length_toList]
  refine ⟨fun ⟨hp, hr⟩ => ⟨hp, color_eq_black_of_ne_red fun h => ?_⟩, fun ⟨hp, hb⟩ => ⟨hp, ?_⟩⟩
  · rw [isRedAt_toList Y p hp, h] at hr
    simp at hr
  · rw [isRedAt_toList Y p hp, hb]
    rfl

lemma val_mem_blackPositions_toList (q : 𝔹) : q.1.1 ∈ blackPositions Y.toList :=
  mem_blackPositions_toList.2 ⟨q.1.2, q.2⟩

omit [DecidableEq V] [Fintype V] in
lemma pairwise_blackPositions (st : List (StrandData V numRed)) :
    (blackPositions st).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- A list of black positions of `Y` is the list of positions of a list of black positions. -/
lemma exists_map_eq_of_mem_blackPositions {l : List ℕ}
    (hl : ∀ p ∈ l, p ∈ blackPositions Y.toList) : ∃ l' : List 𝔹, l'.map (·.1.1) = l :=
  ⟨l.attach.map fun p => ⟨⟨p.1, (mem_blackPositions_toList.1 (hl p.1 p.2)).1⟩,
    (mem_blackPositions_toList.1 (hl p.1 p.2)).2⟩, by simp⟩

/-- A list of positions that are not red is the list of a list of black positions. -/
lemma exists_map_eq_of_ne_red {ds : List (Fin P.numStrands)}
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) : ∃ l : List 𝔹, l.map Subtype.val = ds :=
  ⟨ds.attach.map fun p => ⟨p.1, color_eq_black_of_ne_red (hds p.1 p.2)⟩, by simp⟩

lemma val_val_injective : Function.Injective fun q : 𝔹 => q.1.1 :=
  fun _ _ h => Subtype.ext (Fin.ext h)

end BlackPositions

/-! ## Sets of black positions as lists of positions -/

section Positions

variable (Y : KLRWObject P)

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

/-- The set of the black positions of `Y` that are listed in `J`. -/
def finsetOfPositions (J : List ℕ) : Finset 𝔹 :=
  Finset.univ.filter fun q => q.1.1 ∈ J

variable {Y}

/-- The positions of a set of black positions, as a strictly increasing list. -/
def positionsOf (F : Finset 𝔹) : List ℕ :=
  (F.sort (· ≤ ·)).map fun q => q.1.1

@[simp]
lemma mem_finsetOfPositions {J : List ℕ} {q : 𝔹} : q ∈ finsetOfPositions Y J ↔ q.1.1 ∈ J := by
  simp [finsetOfPositions]

lemma mem_positionsOf {F : Finset 𝔹} {p : ℕ} : p ∈ positionsOf F ↔ ∃ q ∈ F, q.1.1 = p := by
  simp [positionsOf]

lemma val_mem_positionsOf {F : Finset 𝔹} {q : 𝔹} : q.1.1 ∈ positionsOf F ↔ q ∈ F := by
  rw [mem_positionsOf]
  exact ⟨fun ⟨q', hq', h⟩ => val_val_injective h ▸ hq', fun hq => ⟨q, hq, rfl⟩⟩

lemma pairwise_positionsOf (F : Finset 𝔹) : (positionsOf F).Pairwise (· < ·) :=
  List.pairwise_map.2 ((Finset.sortedLT_sort F).pairwise.imp fun h => h)

lemma nodup_positionsOf (F : Finset 𝔹) : (positionsOf F).Nodup :=
  (pairwise_positionsOf F).nodup

lemma length_positionsOf (F : Finset 𝔹) : (positionsOf F).length = F.card := by
  rw [positionsOf, List.length_map, Finset.length_sort]

lemma mem_blackPositions_of_mem_positionsOf {F : Finset 𝔹} {p : ℕ} (hp : p ∈ positionsOf F) :
    p ∈ blackPositions Y.toList := by
  obtain ⟨q, -, rfl⟩ := mem_positionsOf.1 hp
  exact val_mem_blackPositions_toList q

@[simp]
lemma finsetOfPositions_positionsOf (F : Finset 𝔹) : finsetOfPositions Y (positionsOf F) = F := by
  ext q
  rw [mem_finsetOfPositions, val_mem_positionsOf]

/-- A strictly increasing list of black positions is the list of the positions of its set. -/
lemma positionsOf_finsetOfPositions {J : List ℕ} (hJ : J.Pairwise (· < ·))
    (hb : ∀ p ∈ J, p ∈ blackPositions Y.toList) : positionsOf (finsetOfPositions Y J) = J := by
  refine List.Subset.antisymm_of_pairwise (pairwise_positionsOf _) hJ (fun p hp => ?_)
    fun p hp => ?_
  · obtain ⟨q, hq, rfl⟩ := mem_positionsOf.1 hp
    exact mem_finsetOfPositions.1 hq
  · obtain ⟨hp', hb'⟩ := mem_blackPositions_toList.1 (hb p hp)
    exact mem_positionsOf.2 ⟨⟨⟨p, hp'⟩, hb'⟩, mem_finsetOfPositions.2 hp, rfl⟩

lemma card_finsetOfPositions {J : List ℕ} (hJ : J.Pairwise (· < ·))
    (hb : ∀ p ∈ J, p ∈ blackPositions Y.toList) : (finsetOfPositions Y J).card = J.length := by
  rw [← length_positionsOf, positionsOf_finsetOfPositions hJ hb]

/-- Removing a black position from a set removes it from its list of positions. -/
lemma positionsOf_erase (F : Finset 𝔹) (q : 𝔹) :
    positionsOf (F.erase q) = (positionsOf F).erase q.1.1 := by
  have hs := List.erase_sublist (l := positionsOf F) (a := q.1.1)
  rw [← positionsOf_finsetOfPositions ((pairwise_positionsOf F).sublist hs)
    fun p hp => mem_blackPositions_of_mem_positionsOf (hs.subset hp)]
  congr 1
  ext q'
  rw [mem_finsetOfPositions, (nodup_positionsOf F).mem_erase_iff, Finset.mem_erase,
    val_mem_positionsOf, val_val_injective.ne_iff]

/-- The list of positions of a set of black positions is a sublist of the black positions. -/
lemma positionsOf_sublist_blackPositions (F : Finset 𝔹) :
    (positionsOf F).Sublist (blackPositions Y.toList) :=
  List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (nodup_positionsOf F)
    fun _ hp => mem_blackPositions_of_mem_positionsOf hp) (pairwise_positionsOf F)
    (pairwise_blackPositions _)

lemma sum_map_positionsOf {M : Type*} [AddCommMonoid M] (F : Finset 𝔹) (f : ℕ → M) :
    ((positionsOf F).map f).sum = ∑ q ∈ F, f q.1.1 := by
  rw [positionsOf, List.map_map, ← List.sum_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

lemma length_filter_positionsOf (G : Finset 𝔹) (q : 𝔹) :
    ((positionsOf G).filter (· < q.1.1)).length = (G.filter (· < q)).card := by
  rw [positionsOf, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _), List.toFinset_filter,
    Finset.sort_toFinset]
  rfl

/-- The raw Koszul sign is the Koszul sign `MvPolynomial.koszulSign`. -/
lemma koszulSign_positionsOf [CommRing S] (G : Finset 𝔹) (q : 𝔹) :
    RawKoszulVec.koszulSign q.1.1 (positionsOf G) = ((MvPolynomial.koszulSign q G : ℤ) : S) := by
  rw [RawKoszulVec.koszulSign, MvPolynomial.koszulSign, length_filter_positionsOf]
  rcases Nat.even_or_odd (G.filter (· < q)).card with h | h
  · simp [h.neg_one_pow, Nat.even_iff.1 h]
  · simp [h.neg_one_pow, Nat.odd_iff.1 h]

end Positions

/-! ## Raw polynomials -/

section Poly

variable [CommRing S] (Y : KLRWObject P)

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

variable (S) in
/-- The variable of the dot at the position `p` of `Y` in the polynomial ring of the black dots:
the variable $y_p$ if `p` is a black position of `Y`, and `0` otherwise. -/
noncomputable def dotVar (p : ℕ) : MvPolynomial 𝔹 S :=
  if h : ∃ hp : p < P.numStrands, (Y.strandSeq ⟨p, hp⟩).color = .black then
    X ⟨⟨p, h.1⟩, h.2⟩
  else 0

variable {Y}

@[simp]
lemma dotVar_val (q : 𝔹) : dotVar S Y q.1.1 = X q := by
  rw [dotVar, dite_eq_left ⟨q.1.2, q.2⟩]

lemma prod_map_dotVar (l : List 𝔹) :
    ((l.map (·.1.1)).map (dotVar S Y)).prod = (l.map X).prod := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun q _ => dotVar_val q

variable (Y) in
/-- The polynomial in the black dots of `Y` of a raw polynomial. Dots at positions that are not
black positions of `Y` are sent to `0`; `RawPoly.IsValid` excludes them. -/
noncomputable def RawPoly.toPoly (f : RawPoly S) : MvPolynomial 𝔹 S :=
  (f.map fun t => C t.1 * (t.2.map (dotVar S Y)).prod).sum

@[simp]
lemma RawPoly.toPoly_nil : RawPoly.toPoly Y ([] : RawPoly S) = 0 := rfl

lemma RawPoly.toPoly_cons (t : S × List ℕ) (f : RawPoly S) :
    RawPoly.toPoly Y (t :: f) = C t.1 * (t.2.map (dotVar S Y)).prod + RawPoly.toPoly Y f :=
  List.sum_cons

lemma RawPoly.toPoly_append (f g : RawPoly S) :
    RawPoly.toPoly Y (f ++ g) = RawPoly.toPoly Y f + RawPoly.toPoly Y g := by
  rw [RawPoly.toPoly, List.map_append, List.sum_append]
  rfl

/-- Multiplying a raw polynomial by a monomial multiplies its polynomial. -/
lemma RawPoly.toPoly_mulMonomial (c : S) (ds : List ℕ) (f : RawPoly S) :
    RawPoly.toPoly Y (f.mulMonomial c ds) =
      C c * (ds.map (dotVar S Y)).prod * RawPoly.toPoly Y f := by
  induction f with
  | nil => simp [RawPoly.mulMonomial]
  | cons t f ih =>
    rw [RawPoly.mulMonomial, List.map_cons, ← RawPoly.mulMonomial, RawPoly.toPoly_cons, ih,
      RawPoly.toPoly_cons, List.map_append, List.prod_append, map_mul]
    ring

omit [DecidableEq V] [Fintype V] [CommRing S] in
lemma RawPoly.isValid_iff {st : List (StrandData V numRed)} {f : RawPoly S} :
    f.IsValid st = true ↔ ∀ t ∈ f, ∀ p ∈ t.2, p ∈ blackPositions st := by
  simp [RawPoly.IsValid]

omit [DecidableEq V] [Fintype V] in
lemma RawPoly.isValid_mulMonomial {st : List (StrandData V numRed)} {f : RawPoly S} {c : S}
    {ds : List ℕ} (hds : ∀ p ∈ ds, p ∈ blackPositions st) (hf : f.IsValid st = true) :
    (f.mulMonomial c ds).IsValid st = true := by
  simp only [RawPoly.isValid_iff, RawPoly.mulMonomial, List.mem_map] at hf ⊢
  rintro _ ⟨t, ht, rfl⟩ p hp
  rcases List.mem_append.1 hp with hp | hp
  exacts [hds p hp, hf t ht p hp]

variable (θ : KLRWParams S Γ)

/-- The raw word of dots at black positions of `Y` is the monomial in these dots. -/
lemma interp_map_dot_blackPos (l : List 𝔹) :
    RawWord.interp θ P ⟨Y.toList, (l.map (·.1.1)).map RawGen.dot⟩ =
      dotPoly θ Y (rename Subtype.val (l.map X).prod) := by
  rw [show (l.map (·.1.1)).map RawGen.dot = ((l.map Subtype.val).map (·.val)).map RawGen.dot by
    simp, interp_mk_map_dot, wordMorph_map_dot_eq_dotPoly]
  simp only [List.map_map, map_list_prod (rename Subtype.val), Function.comp_def, rename_X]

/-- **Raw polynomials.** A raw polynomial with its dots on black strands of `Y` is the polynomial
`RawPoly.toPoly` in the dots. -/
theorem RawPoly.interp_toElt {f : RawPoly S} (hf : f.IsValid Y.toList = true) :
    RawElt.interp θ P (f.toElt Y.toList) = dotPoly θ Y (rename Subtype.val (f.toPoly Y)) := by
  induction f with
  | nil => simp [RawPoly.toElt]
  | cons t f ih =>
    rw [RawPoly.isValid_iff, List.forall_mem_cons] at hf
    obtain ⟨l, hl⟩ := exists_map_eq_of_mem_blackPositions hf.1
    rw [RawPoly.toElt, List.map_cons, ← RawPoly.toElt, RawElt.interp_cons,
      ih (RawPoly.isValid_iff.2 hf.2), RawPoly.toPoly_cons, map_add, map_add, ← hl,
      interp_map_dot_blackPos, prod_map_dotVar, map_mul, rename_C, C_mul', map_smul]

/-- A raw polynomial with its dots on black strands of `Y` that straightens to zero is the zero
polynomial. -/
theorem RawPoly.toPoly_eq_zero_of_isZero [DecidableRel Γ.Adj] [DecidableEq S] {fuel : ℕ}
    {f : RawPoly S} (hf : f.IsValid Y.toList = true)
    (h : (normalize θ P fuel (f.toElt Y.toList)).IsZero = true) : f.toPoly Y = 0 := by
  have h0 := interp_eq_zero_of_isZero_normalize θ h
  rw [RawPoly.interp_toElt θ hf] at h0
  exact dotPoly_rename_injective θ Y (h0.trans (by simp))

end Poly

/-! ## Raw elements of the Koszul complex -/

section KoszulVec

variable [CommRing S] (Y : KLRWObject P)

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

/-- The element of the Koszul complex of the black dots of `Y` of a raw element: the sum of the
elements $f\, e_J$ over its terms `(J, f)`. -/
noncomputable def RawKoszulVec.toKoszul (x : RawKoszulVec S) : Finset 𝔹 → MvPolynomial 𝔹 S :=
  (x.map fun t => Pi.single (finsetOfPositions Y t.1) (t.2.toPoly Y)).sum

variable {Y}

@[simp]
lemma RawKoszulVec.toKoszul_nil : RawKoszulVec.toKoszul Y ([] : RawKoszulVec S) = 0 := rfl

lemma RawKoszulVec.toKoszul_cons (t : List ℕ × RawPoly S) (x : RawKoszulVec S) :
    RawKoszulVec.toKoszul Y (t :: x) =
      Pi.single (finsetOfPositions Y t.1) (t.2.toPoly Y) + RawKoszulVec.toKoszul Y x :=
  List.sum_cons

lemma RawKoszulVec.toKoszul_append (x y : RawKoszulVec S) :
    RawKoszulVec.toKoszul Y (x ++ y) = RawKoszulVec.toKoszul Y x + RawKoszulVec.toKoszul Y y := by
  rw [RawKoszulVec.toKoszul, List.map_append, List.sum_append]
  rfl

lemma RawKoszulVec.toKoszul_flatMap {α : Type*} (g : α → RawKoszulVec S) (l : List α) :
    RawKoszulVec.toKoszul Y (l.flatMap g) = (l.map fun a => RawKoszulVec.toKoszul Y (g a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, RawKoszulVec.toKoszul_append, ih, List.map_cons, List.sum_cons]

/-- Multiplying the polynomials of a raw element by a monomial multiplies its element. -/
lemma RawKoszulVec.toKoszul_map_mulMonomial (c : S) (ds : List ℕ) (x : RawKoszulVec S) :
    RawKoszulVec.toKoszul Y (x.map fun u => (u.1, u.2.mulMonomial c ds)) =
      (C c * (ds.map (dotVar S Y)).prod) • RawKoszulVec.toKoszul Y x := by
  induction x with
  | nil => rw [List.map_nil, RawKoszulVec.toKoszul_nil, smul_zero]
  | cons t x ih =>
    rw [List.map_cons, RawKoszulVec.toKoszul_cons, ih, RawKoszulVec.toKoszul_cons, smul_add,
      RawPoly.toPoly_mulMonomial, ← smul_eq_mul, Pi.single_smul']

lemma RawKoszulVec.toKoszul_sub (x y : RawKoszulVec S) :
    RawKoszulVec.toKoszul Y (x.sub y) = RawKoszulVec.toKoszul Y x - RawKoszulVec.toKoszul Y y := by
  rw [RawKoszulVec.sub, RawKoszulVec.toKoszul_append, RawKoszulVec.toKoszul_map_mulMonomial,
    List.map_nil, List.prod_nil, mul_one, map_neg, map_one, neg_one_smul, sub_eq_add_neg]

omit [DecidableEq V] [Fintype V] [CommRing S] in
lemma RawKoszulVec.isValid_iff {st : List (StrandData V numRed)} {x : RawKoszulVec S} :
    x.IsValid st = true ↔ ∀ t ∈ x, t.1.Pairwise (· < ·) ∧
      (∀ p ∈ t.1, p ∈ blackPositions st) ∧ t.2.IsValid st = true := by
  simp only [RawKoszulVec.IsValid, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, and_assoc]

omit [DecidableEq V] [Fintype V] [CommRing S] in
lemma RawKoszulVec.component_cons (t : List ℕ × RawPoly S) (x : RawKoszulVec S) (J : List ℕ) :
    RawKoszulVec.component (t :: x) J =
      (if t.1 = J then t.2 else []) ++ RawKoszulVec.component x J :=
  List.flatMap_cons

omit [DecidableEq V] [Fintype V] [CommRing S] in
/-- The coefficient of a set that does not occur in a raw element is empty. -/
lemma RawKoszulVec.component_eq_nil {x : RawKoszulVec S} {J : List ℕ} (h : J ∉ x.map (·.1)) :
    RawKoszulVec.component x J = [] := by
  refine List.flatMap_eq_nil_iff.2 fun t ht => ite_eq_right fun e => h ?_
  exact List.mem_map.2 ⟨t, ht, e⟩

omit [DecidableEq V] [Fintype V] [CommRing S] in
lemma RawKoszulVec.isValid_component {st : List (StrandData V numRed)} {x : RawKoszulVec S}
    (hx : x.IsValid st = true) (J : List ℕ) : (x.component J).IsValid st = true := by
  rw [RawKoszulVec.isValid_iff] at hx
  rw [RawPoly.isValid_iff]
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
  split_ifs at ht
  · exact RawPoly.isValid_iff.1 (hx u hu).2.2 t ht
  · simp at ht

/-- The coefficient of $e_F$ in the element of a valid raw element is the polynomial of the
coefficient of the list of positions of `F`. -/
lemma RawKoszulVec.toKoszul_apply {x : RawKoszulVec S} (hx : x.IsValid Y.toList = true)
    (F : Finset 𝔹) : RawKoszulVec.toKoszul Y x F = (x.component (positionsOf F)).toPoly Y := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    rw [RawKoszulVec.isValid_iff, List.forall_mem_cons] at hx
    rw [RawKoszulVec.toKoszul_cons, Pi.add_apply, ih (RawKoszulVec.isValid_iff.2 hx.2),
      RawKoszulVec.component_cons, RawPoly.toPoly_append]
    congr 1
    by_cases h : t.1 = positionsOf F
    · rw [ite_eq_left h, h, finsetOfPositions_positionsOf, Pi.single_eq_same]
    · rw [ite_eq_right h, RawPoly.toPoly_nil, Pi.single_eq_of_ne fun hF => h ?_]
      rw [hF, positionsOf_finsetOfPositions hx.1.1 hx.1.2.1]

/-- The element of a valid raw element vanishes away from the sets with `k` elements, if all its
sets have `k` elements. -/
lemma RawKoszulVec.toKoszul_apply_eq_zero {x : RawKoszulVec S} (hx : x.IsValid Y.toList = true)
    {k : ℕ} (hk : ∀ t ∈ x, t.1.length = k) {F : Finset 𝔹} (hF : F.card ≠ k) :
    RawKoszulVec.toKoszul Y x F = 0 := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    rw [RawKoszulVec.isValid_iff, List.forall_mem_cons] at hx
    rw [List.forall_mem_cons] at hk
    rw [RawKoszulVec.toKoszul_cons, Pi.add_apply, ih (RawKoszulVec.isValid_iff.2 hx.2) hk.2,
      add_zero, Pi.single_eq_of_ne fun h => hF ?_]
    rw [h, card_finsetOfPositions hx.1.1 hx.1.2.1, hk.1]

/-- `MvPolynomial.koszulD_single`, with the decidable equality of the black positions. -/
lemma koszulD_single_eq (F : Finset 𝔹) (g : MvPolynomial 𝔹 S) :
    koszulD (Pi.single F g) =
      ∑ q ∈ F, MvPolynomial.koszulSign q (F.erase q) • Pi.single (F.erase q) (X q * g) := by
  convert koszulD_single F g

lemma RawKoszulVec.toKoszul_applyD_singleton {J : List ℕ} (hJ : J.Pairwise (· < ·))
    (hb : ∀ p ∈ J, p ∈ blackPositions Y.toList) (f : RawPoly S) :
    RawKoszulVec.toKoszul Y (RawKoszulVec.applyD [(J, f)]) =
      koszulD (Pi.single (finsetOfPositions Y J) (f.toPoly Y)) := by
  obtain ⟨F, rfl⟩ : ∃ F, positionsOf F = J := ⟨_, positionsOf_finsetOfPositions hJ hb⟩
  rw [finsetOfPositions_positionsOf, koszulD_single_eq, RawKoszulVec.applyD, List.flatMap_singleton,
    RawKoszulVec.toKoszul, List.map_map, sum_map_positionsOf]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Function.comp_apply, ← positionsOf_erase, finsetOfPositions_positionsOf,
    koszulSign_positionsOf, RawPoly.toPoly_mulMonomial, List.map_singleton, dotVar_val,
    List.prod_singleton]
  rw [← Pi.single_smul', zsmul_eq_mul, map_intCast, mul_assoc]

/-- **The Koszul differential.** The raw Koszul differential of a valid raw element is the Koszul
differential of its element. -/
theorem RawKoszulVec.toKoszul_applyD {x : RawKoszulVec S} (hx : x.IsValid Y.toList = true) :
    RawKoszulVec.toKoszul Y x.applyD = koszulD (RawKoszulVec.toKoszul Y x) := by
  induction x with
  | nil => rw [RawKoszulVec.applyD, List.flatMap_nil, RawKoszulVec.toKoszul_nil, map_zero]
  | cons t x ih =>
    rw [RawKoszulVec.isValid_iff, List.forall_mem_cons] at hx
    have he : RawKoszulVec.applyD (t :: x) =
        RawKoszulVec.applyD [t] ++ RawKoszulVec.applyD x := by
      simp [RawKoszulVec.applyD]
    rw [he, RawKoszulVec.toKoszul_append, ih (RawKoszulVec.isValid_iff.2 hx.2),
      RawKoszulVec.toKoszul_cons, map_add, RawKoszulVec.toKoszul_applyD_singleton hx.1.1 hx.1.2.1]

variable (θ : KLRWParams S Γ) [DecidableRel Γ.Adj] [DecidableEq S]

/-- A valid raw element of the Koszul complex that straightens to zero is zero. -/
theorem RawKoszulVec.toKoszul_eq_zero_of_isZero {fuel : ℕ} {x : RawKoszulVec S}
    (hx : x.IsValid Y.toList = true) (h : RawKoszulVec.IsZero θ P fuel Y.toList x = true) :
    RawKoszulVec.toKoszul Y x = 0 := by
  funext F
  rw [RawKoszulVec.toKoszul_apply hx, Pi.zero_apply]
  by_cases hF : positionsOf F ∈ (x.map (·.1)).dedup
  · exact RawPoly.toPoly_eq_zero_of_isZero θ (RawKoszulVec.isValid_component hx _)
      (List.all_eq_true.1 h _ hF)
  · rw [RawKoszulVec.component_eq_nil (mt List.mem_dedup.2 hF), RawPoly.toPoly_nil]

omit [DecidableEq V] [Fintype V] [CommRing S] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawKoszulVec.isValid_append {st : List (StrandData V numRed)} {x y : RawKoszulVec S}
    (hx : x.IsValid st = true) (hy : y.IsValid st = true) : (x ++ y).IsValid st = true := by
  rw [RawKoszulVec.isValid_iff] at hx hy ⊢
  exact List.forall_mem_append.2 ⟨hx, hy⟩

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawKoszulVec.isValid_map_mulMonomial {st : List (StrandData V numRed)}
    {x : RawKoszulVec S} (hx : x.IsValid st = true) (c : S) {ds : List ℕ}
    (hds : ∀ p ∈ ds, p ∈ blackPositions st) :
    RawKoszulVec.IsValid st (x.map fun u => (u.1, u.2.mulMonomial c ds)) = true := by
  rw [RawKoszulVec.isValid_iff] at hx ⊢
  simp only [List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(hx t ht).1, (hx t ht).2.1, RawPoly.isValid_mulMonomial hds (hx t ht).2.2⟩

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawKoszulVec.isValid_sub {st : List (StrandData V numRed)} {x y : RawKoszulVec S}
    (hx : x.IsValid st = true) (hy : y.IsValid st = true) : (x.sub y).IsValid st = true :=
  RawKoszulVec.isValid_append hx (RawKoszulVec.isValid_map_mulMonomial hy _ (by simp))

omit [DecidableEq V] [Fintype V] [DecidableRel Γ.Adj] [DecidableEq S] in
lemma RawKoszulVec.isValid_applyD {st : List (StrandData V numRed)} {x : RawKoszulVec S}
    (hx : x.IsValid st = true) : x.applyD.IsValid st = true := by
  rw [RawKoszulVec.isValid_iff] at hx ⊢
  intro u hu
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
  obtain ⟨hJ, hb, hf⟩ := hx t ht
  exact ⟨hJ.sublist List.erase_sublist, fun p hp => hb p (List.mem_of_mem_erase hp),
    RawPoly.isValid_mulMonomial (by simpa using hb i hi) hf⟩

end KoszulVec

/-! ## Polynomials in the dots acting on families of morphisms -/

section Action

variable [CommRing S] (θ : KLRWParams S Γ) (Y : KLRWObject P)

/-- The black positions of the object `Y`. -/
local notation "𝔹" =>
  {p : Fin P.numStrands // StrandData.color (KLRWObject.strandSeq Y p) = StrandColor.black}

/-- A polynomial in the black dots of `Y` as an endomorphism of `Y` in the KLRW category. -/
noncomputable def dotPolyHom (f : MvPolynomial 𝔹 S) : KLRWCat.of θ Y ⟶ KLRWCat.of θ Y :=
  ⟨dotPoly θ Y (rename Subtype.val f), dotPoly_mem_klrwHom θ Y _⟩

lemma dotPolyHom_val (f : MvPolynomial 𝔹 S) :
    (dotPolyHom θ Y f).val = dotPoly θ Y (rename Subtype.val f) := rfl

lemma dotPolyHom_add (f g : MvPolynomial 𝔹 S) :
    dotPolyHom θ Y (f + g) = dotPolyHom θ Y f + dotPolyHom θ Y g :=
  KLRWCat.hom_ext (by rw [dotPolyHom_val, map_add, map_add]; rfl)

lemma dotPolyHom_smul (c : S) (f : MvPolynomial 𝔹 S) :
    dotPolyHom θ Y (c • f) = c • dotPolyHom θ Y f :=
  KLRWCat.hom_ext (by rw [dotPolyHom_val, map_smul, map_smul]; rfl)

lemma dotPolyHom_mul (f g : MvPolynomial 𝔹 S) :
    dotPolyHom θ Y (f * g) = dotPolyHom θ Y f ≫ dotPolyHom θ Y g :=
  KLRWCat.hom_ext (by
    rw [KLRWCat.comp_val, dotPolyHom_val, dotPolyHom_val, dotPolyHom_val, ← dotPoly_mul, ← map_mul,
      mul_comm])

lemma dotPolyHom_one : dotPolyHom θ Y (1 : MvPolynomial 𝔹 S) = 𝟙 _ :=
  KLRWCat.hom_ext (by rw [dotPolyHom_val, map_one, dotPoly_one]; rfl)

/-- The action of the polynomials in the black dots of `Y` on the families of morphisms from `Y`
into the summands of `T`: the polynomial `f` acts by precomposition with the endomorphism
`dotPolyHom θ Y f` of `Y`. It is `S`-bilinear. -/
noncomputable def dotPolyAct (T : IdempotentSumComplex (KLRWCat θ P)) :
    MvPolynomial 𝔹 S →ₗ[S] T.HomFrom (KLRWCat.of θ Y) →ₗ[S] T.HomFrom (KLRWCat.of θ Y) :=
  LinearMap.mk₂ S (fun f z => homPrecomp S (dotPolyHom θ Y f) z)
    (fun f g z => by rw [dotPolyHom_add, homPrecomp_add])
    (fun c f z => by rw [dotPolyHom_smul, homPrecomp_smul])
    (fun f z w => map_add _ z w) (fun c f z => map_smul _ c z)

variable {Y} {T : IdempotentSumComplex (KLRWCat θ P)}

lemma dotPolyAct_apply (f : MvPolynomial 𝔹 S) (z : T.HomFrom (KLRWCat.of θ Y)) :
    dotPolyAct θ Y T f z = homPrecomp S (dotPolyHom θ Y f) z := rfl

lemma dotPolyAct_mul (f g : MvPolynomial 𝔹 S) (z : T.HomFrom (KLRWCat.of θ Y)) :
    dotPolyAct θ Y T (f * g) z = dotPolyAct θ Y T f (dotPolyAct θ Y T g z) := by
  rw [dotPolyAct_apply, dotPolyAct_apply, dotPolyAct_apply, homPrecomp_homPrecomp, dotPolyHom_mul]

lemma homD_dotPolyAct (f : MvPolynomial 𝔹 S) (z : T.HomFrom (KLRWCat.of θ Y)) :
    T.homD S _ (dotPolyAct θ Y T f z) = dotPolyAct θ Y T f (T.homD S _ z) :=
  homD_homPrecomp _ _

variable (S Y) in
/-- The monomial in the black dots of `Y` with the exponent `e p` at each black position `p`. -/
noncomputable def dotMono (e : Fin P.numStrands → ℕ) : MvPolynomial 𝔹 S :=
  ∏ q : 𝔹, X q ^ e q.1

lemma dotMono_add (e e' : Fin P.numStrands → ℕ) :
    dotMono S Y (e + e') = dotMono S Y e * dotMono S Y e' := by
  simp only [dotMono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

@[simp]
lemma dotMono_zero : dotMono S Y 0 = 1 := by
  simp [dotMono]

lemma dotMono_single {p : Fin P.numStrands} (hp : (Y.strandSeq p).color = .black) :
    dotMono S Y (fun q => if q = p then 1 else 0) = X ⟨p, hp⟩ := by
  rw [dotMono, Finset.prod_eq_single ⟨p, hp⟩ (fun q _ hq => ?_) (by simp)]
  · simp
  · rw [ite_eq_right fun h => hq (Subtype.ext h), pow_zero]

/-- The monomial of the numbers of black dots in a list is the product of their variables. -/
lemma dotMono_count {ds : List (Fin P.numStrands)}
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) :
    dotMono S Y (fun p => ds.count p) = ((ds.map (·.val)).map (dotVar S Y)).prod := by
  induction ds with
  | nil => simp [dotMono]
  | cons p ds ih =>
    have hp := color_eq_black_of_ne_red (hds p List.mem_cons_self)
    have he : (fun q => (p :: ds).count q) =
        (fun q => if q = p then 1 else 0) + fun q => ds.count q := by
      funext q
      by_cases h : q = p
      · simp [h, add_comm]
      · simp [h, Ne.symm h]
    rw [he, dotMono_add, dotMono_single hp, ih fun q hq => hds q (List.mem_cons_of_mem _ hq),
      List.map_cons, List.map_cons, List.prod_cons]
    exact congrArg (· * _) (dotVar_val ⟨p, hp⟩).symm

/-- **Dots as polynomials.** The dots `ds` at black positions of `Y` are the endomorphism of `Y`
of the monomial of their numbers. -/
theorem dotPolyHom_dotMono {ds : List (Fin P.numStrands)}
    (hds : ∀ p ∈ ds, (Y.strandSeq p).color ≠ .red) :
    dotPolyHom θ Y (dotMono S Y fun p => ds.count p) = dotsHom θ Y ds := by
  obtain ⟨l, rfl⟩ := exists_map_eq_of_ne_red hds
  refine KLRWCat.hom_ext ?_
  rw [dotPolyHom_val, dotMono_count hds, dotsHom_val, wordMorph_map_dot_eq_dotPoly, map_list_prod]
  simp only [List.map_map]
  refine congrArg (fun l => dotPoly θ Y (List.prod l)) (List.map_congr_left fun q _ => ?_)
  simp only [Function.comp_apply, dotVar_val, rename_X]

end Action

end KLRW.Certificate
