/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.LeftMappingCone
public import KLRW.Certificate.Strand.RawPlacement

/-! # Complexes that are given by raw certificates

The blocks of the strand variant (`docs/strand-variant.md`) are built by three operations on
complexes of formal direct summands: the placement next to other strands, the cone of a chain map,
and the product in two windows. This file has the same operations on raw certificates, and proves
that they agree: if a complex is *given* by a raw certificate (`KLRW.Certificate.IsGivenBy`), then
the new complex is given by the new certificate. So the tests of a step can compute with the cone
and with the product, which are not part of the data.

That `T` is given by a certificate means that the summands of `T` are numbered by the list of
summands of the certificate, and that the states, the degrees, the idempotents and the components
are the interpretations of the raw ones. It does not say that the certificate passes
`RawCertificate.check`. The equation `d ≫ d = 0` is a property of `T` here, and not a test.

## Main definitions

* `IsNumbering e N`: a bijection of a type with the numbers below `N`.
* `IsGivenBy T C e`: the complex `T` is given by the raw certificate `C`, for the numbering `e`.
* `isMapEntry`: the test of the source, the target and the degree of a component.
* `RawCertificate.checkShape`: this test for the differential, and the one for the idempotents.
* `RawCertificate.place`, `RawCertificate.cone`, `RawCertificate.concat`: the three operations.
* `RawCertificate.idemMatrix`: the diagonal matrix of the idempotents.

## Main statements

* `IsGivenBy.place`, `IsGivenBy.cone`, `IsGivenBy.concat`: the three operations agree.
* `IsNumbering.sum_leftEntry_mul_leftEntry`: products of matrices, computed by rows.
-/

@[expose] public section

namespace KLRW.Certificate

open CategoryTheory KLRW.Straightening

/-! ## Numberings -/

/-- The function `e` is a bijection of its domain with the numbers below `N`. -/
structure IsNumbering {ι : Type*} (e : ι → ℕ) (N : ℕ) : Prop where
  /-- Different elements have different numbers. -/
  injective : Function.Injective e
  /-- The numbers are below `N`. -/
  lt : ∀ a, e a < N
  /-- Every number below `N` is used. -/
  exists_eq : ∀ i < N, ∃ a, e a = i

namespace IsNumbering

variable {ι ι' : Type*} {e : ι → ℕ} {e' : ι' → ℕ} {N N' : ℕ}

/-- The numbers of `Fin N` are a numbering. -/
lemma fin_val (N : ℕ) : IsNumbering (Fin.val (n := N)) N :=
  ⟨Fin.val_injective, Fin.isLt, fun i hi => ⟨⟨i, hi⟩, rfl⟩⟩

/-- The single index has the number `0`. -/
lemma unit : IsNumbering (fun _ : Unit => 0) 1 :=
  ⟨fun _ _ _ => rfl, fun _ => Nat.zero_lt_one, fun _ hi => ⟨(), (Nat.lt_one_iff.1 hi).symm⟩⟩

/-- The numbering of a sum type: the numbers of the second type come last. -/
lemma sumElim (h : IsNumbering e N) (h' : IsNumbering e' N') :
    IsNumbering (Sum.elim e fun b => N + e' b) (N + N') where
  injective := h.injective.sumElim (fun _ _ hb => h'.injective (Nat.add_left_cancel hb))
    fun a b hab => (h.lt a).not_ge (hab ▸ Nat.le_add_right N (e' b))
  lt := Sum.rec (fun a => Nat.lt_add_right _ (h.lt a)) fun b => Nat.add_lt_add_left (h'.lt b) N
  exists_eq i hi := by
    obtain hlt | hle := lt_or_ge i N
    · obtain ⟨a, rfl⟩ := h.exists_eq i hlt
      exact ⟨.inl a, rfl⟩
    · obtain ⟨b, hb⟩ := h'.exists_eq (i - N) (by omega)
      exact ⟨.inr b, (congrArg (N + ·) hb).trans (Nat.add_sub_cancel' hle)⟩

/-- The numbering of a product type: first the pairs with the first element number `0`. -/
lemma prod (h : IsNumbering e N) (h' : IsNumbering e' N') :
    IsNumbering (fun a : ι × ι' => e a.1 * N' + e' a.2) (N * N') where
  injective a b hab := by
    obtain ⟨h₁, h₂⟩ := (mul_add_eq_iff_of_lt (h'.lt _) (h'.lt _)).1 hab
    exact Prod.ext (h.injective h₁) (h'.injective h₂)
  lt a := calc
    _ < (e a.1 + 1) * N' := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left (h'.lt _) _
    _ ≤ N * N' := Nat.mul_le_mul_right _ (h.lt _)
  exists_eq i hi := by
    have hN' : 0 < N' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
    obtain ⟨a, ha⟩ := h.exists_eq (i / N') (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hi))
    obtain ⟨b, hb⟩ := h'.exists_eq (i % N') (Nat.mod_lt _ hN')
    exact ⟨(a, b), by rw [ha, hb, Nat.div_add_mod']⟩

/-- A sum over a numbered type is a sum over the numbers. -/
lemma sum_eq [Fintype ι] {A : Type*} [AddCommMonoid A] (h : IsNumbering e N) (f : ℕ → A) :
    ∑ a, f (e a) = ∑ i : Fin N, f i :=
  Fintype.sum_bijective (fun a => (⟨e a, h.lt a⟩ : Fin N))
    ⟨fun _ _ hab => h.injective (congrArg Fin.val hab), fun i =>
      (h.exists_eq i i.2).imp fun _ ha => Fin.ext ha⟩ _ _ fun _ => rfl

end IsNumbering

/-! ## Raw certificates -/

section Raw

variable {S V : Type*} {n n₁ n₂ n' : ℕ}

/-- The test of a component of a matrix from the summands `A` to the summands `B` that lowers the
degree by `k`: both summands exist, the degrees fit, and every word goes from the state of the
source to the state of the target and uses only positions in range. -/
def isMapEntry [DecidableEq V] (k : ℕ) (A B : List (RawSummand S V n))
    (u : RawComponent S V n) : Bool :=
  match A[u.src]?, B[u.tgt]? with
  | some a, some b => a.hdeg = b.hdeg + k && u.elt.isFromTo a.state b.state
  | _, _ => false

namespace RawCertificate

/-- The test that the idempotents and the components of a certificate are morphisms between the
states of their summands, and that the components lower the degree by one. Nothing is
straightened. -/
def checkShape [DecidableEq V] (C : RawCertificate S V n) : Bool :=
  C.summands.all (fun s => s.idem.isFromTo s.state s.state) &&
    C.components.all (isMapEntry 1 C.summands C.summands)

/-- The certificate placed in a window. -/
def place (w : RawWindow V n n') (C : RawCertificate S V n) : RawCertificate S V n' where
  summands := C.summands.map fun s => ⟨w.state s.state, w.elt s.idem, s.hdeg, s.offset, s.label⟩
  components := w.matrix C.components

/-- The matrix of a chain map from `L` to `R`, with the signs `(-1) ^ h` for the degrees `h` of the
summands of `L`, and with the numbers of these summands raised by `N`. -/
def coneMatrix [CommRing S] (N : ℕ) (L : RawCertificate S V n) (φ : RawMatrix S V n) :
    RawMatrix S V n :=
  φ.map fun u => ⟨N + u.src, u.tgt,
    u.elt.smul ((-1) ^ ((L.summands[u.src]?.map (·.hdeg)).getD 0))⟩

/-- The cone of a chain map from `L` to `R`: first the summands of `R`, then those of `L` one degree
higher. -/
def cone [CommRing S] (R L : RawCertificate S V n) (φ : RawMatrix S V n) :
    RawCertificate S V n where
  summands := R.summands ++ L.summands.map fun s => { s with hdeg := s.hdeg + 1 }
  components := R.components ++
    (L.components.map fun u => ⟨R.summands.length + u.src, R.summands.length + u.tgt, u.elt⟩) ++
      L.coneMatrix R.summands.length φ

/-- The diagonal matrix of the idempotents, multiplied by `c h` for the summands of degree `h`. -/
def idemMatrix [CommRing S] (c : ℕ → S) (C : RawCertificate S V n) : RawMatrix S V n :=
  C.summands.zipIdx.map fun s => ⟨s.2, s.2, s.1.idem.smul (c s.1.hdeg)⟩

/-- The product in two adjacent windows. The pair of the summands `a` and `b` has the number
`a * m + b`, where `m` is the number of summands of the second certificate. -/
def concat [CommRing S] (e₁ : Fin n₁ → Fin n') (e₂ : Fin n₂ → Fin n') (C₁ : RawCertificate S V n₁)
    (C₂ : RawCertificate S V n₂) : RawCertificate S V n' where
  summands := C₁.summands.flatMap fun s => C₂.summands.map fun t =>
    ⟨concatState e₁ e₂ s.state t.state, s.idem.concat e₁ e₂ t.idem, s.hdeg + t.hdeg,
      s.offset + t.offset, 0⟩
  components :=
    RawMatrix.concat e₁ e₂ C₂.summands.length C₁.components (C₂.idemMatrix 1) ++
      RawMatrix.concat e₁ e₂ C₂.summands.length (C₁.idemMatrix fun h => (-1) ^ h) C₂.components

end RawCertificate

/-- What `isMapEntry` says. -/
lemma isMapEntry_spec [DecidableEq V] {k : ℕ} {A B : List (RawSummand S V n)}
    {u : RawComponent S V n} (h : isMapEntry k A B u = true) :
    ∃ a b, A[u.src]? = some a ∧ B[u.tgt]? = some b ∧ a.hdeg = b.hdeg + k ∧
      u.elt.isFromTo a.state b.state = true := by
  unfold isMapEntry at h
  split at h
  · rename_i a b ha hb
    exact ⟨a, b, ha, hb, by simpa using h⟩
  · simp at h

/-- The entry of a list of lists of the same length. -/
lemma getElem?_flatMap_map {α β γ : Type*} (l : List α) (m : List β) (f : α → β → γ) {i j : ℕ}
    (hj : j < m.length) : (l.flatMap fun a => m.map (f a))[i * m.length + j]? =
      l[i]?.bind fun a => m[j]?.map (f a) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [List.getElem?_append_left (l₁ := m.map (f a)) (by simpa using hj)]
    | succ i =>
      rw [List.getElem?_append_right (by simp; nlinarith), List.getElem?_cons_succ, ← ih]
      congr 1
      simp only [List.length_map, Nat.succ_mul]
      omega

/-- A sum over a numbered list with one non-zero term. -/
lemma sum_map_zipIdx_ite {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) (i : ℕ) :
    (l.zipIdx.map fun s => if s.2 = i then f s.1 else 0).sum = (l[i]?.map f).getD 0 := by
  suffices ∀ k, ((l.zipIdx k).map fun s => if s.2 = k + i then f s.1 else 0).sum =
      (l[i]?.map f).getD 0 by simpa using this 0
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    intro k
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
    cases i with
    | zero =>
      rw [List.sum_eq_zero fun z hz => ?_]
      · simp
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
        exact ite_eq_right (by have := List.le_snd_of_mem_zipIdx hu; omega)
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using ih i (k + 1)

end Raw

/-! ## Given complexes -/

variable {S V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {n n₁ n₂ n' : ℕ}
variable {P : KLRWStructure Γ n} {P₁ : KLRWStructure Γ n₁} {P₂ : KLRWStructure Γ n₂}
variable {P' : KLRWStructure Γ n'} [CommRing S] {θ : KLRWParams S Γ}

/-- The complex `T` is given by the raw certificate `C`: the function `e` numbers the summands of
`T` by those of `C`, and the degrees, the states, the idempotents and the components are the
interpretations of the raw ones. -/
structure IsGivenBy (T : IdempotentSumComplex (KLRWCat θ P)) (C : RawCertificate S V n)
    (e : T.ι → ℕ) : Prop where
  /-- The summands are numbered. -/
  numbering : IsNumbering e C.summands.length
  /-- The degrees, the states and the idempotents. -/
  exists_summand : ∀ a, ∃ s, C.summands[e a]? = some s ∧ T.deg a = s.hdeg ∧
    (T.obj a).toKLRWObject.toList = s.state ∧ leftIdem T a = s.idem.leftInterp θ P
  /-- The components of the differential. -/
  leftComponent_eq : ∀ a b, leftComponent T a b =
    RawMatrix.leftEntry θ P C.components (e a) (e b)

/-- **Products of matrices, computed by rows.** The index in the middle runs over a numbered
type. -/
lemma IsNumbering.sum_leftEntry_mul_leftEntry {ι : Type*} [Fintype ι] {e : ι → ℕ} {N : ℕ}
    (h : IsNumbering e N) {x : RawMatrix S V n} (hx : ∀ u ∈ x, u.tgt < N) (y : RawMatrix S V n)
    (a c : ℕ) : ∑ b, x.leftEntry θ P a (e b) * y.leftEntry θ P (e b) c =
      (x.rowComp y a).leftEntry θ P a c := by
  rw [h.sum_eq fun i => x.leftEntry θ P a i * y.leftEntry θ P i c, RawMatrix.leftEntry,
    RawElt.leftInterp, RawMatrix.interp_entry_rowComp θ P hx]
  simp only [RawMatrix.leftEntry, RawElt.leftInterp, map_sum, Finset.unop_sum, unop_flip_mul]

namespace IsGivenBy

variable {T L R : IdempotentSumComplex (KLRWCat θ P)} {C CL CR : RawCertificate S V n}
variable {e : T.ι → ℕ} {eL : L.ι → ℕ} {eR : R.ι → ℕ}

/-- The components of a matrix that starts at the summands of a given complex are placeable. -/
lemma isPlaceable (h : IsGivenBy T C e) {k : ℕ} {B : List (RawSummand S V n)}
    {u : RawComponent S V n} (hu : isMapEntry k C.summands B u = true) : u.elt.IsPlaceable P := by
  obtain ⟨s, t, hs, -, -, hst⟩ := isMapEntry_spec hu
  obtain ⟨a, ha⟩ := h.numbering.exists_eq _ (List.getElem?_eq_some_iff.1 hs).1
  obtain ⟨s', hs', -, hX, -⟩ := h.exists_summand a
  rw [ha, hs] at hs'
  cases hs'
  exact RawElt.isPlaceable_of_isFromTo hst hX

/-- The idempotents of a given complex are placeable, if they pass the test of the shape. -/
lemma isPlaceable_idem (h : IsGivenBy T C e) (hC : C.checkShape = true) {s : RawSummand S V n}
    (hs : s ∈ C.summands) : s.idem.IsPlaceable P := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
  obtain ⟨a, rfl⟩ := h.numbering.exists_eq i hi
  obtain ⟨s', hs', -, hX, -⟩ := h.exists_summand a
  rw [List.getElem?_eq_getElem hi] at hs'
  cases hs'
  exact RawElt.isPlaceable_of_isFromTo
    (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hC).1 _ hs) hX

omit [Fintype V] [CommRing S] in
/-- The components of a given complex pass the test of a matrix that lowers the degree by one. -/
lemma _root_.KLRW.Certificate.RawCertificate.isMapEntry_of_checkShape (hC : C.checkShape = true)
    {u : RawComponent S V n} (hu : u ∈ C.components) :
    isMapEntry 1 C.summands C.summands u = true :=
  List.all_eq_true.1 (Bool.and_eq_true_iff.1 hC).2 u hu

omit [Fintype V] [CommRing S] in
/-- The source and the target of a component are numbers of summands. -/
lemma _root_.KLRW.Certificate.src_lt_and_tgt_lt_of_isMapEntry {k : ℕ}
    {A B : List (RawSummand S V n)} {u : RawComponent S V n} (h : isMapEntry k A B u = true) :
    u.src < A.length ∧ u.tgt < B.length := by
  obtain ⟨a, b, ha, hb, -⟩ := isMapEntry_spec h
  exact ⟨(List.getElem?_eq_some_iff.1 ha).1, (List.getElem?_eq_some_iff.1 hb).1⟩

/-- **The placed complex** is given by the placed certificate. -/
theorem place (h : IsGivenBy T C e) (hC : C.checkShape = true) {w : RawWindow V n n'}
    {κ : Placement P P'} (hw : w.Describes κ) :
    IsGivenBy (T.map (κ.functor θ)) (C.place w) e where
  numbering := by simpa [RawCertificate.place] using h.numbering
  exists_summand a := by
    obtain ⟨s, hs, hd, hX, hi⟩ := h.exists_summand a
    refine ⟨⟨w.state s.state, w.elt s.idem, s.hdeg, s.offset, s.label⟩, ?_, hd, ?_, ?_⟩
    · rw [RawCertificate.place, List.getElem?_map, hs, Option.map_some]
    · rw [← hX]
      exact hw.toList_obj _
    · rw [κ.leftIdem_map_functor, hi, RawWindow.leftInterp_elt hw θ
        (h.isPlaceable_idem hC (List.mem_of_getElem? hs))]
  leftComponent_eq a b := by
    rw [κ.leftComponent_map_functor, h.leftComponent_eq, RawCertificate.place,
      RawWindow.leftEntry_matrix hw θ fun u hu => h.isPlaceable (C.isMapEntry_of_checkShape hC hu)]

/-! ### The cone -/

/-- A sign of the ring of coefficients acts as an integer. -/
lemma _root_.KLRW.Certificate.neg_one_pow_smul_eq_zsmul {M : Type*} [AddCommGroup M] [Module S M]
    (k : ℕ) (x : M) : (-1 : S) ^ k • x = (-1 : ℤ) ^ k • x := by
  rw [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The entries of a matrix with shifted numbers. -/
lemma _root_.KLRW.Certificate.RawMatrix.leftEntry_map_add (x : RawMatrix S V n) (N a b : ℕ) :
    RawMatrix.leftEntry θ P (x.map fun u => ⟨N + u.src, N + u.tgt, u.elt⟩) (N + a) (N + b) =
      x.leftEntry θ P a b := by
  simp only [RawMatrix.leftEntry_eq_sum, List.map_map, Function.comp_def, Nat.add_left_cancel_iff]

/-- The entries of a matrix with shifted numbers that start at an old summand. -/
lemma _root_.KLRW.Certificate.RawMatrix.leftEntry_map_add_of_src_lt (x : RawMatrix S V n)
    {N a : ℕ} (ha : a < N) (b : ℕ) :
    RawMatrix.leftEntry θ P (x.map fun u => ⟨N + u.src, N + u.tgt, u.elt⟩) a b = 0 :=
  RawMatrix.leftEntry_eq_zero θ fun u hu hs => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
    exact absurd ha (hs ▸ (Nat.le_add_right N v.src).not_gt)

/-- The entries of a matrix with shifted numbers that end at an old summand. -/
lemma _root_.KLRW.Certificate.RawMatrix.leftEntry_map_add_of_tgt_lt (x : RawMatrix S V n)
    {N b : ℕ} (hb : b < N) (a : ℕ) :
    RawMatrix.leftEntry θ P (x.map fun u => ⟨N + u.src, N + u.tgt, u.elt⟩) a b = 0 :=
  RawMatrix.leftEntry_eq_zero θ fun u hu _ ht => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
    exact absurd hb (ht ▸ (Nat.le_add_right N v.tgt).not_gt)

/-- The entries of the matrix of a chain map in the cone that start at an old summand. -/
lemma _root_.KLRW.Certificate.RawCertificate.leftEntry_coneMatrix_of_src_lt
    (CL : RawCertificate S V n) (x : RawMatrix S V n) {N a : ℕ} (ha : a < N) (b : ℕ) :
    RawMatrix.leftEntry θ P (CL.coneMatrix N x) a b = 0 :=
  RawMatrix.leftEntry_eq_zero θ fun u hu hs => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
    exact absurd ha (hs ▸ (Nat.le_add_right N v.src).not_gt)

/-- There are no components at a number that is too large. -/
lemma _root_.KLRW.Certificate.RawCertificate.leftEntry_eq_zero_of_src
    (hC : C.checkShape = true) {a : ℕ} (ha : C.summands.length ≤ a) (b : ℕ) :
    RawMatrix.leftEntry θ P C.components a b = 0 :=
  RawMatrix.leftEntry_eq_zero θ fun _ hu hs _ => ha.not_gt
    (hs ▸ (src_lt_and_tgt_lt_of_isMapEntry (C.isMapEntry_of_checkShape hC hu)).1)

/-- There are no components to a number that is too large. -/
lemma _root_.KLRW.Certificate.RawCertificate.leftEntry_eq_zero_of_tgt
    (hC : C.checkShape = true) {b : ℕ} (hb : C.summands.length ≤ b) (a : ℕ) :
    RawMatrix.leftEntry θ P C.components a b = 0 :=
  RawMatrix.leftEntry_eq_zero θ fun _ hu _ ht => hb.not_gt
    (ht ▸ (src_lt_and_tgt_lt_of_isMapEntry (C.isMapEntry_of_checkShape hC hu)).2)

/-- The entries of the matrix of a chain map in the cone. -/
lemma leftEntry_coneMatrix (hL : IsGivenBy L CL eL) (φ : RawMatrix S V n) (N : ℕ) (c : L.ι)
    (b : ℕ) : RawMatrix.leftEntry θ P (CL.coneMatrix N φ) (N + eL c) b =
      (-1 : ℤ) ^ L.deg c • φ.leftEntry θ P (eL c) b := by
  obtain ⟨s, hs, hd, -⟩ := hL.exists_summand c
  rw [RawMatrix.leftEntry_eq_sum, RawMatrix.leftEntry_eq_sum, RawCertificate.coneMatrix,
    List.map_map, List.smul_sum, List.map_map, hd]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp only [Function.comp_apply, Nat.add_left_cancel_iff]
  split_ifs with h
  · rw [h.1, hs, Option.map_some, Option.getD_some, leftInterp_smul, neg_one_pow_smul_eq_zsmul]
  · rw [smul_zero]

/-- **The cone of a chain map** is given by the cone of the raw matrix of the chain map. -/
theorem cone (hL : IsGivenBy L CL eL) (hR : IsGivenBy R CR eR) (hCR : CR.checkShape = true)
    {φ : IdempotentSumComplex.ChainMap L R} {x : RawMatrix S V n}
    (hx : ∀ u ∈ x, isMapEntry 0 CL.summands CR.summands u = true)
    (hφ : ∀ c b, leftApp φ c b = x.leftEntry θ P (eL c) (eR b)) :
    IsGivenBy φ.cone (CR.cone CL x) (Sum.elim eR fun c => CR.summands.length + eL c) where
  numbering := by
    rw [RawCertificate.cone, List.length_append, List.length_map]
    exact hR.numbering.sumElim hL.numbering
  exists_summand a := by
    rcases a with b | c
    · obtain ⟨s, hs, h⟩ := hR.exists_summand b
      exact ⟨s, (List.getElem?_append_left (hR.numbering.lt b)).trans hs, h⟩
    · obtain ⟨s, hs, hd, h⟩ := hL.exists_summand c
      refine ⟨{ s with hdeg := s.hdeg + 1 }, ?_, congrArg (· + 1) hd, h⟩
      refine (List.getElem?_append_right (Nat.le_add_right _ _)).trans ?_
      rw [Nat.add_sub_cancel_left, List.getElem?_map, hs, Option.map_some]
  leftComponent_eq
    | .inl b, .inl b' => by
      rw [leftComponent_cone_inl_inl, hR.leftComponent_eq, RawCertificate.cone]
      simp only [RawMatrix.leftEntry_append, Sum.elim_inl]
      rw [RawMatrix.leftEntry_map_add_of_src_lt _ (hR.numbering.lt b),
        RawCertificate.leftEntry_coneMatrix_of_src_lt _ _ (hR.numbering.lt b), add_zero, add_zero]
    | .inl b, .inr c => by
      rw [leftComponent_cone_inl_inr, RawCertificate.cone]
      simp only [RawMatrix.leftEntry_append, Sum.elim_inl, Sum.elim_inr]
      rw [RawMatrix.leftEntry_map_add_of_src_lt _ (hR.numbering.lt b),
        RawCertificate.leftEntry_coneMatrix_of_src_lt _ _ (hR.numbering.lt b),
        RawCertificate.leftEntry_eq_zero_of_tgt hCR (Nat.le_add_right _ _), add_zero, add_zero]
    | .inr c, .inl b => by
      rw [leftComponent_cone_inr_inl, RawCertificate.cone, hφ]
      simp only [RawMatrix.leftEntry_append, Sum.elim_inl, Sum.elim_inr]
      rw [hL.leftEntry_coneMatrix,
        RawCertificate.leftEntry_eq_zero_of_src hCR (Nat.le_add_right _ _),
        RawMatrix.leftEntry_map_add_of_tgt_lt _ (hR.numbering.lt b), zero_add, zero_add]
    | .inr c, .inr c' => by
      rw [leftComponent_cone_inr_inr, RawCertificate.cone, hL.leftComponent_eq]
      simp only [RawMatrix.leftEntry_append, Sum.elim_inr]
      rw [RawMatrix.leftEntry_map_add,
        RawCertificate.leftEntry_eq_zero_of_src hCR (Nat.le_add_right _ _),
        RawMatrix.leftEntry_eq_zero θ (x := CL.coneMatrix _ x), zero_add, add_zero]
      intro u hu _ ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      exact (src_lt_and_tgt_lt_of_isMapEntry (hx v hv)).2.not_ge (ht ▸ Nat.le_add_right _ _)

/-! ### The product -/

/-- The entries of the diagonal matrix of the idempotents of a raw certificate. -/
lemma _root_.KLRW.Certificate.RawCertificate.leftEntry_idemMatrix (C : RawCertificate S V n)
    (c : ℕ → S) {a : ℕ} {s : RawSummand S V n} (hs : C.summands[a]? = some s) (b : ℕ) :
    (C.idemMatrix c).leftEntry θ P a b =
      if a = b then c s.hdeg • s.idem.leftInterp θ P else 0 := by
  rw [RawMatrix.leftEntry_eq_sum, RawCertificate.idemMatrix, List.map_map]
  split_ifs with hab
  · subst hab
    simp only [Function.comp_def, and_self, leftInterp_smul]
    refine (sum_map_zipIdx_ite C.summands (fun s => c s.hdeg • s.idem.leftInterp θ P) _).trans ?_
    rw [hs, Option.map_some, Option.getD_some]
  · refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
    exact ite_eq_right fun h' => hab (h'.1.symm.trans h'.2)

/-- The entries of the diagonal matrix of the idempotents of a given complex. -/
lemma leftEntry_idemMatrix [DecidableEq T.ι] (h : IsGivenBy T C e) (c : ℕ → S) (a b : T.ι) :
    (C.idemMatrix c).leftEntry θ P (e a) (e b) =
      if a = b then c (T.deg a) • leftIdem T a else 0 := by
  obtain ⟨s, hs, hd, -, hi⟩ := h.exists_summand a
  rw [C.leftEntry_idemMatrix c hs, hd, hi]
  exact ite_cond_congr (propext h.numbering.injective.eq_iff)

/-- The diagonal matrix of the idempotents has placeable components with numbers in range. -/
lemma isPlaceable_idemMatrix (h : IsGivenBy T C e) (hC : C.checkShape = true) (c : ℕ → S)
    {u : RawComponent S V n} (hu : u ∈ C.idemMatrix c) :
    u.elt.IsPlaceable P ∧ u.src < C.summands.length ∧ u.tgt < C.summands.length := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
  have hlt := (List.mem_zipIdx' hs).1
  exact ⟨(h.isPlaceable_idem hC (List.fst_mem_of_mem_zipIdx hs)).smul _, hlt, hlt⟩

variable {T₁ : IdempotentSumComplex (KLRWCat θ P₁)} {T₂ : IdempotentSumComplex (KLRWCat θ P₂)}
variable {C₁ : RawCertificate S V n₁} {C₂ : RawCertificate S V n₂} {t₁ : T₁.ι → ℕ} {t₂ : T₂.ι → ℕ}

/-- **The product complex** is given by the product of the certificates. -/
theorem concat (h₁ : IsGivenBy T₁ C₁ t₁) (h₂ : IsGivenBy T₂ C₂ t₂) (hC₁ : C₁.checkShape = true)
    (hC₂ : C₂.checkShape = true) {e₁ : Fin n₁ → Fin n'} {e₂ : Fin n₂ → Fin n'}
    {β : BiPlacement P₁ P₂ P'} (hβ : IsConcat e₁ e₂ β) :
    IsGivenBy (β.prod T₁ T₂) (C₁.concat e₁ e₂ C₂)
      fun a => t₁ a.1 * C₂.summands.length + t₂ a.2 where
  numbering := by
    have : (C₁.concat e₁ e₂ C₂).summands.length = C₁.summands.length * C₂.summands.length := by
      simp [RawCertificate.concat, List.length_flatMap]
    exact this ▸ h₁.numbering.prod h₂.numbering
  exists_summand a := by
    obtain ⟨s, hs, hsd, hsX, hsi⟩ := h₁.exists_summand a.1
    obtain ⟨t, ht, htd, htX, hti⟩ := h₂.exists_summand a.2
    refine ⟨_, (getElem?_flatMap_map _ _ _ (h₂.numbering.lt _)).trans (by rw [hs, ht]; rfl),
      congrArg₂ _ hsd htd, ?_, ?_⟩
    · exact (hβ.toList_obj _ _).trans (congrArg₂ _ hsX htX)
    · rw [β.leftIdem_prod, hsi, hti, leftInterp_concat hβ θ
        (h₁.isPlaceable_idem hC₁ (List.mem_of_getElem? hs))
        (h₂.isPlaceable_idem hC₂ (List.mem_of_getElem? ht))]
  leftComponent_eq a b := by
    classical
    have hlt (u) (hu : u ∈ C₂.components) := src_lt_and_tgt_lt_of_isMapEntry
      (C₂.isMapEntry_of_checkShape hC₂ hu)
    rw [β.leftComponent_prod, RawCertificate.concat]
    rw [RawMatrix.leftEntry_append, RawMatrix.leftEntry_concat hβ θ
        (fun u hu => h₁.isPlaceable (C₁.isMapEntry_of_checkShape hC₁ hu))
        (fun u hu => h₂.isPlaceable_idemMatrix hC₂ 1 hu) (h₂.numbering.lt _) (h₂.numbering.lt _),
      RawMatrix.leftEntry_concat hβ θ (fun u hu => (h₁.isPlaceable_idemMatrix hC₁ _ hu).1)
        (fun u hu => ⟨h₂.isPlaceable (C₂.isMapEntry_of_checkShape hC₂ hu), hlt u hu⟩)
        (h₂.numbering.lt _) (h₂.numbering.lt _),
      h₁.leftEntry_idemMatrix, h₂.leftEntry_idemMatrix, ← h₁.leftComponent_eq,
      ← h₂.leftComponent_eq]
    congr 1 <;> split_ifs <;> simp only [map_zero, LinearMap.zero_apply, Pi.one_apply, one_smul,
      neg_one_pow_smul_eq_zsmul, map_zsmul, LinearMap.smul_apply]

end IsGivenBy

end KLRW.Certificate
