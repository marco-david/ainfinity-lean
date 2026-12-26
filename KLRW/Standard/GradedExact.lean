/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Exact
public import KLRW.Standard.LastBlockLength

/-! # The complex of standard modules, degree by degree

Let `P` have two red strands and weight zero, and let the parameters be units. The complex of
standard modules is one module with an endomorphism (`KLRW.standardDifferential`), and its exactness
is `KLRW.standardComplex_exact`. This file makes the degrees of the complex explicit and deduces the
exactness in every degree. The degree of the summand of a state is the number of black strands to
the right of the last red strand of the state (`KLRW.KLRWObject.lastBlockLength`).

## Main definitions

* `KLRW.standardDegreePart θ P n`: the part of degree `n` of the complex of standard modules.

## Main statements

* `KLRW.KLRWObject.lastBlockLength_of_moveElt_ne_zero`: the differential lowers the degree by one.
* `KLRW.mk_idemMorph_eq_zero_of_lastBlockLength_pos`: the cup module of a state of positive degree
  is zero.
* `KLRW.mem_range_standardDifferential_of_mem_standardDegreePart_succ`,
  `KLRW.map_standardDifferential_standardDegreePart_add_two`: exactness in positive degrees.
* `KLRW.map_standardDifferential_standardDegreePart_one`: exactness in degree zero.
* `KLRW.map_totalAugmentation_standardDegreePart_zero`: the augmentation maps the part of degree
  zero onto the cup modules.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type*} [CommRing S]

/-! ## The differential lowers the degree -/

namespace KLRWObject

section LastBlockLength

variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {Y Y₂ : KLRWObject P}

/-- **The differential lowers the degree by one**: if the component of the differential from `Y` to
`Y₂` is not zero, the last block of `Y` has one black strand more than the last block of `Y₂`. -/
theorem lastBlockLength_of_moveElt_ne_zero [LinearOrder V] (θ : KLRWParams S Γ)
    (h : moveElt θ Y Y₂ ≠ 0) : Y.lastBlockLength = Y₂.lastBlockLength + 1 := by
  obtain ⟨a, ha⟩ := exists_isLastRed_of_moveElt_ne_zero θ h
  obtain ⟨b, hb, hY₂⟩ := ha.exists_isLastRed_of_moveElt_ne_zero θ h
  rw [ha.lastBlockLength_eq, hY₂.lastBlockLength_eq]
  omega

end LastBlockLength

end KLRWObject

variable [DecidableRel Γ.Adj] {θ : KLRWParams S Γ}

/-! ## The parts of the complex -/

section DegreePart

variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {n : ℕ}

variable (θ P) in
/-- The part of degree `n` of the complex of standard modules: the elements whose components are
zero at all states with a degree different from `n`. -/
noncomputable def standardDegreePart (n : ℕ) :
    Submodule (KLRWAlg θ P) ((i : BlockRep P) → standardModule θ i.1) :=
  Submodule.pi {i | i.1.lastBlockLength ≠ n} fun _ => ⊥

/-- An element has degree `n` if its components at the states of the other degrees are zero. -/
lemma mem_standardDegreePart {y : (i : BlockRep P) → standardModule θ i.1} :
    y ∈ standardDegreePart θ P n ↔ ∀ i : BlockRep P, i.1.lastBlockLength ≠ n → y i = 0 :=
  Iff.rfl

/-- An element of the standard module of a state of degree `n` has degree `n`. -/
lemma single_mem_standardDegreePart [DecidableEq (BlockRep P)] {i : BlockRep P}
    (hi : i.1.lastBlockLength = n) (v : standardModule θ i.1) :
    Pi.single (M := fun i : BlockRep P => standardModule θ i.1) i v ∈
      standardDegreePart θ P n :=
  mem_standardDegreePart.2 fun j hj =>
    Pi.single_eq_of_ne (M := fun i : BlockRep P => standardModule θ i.1)
      (fun h : j = i => hj (h ▸ hi)) v

/-- The complex has no part in a degree larger than the number of black strands. -/
lemma standardDegreePart_eq_bot (hn : BasisSpan.height P.blackStrands < n) :
    standardDegreePart θ P n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hy =>
    funext fun i => hy i (i.1.lastBlockLength_le.trans_lt hn).ne

/-- Every element agrees in degree `n` with an element of the part of degree `n`. -/
lemma exists_mem_standardDegreePart_forall_eq (n : ℕ)
    (x : (i : BlockRep P) → standardModule θ i.1) :
    ∃ x' ∈ standardDegreePart θ P n, ∀ i : BlockRep P, i.1.lastBlockLength = n → x' i = x i :=
  ⟨fun i => if i.1.lastBlockLength = n then x i else 0,
    mem_standardDegreePart.2 fun _ hi => ite_eq_right hi, fun _ hi => ite_eq_left hi⟩

end DegreePart

variable {P : KLRWStructure Γ 2} {n : ℕ}

/-! ## The differential -/

section Differential

variable [LinearOrder V] (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable {y y' : (i : BlockRep P) → standardModule θ i.1}

/-- The component of the differential at a state `j` depends only on the components at the states
whose degree is larger by one. -/
theorem standardDifferential_apply_congr {j : BlockRep P}
    (h : ∀ i : BlockRep P, i.1.lastBlockLength = j.1.lastBlockLength + 1 → y i = y' i) :
    standardDifferential θ hw ht hu y j = standardDifferential θ hw ht hu y' j := by
  refine (totalMap_apply _ _ y j).trans (.trans ?_ (totalMap_apply _ _ y' j).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1.lastBlockLength = j.1.lastBlockLength + 1
  · rw [h i hi]
  · rw [standardMap_eq_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    rw [not_imp_comm.1 (lastBlockLength_of_moveElt_ne_zero θ) hi]
    exact zero_mem _

/-- The component of the differential at `j` is zero if the components at the states whose degree is
larger by one are zero. -/
lemma standardDifferential_apply_eq_zero {j : BlockRep P}
    (h : ∀ i : BlockRep P, i.1.lastBlockLength = j.1.lastBlockLength + 1 → y i = 0) :
    standardDifferential θ hw ht hu y j = 0 :=
  (standardDifferential_apply_congr hw ht hu (y' := 0) h).trans (by rw [map_zero, Pi.zero_apply])

/-- **The differential maps the part of degree `n + 1` to the part of degree `n`.** -/
theorem standardDifferential_mem_standardDegreePart (hy : y ∈ standardDegreePart θ P (n + 1)) :
    standardDifferential θ hw ht hu y ∈ standardDegreePart θ P n :=
  mem_standardDegreePart.2 fun _ hj =>
    standardDifferential_apply_eq_zero hw ht hu fun i hi => hy i (by simpa [hi] using hj)

/-- **The differential is zero on the part of degree zero.** -/
theorem standardDifferential_eq_zero_of_mem_standardDegreePart_zero
    (hy : y ∈ standardDegreePart θ P 0) : standardDifferential θ hw ht hu y = 0 :=
  funext fun _ => standardDifferential_apply_eq_zero hw ht hu fun i hi => hy i (by simp [hi])

/-- An element of degree `n` in the image of the differential is the image of an element of degree
`n + 1`. -/
theorem exists_mem_standardDegreePart_standardDifferential_eq (hy : y ∈ standardDegreePart θ P n)
    (h : y ∈ LinearMap.range (standardDifferential θ hw ht hu)) :
    ∃ y' ∈ standardDegreePart θ P (n + 1), standardDifferential θ hw ht hu y' = y := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨x', hx', hxx'⟩ := exists_mem_standardDegreePart_forall_eq (n + 1) x
  refine ⟨x', hx', funext fun j => ?_⟩
  by_cases hj : j.1.lastBlockLength = n
  · exact standardDifferential_apply_congr hw ht hu fun i hi => hxx' i (hj ▸ hi)
  · exact (standardDifferential_mem_standardDegreePart hw ht hu hx' j hj).trans (hy j hj).symm

end Differential

/-! ## The augmentation -/

section Augmentation

omit [DecidableRel Γ.Adj] in
/-- **The cup module of a state of positive degree is zero**: the class of its idempotent in
`A / A f A` is zero. Here `f` is the violated idempotent. -/
theorem mk_idemMorph_eq_zero_of_lastBlockLength_pos {Y : KLRWObject P}
    (hY : 0 < Y.lastBlockLength) :
    (Submodule.Quotient.mk (idemMorph θ Y) :
      KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) = 0 := by
  obtain ⟨ℓ, hℓ⟩ := Y.exists_val_add_one_eq two_pos
  exact (Submodule.Quotient.mk_eq_zero _).2 (TwoSidedIdeal.mem_asIdeal.2
    (idemMorph_mem_span_violatedIdem_of_color_last_eq_black hℓ ((lastBlockLength_pos_iff hℓ).1 hY)))

variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable {y y' : (i : BlockRep P) → standardModule θ i.1}

/-- The component of the augmentation at a state of positive degree is zero. -/
lemma totalAugmentation_apply_eq_zero {i : BlockRep P} (hi : 0 < i.1.lastBlockLength) :
    totalAugmentation hr ht hu y i = 0 :=
  Subtype.ext <| (Submodule.mem_bot _).1 <| (Submodule.span_singleton_eq_bot.2
    (mk_idemMorph_eq_zero_of_lastBlockLength_pos hi)).le (totalAugmentation hr ht hu y i).2

/-- The augmentation depends only on the components of degree zero. -/
theorem totalAugmentation_congr (h : ∀ i : BlockRep P, i.1.lastBlockLength = 0 → y i = y' i) :
    totalAugmentation hr ht hu y = totalAugmentation hr ht hu y' := by
  refine funext fun i => ?_
  obtain hi | hi := Nat.eq_zero_or_pos i.1.lastBlockLength
  · exact congrArg (standardAugmentation _) (h i hi)
  · rw [totalAugmentation_apply_eq_zero hr ht hu hi, totalAugmentation_apply_eq_zero hr ht hu hi]

/-- **The augmentation is zero on the parts of positive degree.** -/
theorem totalAugmentation_eq_zero_of_mem_standardDegreePart
    (hy : y ∈ standardDegreePart θ P (n + 1)) : totalAugmentation hr ht hu y = 0 :=
  (totalAugmentation_congr hr ht hu (y' := 0) fun i hi => hy i (by simp [hi])).trans (map_zero _)

/-- **The augmentation maps the part of degree zero onto the cup modules.** -/
theorem map_totalAugmentation_standardDegreePart_zero :
    (standardDegreePart θ P 0).map (totalAugmentation hr ht hu) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  obtain ⟨x, rfl⟩ := totalAugmentation_surjective hr ht hu z
  obtain ⟨x', hx', hxx'⟩ := exists_mem_standardDegreePart_forall_eq 0 x
  exact ⟨x', hx', totalAugmentation_congr hr ht hu hxx'⟩

end Augmentation

/-! ## Exactness -/

section Exact

variable [LinearOrder V] (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable {y : (i : BlockRep P) → standardModule θ i.1}

omit [LinearOrder V] in
/-- Let the last strand of `Z` be red. A combination of the basis elements at `Z` that has positive
degree is zero: a state with a cut at `Z` has degree zero. -/
lemma eq_zero_of_mem_standardDegreePart_succ_of_color_last_eq_red {Z : KLRWObject P}
    {ℓ : Fin P.numStrands} (hℓ : ℓ.val + 1 = P.numStrands) (hZ : (Z.strandSeq ℓ).color = .red)
    (hy : y ∈ standardDegreePart θ P (n + 1)) (hyZ : y ∈ Submodule.span S
      (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu '' {k | k.2.1.1 = Z})) :
    y = 0 := by
  have h := mem_span_totalBasis_of_apply_ne_zero ht hu hyZ (p := fun j => 0 < j.1.lastBlockLength)
    fun j hj => (not_imp_comm.1 (hy j) hj).symm ▸ n.succ_pos
  refine (Submodule.mem_bot S).1 (Submodule.span_le.2 (Set.image_subset_iff.2 ?_) h)
  rintro ⟨i, ⟨_, σ⟩, hσ⟩ ⟨rfl, hpos⟩
  have hred := color_last_eq_red_of_mem_standardIndexSet hℓ hZ hσ
  simp [(lastBlockLength_pos_iff hℓ).1 hpos] at hred

/-- **Exactness in positive degrees.** An element of positive degree that the differential kills is
in the image of the differential. The parameters `r` can be arbitrary. -/
theorem mem_range_standardDifferential_of_mem_standardDegreePart_succ
    (hy : y ∈ standardDegreePart θ P (n + 1)) (h : standardDifferential θ hw ht hu y = 0) :
    y ∈ LinearMap.range (standardDifferential θ hw ht hu) := by
  refine le_of_forall_mem_span_totalBasis
    (K := standardDegreePart θ P (n + 1) ⊓ LinearMap.ker (standardDifferential θ hw ht hu))
    (fun i : BlockRep P => i.2.2.isStandard) ht hu (fun Z x hx hxZ => ?_) ⟨hy, h⟩
  obtain ⟨ℓ, hℓ⟩ := Z.exists_val_add_one_eq two_pos
  cases hs : Z.strandSeq ℓ with
  | black c => exact exists_standardDifferential_eq hw ht hu hℓ hs hxZ hx.2
  | red m =>
    rw [eq_zero_of_mem_standardDegreePart_succ_of_color_last_eq_red ht hu hℓ
      (by rw [hs, StrandData.color_red]) hx.1 hxZ]
    exact zero_mem _

include hr in
/-- **Exactness in positive degrees.** An element of degree `n + 1` that the differential kills is
the image of an element of degree `n + 2`. The hypothesis on `r` is not needed, see
`KLRW.mem_range_standardDifferential_of_mem_standardDegreePart_succ`. -/
theorem exists_standardDifferential_eq_of_mem_standardDegreePart_succ
    (hy : y ∈ standardDegreePart θ P (n + 1)) (h : standardDifferential θ hw ht hu y = 0) :
    ∃ y' ∈ standardDegreePart θ P (n + 2), standardDifferential θ hw ht hu y' = y :=
  exists_mem_standardDegreePart_standardDifferential_eq hw ht hu hy <|
    ker_inf_ker_le_range_standardDifferential hw hr ht hu
      ⟨h, totalAugmentation_eq_zero_of_mem_standardDegreePart hr ht hu hy⟩

/-- **Exactness in degree zero.** An element of degree zero that the augmentation kills is the image
of an element of degree one. -/
theorem exists_standardDifferential_eq_of_mem_standardDegreePart_zero
    (hy : y ∈ standardDegreePart θ P 0) (h : totalAugmentation hr ht hu y = 0) :
    ∃ y' ∈ standardDegreePart θ P 1, standardDifferential θ hw ht hu y' = y :=
  exists_mem_standardDegreePart_standardDifferential_eq hw ht hu hy <|
    ker_inf_ker_le_range_standardDifferential hw hr ht hu
      ⟨standardDifferential_eq_zero_of_mem_standardDegreePart_zero hw ht hu hy, h⟩

include hr in
/-- **Exactness in positive degrees**, for submodules: the image of the part of degree `n + 2` is
the kernel of the differential on the part of degree `n + 1`. The hypothesis on `r` is not
needed. -/
theorem map_standardDifferential_standardDegreePart_add_two (n : ℕ) :
    (standardDegreePart θ P (n + 2)).map (standardDifferential θ hw ht hu) =
      standardDegreePart θ P (n + 1) ⊓ LinearMap.ker (standardDifferential θ hw ht hu) := by
  refine le_antisymm ?_ fun y hy =>
    exists_standardDifferential_eq_of_mem_standardDegreePart_succ hw hr ht hu hy.1 hy.2
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨standardDifferential_mem_standardDegreePart hw ht hu hy,
    congr($(standardDifferential_comp_standardDifferential hw ht hu) y)⟩

/-- **Exactness in degree zero**, for submodules: the image of the part of degree one is the kernel
of the augmentation on the part of degree zero. -/
theorem map_standardDifferential_standardDegreePart_one :
    (standardDegreePart θ P 1).map (standardDifferential θ hw ht hu) =
      standardDegreePart θ P 0 ⊓ LinearMap.ker (totalAugmentation hr ht hu) := by
  refine le_antisymm ?_ fun y hy =>
    exists_standardDifferential_eq_of_mem_standardDegreePart_zero hw hr ht hu hy.1 hy.2
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨standardDifferential_mem_standardDegreePart hw ht hu hy,
    congr($(totalAugmentation_comp_standardDifferential hr ht hu hw) y)⟩

end Exact

end KLRW
