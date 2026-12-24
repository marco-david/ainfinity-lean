/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Standard.Exact

/-! # The complex of standard modules, degree by degree

Let `P` have two red strands and weight zero, and let the parameters be units. The complex of
standard modules is one module with an endomorphism (`KLRW.standardDifferential`), and its exactness
is `KLRW.standardComplex_exact`. This file makes the degrees of the complex explicit and deduces the
exactness in every degree. The degree of the summand of a state is the number of black strands to
the right of the last red strand of the state.

## Main definitions

* `KLRW.KLRWObject.lastBlockLength Y`: the number of black strands of `Y` to the right of its last
  red strand.
* `KLRW.standardDegreePart θ P n`: the part of degree `n` of the complex of standard modules.

## Main statements

* `KLRW.KLRWObject.lastBlockLength_of_moveElt_ne_zero`: the differential lowers the degree by one.
* `KLRW.mk_idemMorph_eq_zero_of_lastBlockLength_pos`: the cup module of a state of positive degree
  is zero.
* `KLRW.map_standardDifferential_standardDegreePart_add_two`: exactness in positive degrees.
* `KLRW.map_standardDifferential_standardDegreePart_one`: exactness in degree zero.
* `KLRW.map_totalAugmentation_standardDegreePart_zero`: the augmentation maps the part of degree
  zero onto the cup modules.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {S : Type*} [CommRing S]

/-! ## The degree of a state -/

namespace KLRWObject

section LastBlockLength

variable {numRed : ℕ} {P : KLRWStructure Γ numRed} {W Y Y₂ : KLRWObject P}
variable {a ℓ : Fin P.numStrands}

/-- The number of black strands of `Y` to the right of its last red strand: the number of black
strands of the last block. It is the degree of the summand of `Y` in the complex of standard
modules. -/
def lastBlockLength (Y : KLRWObject P) : ℕ :=
  (Finset.univ.filter fun p => (Y.strandSeq p).color = .black ∧ Y.redBlock p = numRed).card

/-- If the last red strand is at the position `a`, all strands to the right of `a` are counted. -/
theorem IsLastRed.lastBlockLength_eq (ha : Y.IsLastRed a) :
    Y.lastBlockLength = P.numStrands - 1 - a := by
  rw [← Fin.card_Ioi, lastBlockLength]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
  refine ⟨fun ⟨hp, hb⟩ => ?_, fun h => ⟨ha.2 p h, ?_⟩⟩
  · by_contra! h
    obtain rfl | h := h.eq_or_lt
    · simp [ha.1] at hp
    · exact ((redBlock_lt_of_color_eq_red h ha.1).trans_le (Y.redBlock_le a)).ne hb
  · rw [redBlock_eq_of_le ha.2 h.le, redBlock_eq_numRed ha.2]

/-- **The states of a far class have the same degree.** -/
theorem IsFarReachable.lastBlockLength_eq (h : W.IsFarReachable Y) :
    W.lastBlockLength = Y.lastBlockLength := by
  simp only [lastBlockLength, h.color_eq, h.redBlock_eq]

/-- The degree is at most the number of black strands. -/
lemma lastBlockLength_le (Y : KLRWObject P) :
    Y.lastBlockLength ≤ BasisSpan.height P.blackStrands := by
  rw [← Y.content_eq, height_content]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.1)

/-- The degree is positive if and only if the last strand is black. -/
theorem lastBlockLength_pos_iff (hℓ : ℓ.val + 1 = P.numStrands) :
    0 < Y.lastBlockLength ↔ (Y.strandSeq ℓ).color = .black := by
  refine Finset.card_pos.trans ⟨fun ⟨p, hp⟩ => ?_, fun h => ⟨ℓ, ?_⟩⟩
  · obtain ⟨hp, hb⟩ := (Finset.mem_filter.1 hp).2
    refine (StrandColor.eq_black_or_eq_red _).resolve_right fun hr => ?_
    obtain rfl | h := (Fin.le_def.2 (by omega) : p ≤ ℓ).eq_or_lt
    · simp [hr] at hp
    · exact ((redBlock_lt_of_color_eq_red h hr).trans_le (Y.redBlock_le ℓ)).ne hb
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, h, Y.redBlock_last hℓ⟩

/-- **The differential lowers the degree by one**: if the component of the differential from `Y` to
`Y₂` is not zero, the last block of `Y` has one black strand more than the last block of `Y₂`. -/
theorem lastBlockLength_of_moveElt_ne_zero [LinearOrder V] (θ : KLRWParams S Γ)
    (h : moveElt θ Y Y₂ ≠ 0) : Y.lastBlockLength = Y₂.lastBlockLength + 1 := by
  obtain ⟨a, ha⟩ : ∃ a, Y.IsLastRed a := by
    by_contra! h0
    exact h (Finset.sum_eq_zero fun i _ => by
      rw [moveTerm_eq_zero θ (fun a _ ha => absurd ha (h0 a)), smul_zero])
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
  have hx : (fun i => if i.1.lastBlockLength = n + 1 then x i else 0) ∈
      standardDegreePart θ P (n + 1) := mem_standardDegreePart.2 fun i hi => ite_eq_right hi
  refine ⟨_, hx, funext fun j => ?_⟩
  by_cases hj : j.1.lastBlockLength = n
  · exact standardDifferential_apply_congr hw ht hu fun i hi => ite_eq_left (hj ▸ hi)
  · exact (standardDifferential_mem_standardDegreePart hw ht hu hx j hj).trans (hy j hj).symm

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
  exact ⟨fun i => if i.1.lastBlockLength = 0 then x i else 0,
    mem_standardDegreePart.2 fun i hi => ite_eq_right hi,
    totalAugmentation_congr hr ht hu fun i hi => ite_eq_left hi⟩

end Augmentation

/-! ## Exactness -/

section Exact

variable [LinearOrder V] (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable {y : (i : BlockRep P) → standardModule θ i.1}

include hr in
/-- **Exactness in positive degrees.** An element of degree `n + 1` that the differential kills is
the image of an element of degree `n + 2`. -/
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
the kernel of the differential on the part of degree `n + 1`. -/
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
