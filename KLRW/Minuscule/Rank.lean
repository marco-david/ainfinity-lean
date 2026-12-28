/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.Ideal
public import KLRW.Minuscule.HomogeneousRep
public import KLRW.Minuscule.Presentation
public import KLRW.Minuscule.Weight

/-! # The rank of the cup module of a minuscule state

Let `X` be a minuscule state of a structure of weight zero, and let the parameters be units.
The left module `A e_X / A f A e_X` is free over the ring of coefficients, and the canonical
morphisms from `X` to the states of its far class are a basis. So its rank is the number of
states of the far class.

That these morphisms span is the theorem of `KLRW/Minuscule/Presentation.lean`, reflected by the
anti-involution of the algebra; it needs parameters that are units. That they are linearly
independent holds for all parameters: the far class is a homogeneous set of states
(`KLRW/Minuscule/HomogeneousRep.lean`), and in its homogeneous representation the ideal `A f A`
acts by zero while the canonical morphisms act by distinct matrix units.

The weight zero is used at the right end only: a black strand that stands next to the last red
strand in a state of the class must pair positively with the label of that strand. If it pairs
to zero, the two strands cross freely, and then `e_X` lies in `A f A` and the module is zero.

The far class is also homogeneous if there is one red strand
(`KLRW.KLRWObject.IsMinuscule.isHomogeneousClass`): this strand is the first one, so no black strand
is to its left. The homogeneous representation (`KLRW.homogeneousRep`) is then a module of rank one
at each state of the class. If there is a black strand, these states are violated, so `A f A` does
not act by zero on it, and the theorems on `A e_X / A f A e_X` below do not concern this case.

## Main statements

* `KLRW.KLRWObject.IsMinuscule.isHomogeneousClass`: the far class of a minuscule state is
  homogeneous if the weight is zero or there is one red strand.
* `KLRW.KLRWObject.IsMinuscule.linearIndependent_mk_farMorph`: the canonical morphisms from `X`
  are linearly independent modulo `A f A`.
* `KLRW.KLRWObject.IsMinuscule.span_mk_farMorph`: they span `A e_X / A f A e_X`.
* `KLRW.KLRWObject.IsMinuscule.farMorphBasis`: the basis of `A e_X / A f A e_X`.
* `KLRW.KLRWObject.IsMinuscule.finrank_span_mk_idemMorph`: the rank of `A e_X / A f A e_X` is
  the number of states of the far class of `X`.
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

namespace KLRWObject

namespace IsMinuscule

variable {X : KLRWObject P}

/-- In a minuscule state of weight zero, a black strand to the left of a red strand pairs to `1`
with its label. -/
theorem redStrands_eq_one_of_weight_eq_zero (hX : X.IsMinuscule) (hw : P.weight = 0)
    {k : Fin (P.numStrands - 1)} {i : V} {m : Fin numRed}
    (h : X.AtCross k (.black i) (.red m)) : P.redStrands m i = 1 := by
  have hlast := hX.val_eq_zero_or_of_color_eq_red (adjRight k) (by rw [h.2]; rfl)
  rw [val_adjRight] at hlast
  have hsum := X.pairingBefore_adjRight_add_pairing (k := k) (by omega) i
  rw [X.pairingBefore_adjRight, hX.pairingBefore_eq_one _ i h.1, h.1, h.2, hw,
    StrandData.pairing_black_self, StrandData.pairing_red, BasisSpan.zero_apply] at hsum
  omega

/-- The last strand of a minuscule state of weight zero is red. -/
lemma not_isRightViolated_of_weight_eq_zero (hX : X.IsMinuscule) (hw : P.weight = 0) :
    ¬ IsRightViolated X := by
  refine not_isRightViolated_iff.2 fun p hp => ?_
  rcases hi : X.strandSeq p with i | m
  · have h := X.pairingBefore_add_pairing_of_last hp i
    rw [hX.pairingBefore_eq_one _ i hi, hi, hw, StrandData.pairing_black_self,
      BasisSpan.zero_apply] at h
    exact absurd h (by decide)
  · rfl

/-- In a minuscule state with one red strand, no strand is to the left of the red strand. -/
lemma not_atCross_red_right (hX : X.IsMinuscule) (h1 : numRed = 1) {k : Fin (P.numStrands - 1)}
    {d : StrandData V numRed} {m : Fin numRed} : ¬ X.AtCross k d (.red m) := fun h =>
  have h0 := eq_of_color_eq_red (p := adjRight k) h1 (by rw [h.2]; rfl)
    (hX.color_eq_red_of_val_eq_zero ⟨0, (adjRight k).pos⟩ rfl)
  Nat.succ_ne_zero _ (Fin.ext_iff.1 h0)

/-- In a minuscule state of a structure that has weight zero or one red strand, a black strand to
the left of a red strand pairs to `1` with its label. For one red strand there is no such black
strand. -/
lemma redStrands_eq_one_of_black_red (hX : X.IsMinuscule) (hP : P.weight = 0 ∨ numRed = 1)
    {k : Fin (P.numStrands - 1)} {i : V} {m : Fin numRed}
    (h : X.AtCross k (.black i) (.red m)) : P.redStrands m i = 1 :=
  hP.elim (hX.redStrands_eq_one_of_weight_eq_zero · h) fun h1 =>
    (hX.not_atCross_red_right h1 h).elim

/-- In a minuscule state, a black strand to the right of a red strand pairs to `1` with its
label. -/
@[deprecated redStrands_eq_one +typeChanged (since := "2026-12-28")]
lemma redStrands_eq_one_of_red_black (hX : X.IsMinuscule) {k : Fin (P.numStrands - 1)} {i : V}
    {m : Fin numRed} (h : X.AtCross k (.red m) (.black i)) : P.redStrands m i = 1 :=
  hX.redStrands_eq_one h

/-- The far class of a minuscule state is a homogeneous set of states, if the weight of the
structure is zero or if there is one red strand. -/
theorem isHomogeneousClass (hX : X.IsMinuscule) (hP : P.weight = 0 ∨ numRed = 1) :
    IsHomogeneousClass {Y | X.IsFarReachable Y} where
  afterCross_mem hM hk := IsFarReachable.afterCross hM hk
  not_sameBlack k i hM := (IsFarReachable.isMinuscule hM hX).not_sameBlack k i
  not_braidAdjacent k i j hM := (IsFarReachable.isMinuscule hM hX).not_braidAdjacent k i j
  redStrands_ne_one_of_braidRed hM h :=
    absurd h ((IsFarReachable.isMinuscule hM hX).not_braidRed _ _ _)
  redStrands_pos_of_red_black hM h :=
    ((IsFarReachable.isMinuscule hM hX).redStrands_eq_one h).symm ▸ one_pos
  redStrands_pos_of_black_red hM h :=
    ((IsFarReachable.isMinuscule hM hX).redStrands_eq_one_of_black_red hP h).symm ▸ one_pos

variable (θ : KLRWParams S Γ)

/-- The ideal `A f A` acts by zero in the homogeneous representation of the far class of a minuscule
state of weight zero. -/
lemma homogeneousRep_eq_zero_of_mem (hX : X.IsMinuscule) (hw : P.weight = 0) {a : KLRWAlg θ P}
    (ha : a ∈ TwoSidedIdeal.span {violatedIdem θ P}) :
    homogeneousRep θ (hX.isHomogeneousClass (.inl hw)) a = 0 :=
  homogeneousRep_eq_zero_of_mem_span_violatedIdem θ _
    (fun _ hM => (IsFarReachable.isMinuscule hM hX).not_isViolated
      ((IsFarReachable.isMinuscule hM hX).not_isRightViolated_of_weight_eq_zero hw)) ha

/-- The value of the homogeneous representation of the far class of `X` at the basis vector of
`X`, as a linear map on `A / A f A`. -/
noncomputable def homogeneousEval (hX : X.IsMinuscule) (hw : P.weight = 0) :
    (KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) →ₗ[S]
      ({Y | X.IsFarReachable Y} → S) :=
  Submodule.liftQRestrictScalars _
    ((LinearMap.applyₗ (Pi.single ⟨X, .refl X⟩ 1)).comp
      (homogeneousRep θ (hX.isHomogeneousClass (.inl hw))).toLinearMap)
    fun a ha => by
      simp [hX.homogeneousRep_eq_zero_of_mem θ hw (TwoSidedIdeal.mem_asIdeal.1 ha)]

/-- The canonical morphism from `X` to `Y` takes the basis vector of `X` to that of `Y`. -/
lemma homogeneousEval_mk_farMorph (hX : X.IsMinuscule) (hw : P.weight = 0)
    (Y : {Y // X.IsFarReachable Y}) :
    homogeneousEval θ hX hw (Submodule.Quotient.mk (farMorph θ Y.1 X)) =
      Pi.single (M := fun _ => S) (⟨Y.1, Y.2⟩ : {Y | X.IsFarReachable Y}) 1 := by
  refine (homogeneousRep_farMorph θ (hX.isHomogeneousClass (.inl hw)) Y.2 (.refl X) Y.2.symm
    _).trans ?_
  rw [Pi.single_eq_same]

/-- **The canonical morphisms are linearly independent.** Let `X` be a minuscule state of weight
zero. The canonical morphisms from `X` to the states of its far class are linearly independent
modulo the two-sided ideal `A f A`. This holds for all parameters. -/
theorem linearIndependent_mk_farMorph (hX : X.IsMinuscule) (hw : P.weight = 0) :
    LinearIndependent S fun Y : {Y // X.IsFarReachable Y} =>
      (Submodule.Quotient.mk (farMorph θ Y.1 X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) := by
  refine .of_comp (homogeneousEval θ hX hw) ?_
  rw [show _ ∘ _ = _ from funext (homogeneousEval_mk_farMorph θ hX hw)]
  exact Pi.linearIndependent_single_one {Y | X.IsFarReachable Y} S

variable {θ}

/-- The canonical morphisms from `X` span `A e_X` modulo `A f A`, if the parameters are units. -/
lemma exists_mul_idemMorph_sub_mem_span_violatedIdem (hX : X.IsMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (a : KLRWAlg θ P) :
    ∃ v ∈ Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} => farMorph θ Y.1 X),
      a * idemMorph θ X - v ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  obtain ⟨u, hu, h⟩ := hX.exists_sub_mem_span_violatedIdem hr ht hu (KLRWAlg.flip θ a).unop
  refine ⟨_, KLRW.unop_flip_mem_span_farMorph θ hu, ?_⟩
  simpa only [map_sub, MulOpposite.unop_sub, unop_flip_mul, KLRWAlg.unop_flip_unop_flip,
    KLRWAlg.flip_idemMorph, MulOpposite.unop_op] using unop_flip_mem_span_violatedIdem h

omit [DecidableRel Γ.Adj] in
/-- The class of the canonical morphism from `X` to `Y` lies in `A e_X / A f A e_X`. -/
lemma _root_.KLRW.mk_farMorph_mem_span_mk_idemMorph (Y : KLRWObject P) :
    (Submodule.Quotient.mk (farMorph θ Y X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) ∈
      Submodule.span (KLRWAlg θ P) {Submodule.Quotient.mk (idemMorph θ X)} :=
  mk_mem_span_mk_of_mul_eq _ (mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ Y X))

@[deprecated (since := "2026-12-28")]
alias mk_farMorph_mem_span_mk_idemMorph := KLRW.mk_farMorph_mem_span_mk_idemMorph

/-- **The canonical morphisms span.** Let `X` be a minuscule state and let the parameters be
units. The canonical morphisms from `X` to the states of its far class span the left module
`A e_X / A f A e_X` over the ring of coefficients. -/
theorem span_mk_farMorph (hX : X.IsMinuscule) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} =>
      (Submodule.Quotient.mk (farMorph θ Y.1 X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)) =
      (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}).restrictScalars S := by
  refine span_range_mk_eq_restrictScalars_span_mk _
    (fun Y => mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ Y.1 X)) fun a => ?_
  obtain ⟨v, hv, h⟩ := hX.exists_mul_idemMorph_sub_mem_span_violatedIdem hr ht hu a
  exact Submodule.mem_sup.2 ⟨v, hv, _, TwoSidedIdeal.mem_asIdeal.2 h, add_sub_cancel _ _⟩

/-- **A basis of `A e_X / A f A e_X`.** Let `X` be a minuscule state of weight zero and let the
parameters be units. The canonical morphisms from `X` to the states of its far class are a basis
of the left module `A e_X / A f A e_X` over the ring of coefficients. -/
noncomputable def farMorphBasis (hX : X.IsMinuscule) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hw : P.weight = 0) :
    Module.Basis {Y // X.IsFarReachable Y} S
      (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}) :=
  (Module.Basis.span (hX.linearIndependent_mk_farMorph θ hw)).map
    (LinearEquiv.ofEq _ _ (hX.span_mk_farMorph hr ht hu))

/-- The members of the basis `farMorphBasis` are the classes of the canonical morphisms. -/
theorem coe_farMorphBasis_apply (hX : X.IsMinuscule) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (hw : P.weight = 0)
    (Y : {Y // X.IsFarReachable Y}) :
    ((hX.farMorphBasis hr ht hu hw Y :
        Submodule.span (KLRWAlg θ P)
          {(Submodule.Quotient.mk (idemMorph θ X) :
            KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) =
      Submodule.Quotient.mk (farMorph θ Y.1 X) :=
  congrArg Subtype.val (Module.Basis.span_apply (hX.linearIndependent_mk_farMorph θ hw) Y)

/-- **The rank of `A e_X / A f A e_X`.** Let `X` be a minuscule state of weight zero and let the
parameters be units. The rank of the left module `A e_X / A f A e_X` over the ring of
coefficients is the number of states of the far class of `X`. -/
theorem finrank_span_mk_idemMorph [Nontrivial S] (hX : X.IsMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hw : P.weight = 0) :
    Module.finrank S
      (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}) =
      Nat.card {Y // X.IsFarReachable Y} :=
  Module.finrank_eq_nat_card_basis (hX.farMorphBasis hr ht hu hw)

end IsMinuscule

end KLRWObject

end KLRW
