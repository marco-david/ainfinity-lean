/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.HomogeneousRep
public import KLRW.Minuscule.Presentation

/-! # The rank of the cup module of a minuscule state

Let `X` be a minuscule state of a structure of weight zero. The left module
`A e_X / A f A e_X` is free over the ring of coefficients, and the canonical morphisms from `X`
to the states of its far class are a basis. So its rank is the number of states of the far class.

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

* `KLRW.KLRWObject.sum_pairing`: the pairings of all strands of a state add up to the pairing
  with the weight of the structure.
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

/-- The pairing of a strand is the label of its red strand minus the pairing with its content. -/
lemma pairing_eq_sum_sub_sum (d : StrandData V numRed) (j : V) :
    d.pairing P j = ∑ m, (if d = .red m then ((P.redStrands m j : ℕ) : ℤ) else 0) -
      ∑ i, Γ.cartanMatrix j i * (d.content Γ i : ℤ) := by
  cases d with
  | black i =>
    simp [StrandData.pairing, simpleRoot, BasisSpan.single_apply, Γ.isSymm_cartanMatrix.apply i j]
  | red m => simp

omit [DecidableRel Γ.Adj] in
/-- A sum over the strands of a function supported on the red strand `m` has one term. -/
lemma sum_ite_strandSeq_eq_red (M : KLRWObject P) (m : Fin numRed) (a : ℤ) :
    ∑ q, (if M.strandSeq q = .red m then a else 0) = a := by
  obtain ⟨p, hp⟩ := M.red_mem m
  rw [Finset.sum_eq_single p (fun q _ hq => ite_eq_right fun h =>
    hq (M.eq_of_strandSeq_eq_red h hp)) (by simp), ite_eq_left hp]

omit [DecidableRel Γ.Adj] in
/-- The coefficients of the contents of the strands add up to those of the content of the
structure. -/
lemma sum_content_apply (M : KLRWObject P) (i : V) :
    ∑ q, ((M.strandSeq q).content Γ i : ℤ) = P.blackStrands i := by
  rw [← M.content_eq, content, BasisSpan.sum_apply, Nat.cast_sum]

/-- The pairings of all strands of a state add up to the pairing with the weight of the
structure. -/
theorem sum_pairing (M : KLRWObject P) (j : V) :
    ∑ q, (M.strandSeq q).pairing P j = P.weight j := by
  simp only [pairing_eq_sum_sub_sum, Finset.sum_sub_distrib]
  rw [KLRWStructure.weight, weightOf_apply]
  refine congrArg₂ _ (Finset.sum_comm.trans ?_) (Finset.sum_comm.trans ?_)
  · simp only [sum_ite_strandSeq_eq_red]
  · simp only [← Finset.mul_sum, sum_content_apply]
    rfl

/-- If the right strand of the crossing `k` is the last strand, the pairings at this strand and
of this strand add up to the pairing with the weight of the structure. -/
lemma pairingBefore_adjRight_add_pairing (M : KLRWObject P) {k : Fin (P.numStrands - 1)}
    (hk : k.val + 2 = P.numStrands) (j : V) :
    M.pairingBefore (adjRight k) j + (M.strandSeq (adjRight k)).pairing P j = P.weight j := by
  have huniv : Finset.univ = insert (adjRight k) (Finset.Iio (adjRight k)) := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff,
      val_adjRight, true_iff]
    omega
  rw [← M.sum_pairing, huniv, Finset.sum_insert (by simp), add_comm, pairingBefore]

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

/-- The last strand of a minuscule state of weight zero is red: after a black last strand with
label `i`, the pairing with the coroot of `i` would be `-1`. -/
lemma not_isRightViolated_of_weight_eq_zero (hX : X.IsMinuscule) (hw : P.weight = 0) :
    ¬ IsRightViolated X := by
  refine not_isRightViolated_iff.2 fun p hp => ?_
  rcases Nat.eq_zero_or_pos p.val with h0 | h0
  · exact hX.color_eq_red_of_val_eq_zero p h0
  obtain ⟨k, rfl⟩ := exists_adjRight_eq h0
  rcases hi : X.strandSeq (adjRight k) with i | m
  · have h := X.pairingBefore_adjRight_add_pairing hp i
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
lemma redStrands_eq_one_of_red_black (hX : X.IsMinuscule) {k : Fin (P.numStrands - 1)} {i : V}
    {m : Fin numRed} (h : X.AtCross k (.red m) (.black i)) : P.redStrands m i = 1 := by
  have hfirst := hX.val_eq_zero_or_of_color_eq_red (adjLeft k) (by rw [h.1]; rfl)
  rw [val_adjLeft] at hfirst
  have hpair := hX.pairingBefore_eq_one _ i h.2
  rw [X.pairingBefore_adjRight_of_val_eq_zero (by omega), h.1, StrandData.pairing_red] at hpair
  exact_mod_cast hpair

/-- A minuscule state has no neighbouring black strands labeled `i`, `j`, `i` with `i` and `j`
adjacent. -/
lemma not_braidAdjacent (hX : X.IsMinuscule) (k : Fin (P.numStrands - 2)) (i j : V) :
    ¬ X.BraidAdjacent k i j := by
  rintro ⟨hadj, h₁, h₂, h₃⟩
  have hL := X.pairingBefore_adjRight (braidCrossLeft k) i
  have hR := X.pairingBefore_adjRight (braidCrossRight k) i
  rw [adjRight_braidCrossLeft, adjLeft_braidCrossLeft,
    hX.pairingBefore_eq_one _ i h₁, h₁, StrandData.pairing_black_self] at hL
  rw [adjRight_braidCrossRight, adjLeft_braidCrossRight, hX.pairingBefore_eq_one _ i h₃, h₂,
    StrandData.pairing_black_of_adj hadj.symm, hL] at hR
  exact absurd hR (by decide)

/-- A minuscule state has no red strand between two black strands. -/
lemma not_braidRed (hX : X.IsMinuscule) (k : Fin (P.numStrands - 2)) (m : Fin numRed) (i : V) :
    ¬ X.BraidRed k m i := by
  intro h
  have hmid := hX.val_eq_zero_or_of_color_eq_red (braidMid k) (by rw [h.2.1]; rfl)
  rw [val_braidMid] at hmid
  omega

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
    ((IsFarReachable.isMinuscule hM hX).redStrands_eq_one_of_red_black h).symm ▸ one_pos
  redStrands_pos_of_black_red hM h :=
    ((IsFarReachable.isMinuscule hM hX).redStrands_eq_one_of_black_red hP h).symm ▸ one_pos

variable (θ : KLRWParams S Γ)

/-- The value of the homogeneous representation of the far class of `X` at the basis vector of
`X`, as a linear map on `A / A f A`. -/
noncomputable def homogeneousEval (hX : X.IsMinuscule) (hw : P.weight = 0) :
    (KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) →ₗ[S]
      ({Y | X.IsFarReachable Y} → S) :=
  (((TwoSidedIdeal.span {violatedIdem θ P}).asIdeal.restrictScalars S).liftQ
    ((LinearMap.applyₗ (Pi.single ⟨X, .refl X⟩ 1)).comp
      (homogeneousRep θ (hX.isHomogeneousClass (.inl hw))).toLinearMap)
    fun a ha => by
      have h := homogeneousRep_eq_zero_of_mem_span_violatedIdem θ (hX.isHomogeneousClass (.inl hw))
        (fun M hM => (IsFarReachable.isMinuscule hM hX).not_isViolated
          ((IsFarReachable.isMinuscule hM hX).not_isRightViolated_of_weight_eq_zero hw))
        (TwoSidedIdeal.mem_asIdeal.1 ha)
      simp [h]).comp
    (Submodule.Quotient.restrictScalarsEquiv S _).symm.toLinearMap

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

omit [DecidableRel Γ.Adj] in
/-- The reflection of the canonical morphism from `Y` to `X` is the canonical morphism from `X`
to `Y`. -/
lemma unop_flip_farMorph {Y : KLRWObject P} (h : X.IsFarReachable Y) :
    (KLRWAlg.flip θ (farMorph θ X Y)).unop = farMorph θ Y X := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [farMorph_eq_wordMorph θ hw rfl, KLRWAlg.flip_wordMorph, MulOpposite.unop_op,
    ← List.map_reverse, farMorph_eq_wordMorph θ hw.reverse hw.strandGenSeqEnd_reverse]

omit [DecidableRel Γ.Adj] in
/-- The reflection takes the span of the canonical morphisms to `X` to the span of the canonical
morphisms from `X`. -/
lemma unop_flip_mem_span_farMorph {u : KLRWAlg θ P}
    (hu : u ∈ Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} => farMorph θ X Y.1)) :
    (KLRWAlg.flip θ u).unop ∈
      Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} => farMorph θ Y.1 X) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, rfl⟩ := hx
    exact Submodule.subset_span ⟨Y, (unop_flip_farMorph θ Y.2).symm⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

variable {θ}

/-- The canonical morphisms from `X` span `A e_X` modulo `A f A`. -/
lemma exists_mul_idemMorph_sub_mem_span_violatedIdem (hX : X.IsMinuscule)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (a : KLRWAlg θ P) :
    ∃ v ∈ Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} => farMorph θ Y.1 X),
      a * idemMorph θ X - v ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  obtain ⟨u, hu, h⟩ := hX.exists_sub_mem_span_violatedIdem hr ht hu (KLRWAlg.flip θ a).unop
  refine ⟨_, unop_flip_mem_span_farMorph θ hu, ?_⟩
  simpa only [map_sub, MulOpposite.unop_sub, unop_flip_mul, KLRWAlg.unop_flip_unop_flip,
    KLRWAlg.flip_idemMorph, MulOpposite.unop_op] using unop_flip_mem_span_violatedIdem h

omit [DecidableRel Γ.Adj] in
/-- The class of the canonical morphism from `X` to `Y` lies in `A e_X / A f A e_X`. -/
lemma mk_farMorph_mem_span_mk_idemMorph (Y : KLRWObject P) :
    (Submodule.Quotient.mk (farMorph θ Y X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal) ∈
      Submodule.span (KLRWAlg θ P) {Submodule.Quotient.mk (idemMorph θ X)} := by
  refine Submodule.mem_span_singleton.2 ⟨farMorph θ Y X, ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul,
    mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ Y X)]

/-- **The canonical morphisms span.** Let `X` be a minuscule state. The canonical morphisms from
`X` to the states of its far class span the left module `A e_X / A f A e_X` over the ring of
coefficients. -/
theorem span_mk_farMorph (hX : X.IsMinuscule) (hr : ∀ i, IsUnit (θ.r i))
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) :
    Submodule.span S (Set.range fun Y : {Y // X.IsFarReachable Y} =>
      (Submodule.Quotient.mk (farMorph θ Y.1 X) :
        KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)) =
      (Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)}).restrictScalars S := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨Y, rfl⟩
    exact mk_farMorph_mem_span_mk_idemMorph Y.1
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨v, hv, h⟩ := hX.exists_mul_idemMorph_sub_mem_span_violatedIdem hr ht hu a
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul,
    (Submodule.Quotient.eq _).2 (TwoSidedIdeal.mem_asIdeal.2 h)]
  have hmap := Submodule.mem_map_of_mem (f := (Submodule.mkQ
    (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal).restrictScalars S) hv
  rwa [Submodule.map_span, ← Set.range_comp] at hmap

/-- **A basis of `A e_X / A f A e_X`.** Let `X` be a minuscule state of weight zero. The left
module `A e_X / A f A e_X` is free over the ring of coefficients, with the canonical morphisms
from `X` to the states of its far class as a basis. -/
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

/-- **The rank of `A e_X / A f A e_X`.** Let `X` be a minuscule state of weight zero. The rank
of the left module `A e_X / A f A e_X` over the ring of coefficients is the number of states of
the far class of `X`. -/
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
