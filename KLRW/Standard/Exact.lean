/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.TriangularKernel
public import KLRW.Standard.Complex

/-! # The complex of standard modules is exact

Let `P` have two red strands and weight zero. This file proves that the complex of standard modules
(`KLRW.standardDifferential`) with its augmentation to the cup modules (`KLRW.totalAugmentation`) is
exact: an element that both maps kill is in the image of the differential.

## Main definitions

* `KLRW.labelDifferential θ hw ht hu l`: the part of the differential, without signs, in which a
  strand with the label `l` moves.

## Main statements

* `KLRW.labelDifferential_totalBasis_eq`: the part of the label of the last strand of `Z` maps
  basis elements at `Z` to basis elements at `Z`.
* `KLRW.eq_zero_of_totalAugmentation_eq_zero`: the augmentation is injective at a state with a red
  last strand.
* `KLRW.exists_standardDifferential_eq`: the differential is exact at a state with a black last
  strand.
* `KLRW.ker_inf_ker_le_range_standardDifferential`: exactness.
* `KLRW.standardComplex_exact`: the main theorem, with all four properties of the complex.

## Proof

The idempotents of the states `Z` reduce the statement to elements that are combinations of basis
elements at one state `Z`. If the last strand of `Z` is red, there is at most one basis element at
`Z`, and the augmentation maps it to a far morphism, which is not a torsion element. If the last
strand of `Z` is black with the label `c`, the basis elements at `Z` are of two types, by the
pairing `-1` or `1` of the last block with the simple coroot of `c`. The part of the differential of
the label `c` is a bijection from the first type to the second type, and the other parts preserve
the span of the first type. So the differential is triangular, and
`Module.Basis.exists_mem_span_apply_eq_of_bijOn` applies.
-/

@[expose] public section

namespace KLRW

open KLRWObject

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## The indices of the basis -/

section Index

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}

/-- An element of the basis of the complex is determined by its cut `(Z, σ)`: the source of `σ`
determines the far class. -/
lemma BlockRep.sigma_ext {k k' : Σ i : BlockRep P, i.1.standardIndexSet}
    (h : k.2.1 = k'.2.1) : k = k' := by
  obtain ⟨i, c, hc⟩ := k
  obtain ⟨i', c', hc'⟩ := k'
  obtain rfl : c = c' := h
  obtain rfl := BlockRep.eq_of_isFarReachable (hc.2.symm.trans hc'.2)
  rfl

/-- A cut for a state `Y` whose blocks are minuscule words is a cut for the index of `Y`. -/
lemma KLRWObject.IsBlockMinuscule.exists_sigma_blockRep {Y : KLRWObject P}
    (hY : Y.IsBlockMinuscule) {c : KLRWObject P × Equiv.Perm (Fin P.numStrands)}
    (hc : c ∈ Y.standardIndexSet) :
    ∃ k : Σ i : BlockRep P, i.1.standardIndexSet, Y.IsFarReachable k.1.1 ∧ k.2.1 = c := by
  obtain ⟨i, hi, -⟩ := hY.existsUnique_blockRep
  exact ⟨⟨i, c, hi.standardIndexSet_eq ▸ hc⟩, hi.symm, rfl⟩

variable (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

/-- The components of the elements of the basis of the complex. -/
lemma coe_totalBasis_blockRep (k : Σ i : BlockRep P, i.1.standardIndexSet) (j : BlockRep P) :
    (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k j :
        KLRWAlg θ P ⧸ standardIdeal θ j.1) =
      if k.1 = j then Submodule.Quotient.mk (standardMorph θ j.1 k.2.1) else 0 := by
  rw [totalBasis_apply]
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same, k.1.2.2.isStandard.coe_standardBasis_apply]
  · rw [Pi.single_eq_of_ne' h, Submodule.coe_zero]

/-- An element of the span of the basis elements at `Z` is a combination of those basis elements
in the summands where it has a component that is not zero. -/
lemma mem_span_totalBasis_of_apply_ne_zero {Z : KLRWObject P} {p : BlockRep P → Prop}
    {x : (i : BlockRep P) → standardModule θ i.1}
    (hx : x ∈ Submodule.span S
      (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu '' {k | k.2.1.1 = Z}))
    (hp : ∀ j, x j ≠ 0 → p j) :
    x ∈ Submodule.span S (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu ''
      {k | k.2.1.1 = Z ∧ p k.1}) := by
  rw [Module.Basis.mem_span_image] at hx ⊢
  refine fun k hk => ⟨hx hk, hp _ fun h0 => Finsupp.mem_support_iff.1 hk ?_⟩
  exact (Pi.basis_repr _ x k).trans (by rw [h0, LinearEquiv.map_zero, Finsupp.zero_apply])

end Index

variable {P : KLRWStructure Γ 2} {Z : KLRWObject P} {ℓ : Fin P.numStrands} {c l : V}

/-! ## A red last strand -/

section RedLast

variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

/-- The augmentation of the basis element at a state `Z` with a red last strand is a far morphism,
and it is not a torsion element. -/
lemma eq_zero_of_totalAugmentation_smul_totalBasis_eq_zero (hw : P.weight = 0)
    (hℓ : ℓ.val + 1 = P.numStrands) {k : Σ i : BlockRep P, i.1.standardIndexSet}
    (hk : (k.2.1.1.strandSeq ℓ).color = .red) {s : S}
    (h : totalAugmentation hr ht hu
      (s • totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) = 0) : s = 0 := by
  obtain ⟨i, ⟨Z, σ⟩, hc⟩ := k
  have hfar := isFarReachable_of_mem_standardIndexSet_of_color_eq_red hℓ i.2.2.1 hk hc
  obtain rfl := eq_one_of_mem_standardIndexSet_of_color_eq_red hℓ i.2.2.1 hk hc
  have hmin := i.2.2.isMinuscule_of_color_last_eq_red le_rfl hℓ
    (color_last_eq_red_of_mem_standardIndexSet hℓ hk hc)
  refine (hmin.linearIndependent_mk_farMorph (θ := θ) hw).smul_left_injective
    ⟨Z, hfar.symm⟩ ?_
  have hi := congrArg Subtype.val (congrFun h i)
  rw [LinearMap.map_smul_of_tower, Pi.smul_apply, Submodule.coe_smul_of_tower,
    coe_totalAugmentation hr ht hu ((coe_totalBasis_blockRep ht hu _ i).trans (ite_eq_left rfl)),
    standardMorph_mk_one] at hi
  exact hi.trans (zero_smul S _).symm

/-- **Exactness at a state with a red last strand**: the augmentation is injective on the
combinations of the basis elements at `Z`. -/
theorem eq_zero_of_totalAugmentation_eq_zero (hw : P.weight = 0) (hℓ : ℓ.val + 1 = P.numStrands)
    (hZ : (Z.strandSeq ℓ).color = .red) {y : (i : BlockRep P) → standardModule θ i.1}
    (hy : y ∈ Submodule.span S
      (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu '' {k | k.2.1.1 = Z}))
    (h : totalAugmentation hr ht hu y = 0) : y = 0 := by
  have hsub : {k : Σ i : BlockRep P, i.1.standardIndexSet | k.2.1.1 = Z}.Subsingleton := by
    rintro ⟨i, ⟨_, σ⟩, hc⟩ rfl ⟨i', ⟨_, σ'⟩, hc'⟩ rfl
    refine BlockRep.sigma_ext (Prod.ext rfl ?_)
    exact (eq_one_of_mem_standardIndexSet_of_color_eq_red hℓ i.2.2.1 hZ hc).trans
      (eq_one_of_mem_standardIndexSet_of_color_eq_red hℓ i'.2.2.1 hZ hc').symm
  obtain h0 | ⟨k, hk⟩ := hsub.eq_empty_or_singleton
  · simpa [h0] using hy
  rw [hk, Set.image_singleton] at hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hkZ : k.2.1.1 = Z := (Set.ext_iff.1 hk k).2 rfl
  rw [eq_zero_of_totalAugmentation_smul_totalBasis_eq_zero hr ht hu hw hℓ (hkZ ▸ hZ) h, zero_smul]

end RedLast

/-! ## The parts of the differential -/

section Label

/-- The part of the differential of the label `l`, without signs: a strand with the label `l`
moves out of the last block. Its component from the standard module of `Y` to the standard module of
`Y₂` sends the class of `x` to the class of `x * moveTerm θ Y l Y₂`. -/
noncomputable def labelDifferential (θ : KLRWParams S Γ) (hw : P.weight = 0)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i)) (l : V) :
    ((i : BlockRep P) → standardModule θ i.1) →ₗ[KLRWAlg θ P]
      (i : BlockRep P) → standardModule θ i.1 :=
  totalMap (Y := fun i : BlockRep P => i.1) (m := fun i j => moveTerm θ i.1 l j.1)
    (fun i j => moveTerm_mem_klrwHom θ i.1 l j.1)
    fun i j _ hx => mul_moveTerm_mem_standardIdeal i.2.2 hw ht hu l j.1 hx

variable (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
variable {k k' : Σ i : BlockRep P, i.1.standardIndexSet} {a q : Fin P.numStrands}

/-- The components of the part of a label on the basis. -/
lemma coe_labelDifferential_totalBasis (k : Σ i : BlockRep P, i.1.standardIndexSet)
    (j : BlockRep P) :
    (labelDifferential θ hw ht hu l
        (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) j :
        KLRWAlg θ P ⧸ standardIdeal θ j.1) =
      Submodule.Quotient.mk (standardMorph θ k.1.1 k.2.1 * moveTerm θ k.1.1 l j.1) :=
  coe_totalMap_totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu _ _ k.1 k.2 j

/-- On a basis element, the differential is the signed sum of its parts. -/
lemma standardDifferential_totalBasis [LinearOrder V]
    (k : Σ i : BlockRep P, i.1.standardIndexSet) :
    standardDifferential θ hw ht hu
        (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) =
      ∑ l, k.1.1.moveSign l • labelDifferential θ hw ht hu l
        (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) := by
  refine funext fun j => Subtype.ext ?_
  rw [coe_standardDifferential_totalBasis, Finset.sum_apply, Submodule.coe_sum, moveElt,
    Finset.mul_sum]
  refine (map_sum (Submodule.mkQ _) _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [Pi.smul_apply, Submodule.coe_smul_of_tower, coe_labelDifferential_totalBasis,
    mul_smul_comm, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]

/-- The parts of the differential preserve the span of the basis elements at `Z`. -/
lemma labelDifferential_totalBasis_mem_span (k : Σ i : BlockRep P, i.1.standardIndexSet) :
    labelDifferential θ hw ht hu l
        (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) ∈
      Submodule.span S (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu ''
        {k' | k'.2.1.1 = k.2.1.1}) := by
  rw [mem_span_totalBasis_iff, ← map_smul, idemMorph_smul_totalBasis, ite_eq_left rfl]

/-- **The part of the label of the last strand on the basis.** Let `q` be the free position with the
label `l` in the index `k.1`. If the moving strand sends the morphism of the cut `k.2` to the
morphism of the cut `k'.2`, for the state `k.1.pullLeft a q` in the far class of `k'.1`, then the
part of the label `l` sends the basis element `k` to the basis element `k'`. -/
theorem labelDifferential_totalBasis_eq (ha : k.1.1.IsLastRed a) (haq : a < q)
    (hq : k.1.1.IsRightFree l q) (hk' : (k.1.1.pullLeft a q).IsFarReachable k'.1.1)
    (h : standardMorph θ k.1.1 k.2.1 * pushRightMorph θ k.1.1 a q =
      standardMorph θ (k.1.1.pullLeft a q) k'.2.1) :
    labelDifferential θ hw ht hu l
        (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) =
      totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k' := by
  refine funext fun j => Subtype.ext ?_
  rw [coe_labelDifferential_totalBasis, coe_totalBasis_blockRep, moveTerm_eq θ ha haq hq,
    ← mul_assoc, h]
  split_ifs with hj
  · subst hj
    rw [standardMorph_mul_farMorph hk' (k'.2.2.2.trans hk'.symm)]
  · rw [farMorph_of_not_isFarReachable θ fun hfar =>
      hj (BlockRep.eq_of_isFarReachable (hk'.symm.trans hfar)), mul_zero,
      Submodule.Quotient.mk_zero]

/-- A component of the part of a label on a basis element that is not zero comes from a move. -/
lemma exists_isFarReachable_of_labelDifferential_apply_ne_zero {j : BlockRep P}
    (h : labelDifferential θ hw ht hu l
      (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) j ≠ 0) :
    ∃ a q, k.1.1.IsLastRed a ∧ a < q ∧ k.1.1.IsRightFree l q ∧
      (k.1.1.pullLeft a q).IsFarReachable j.1 := by
  have h0 : moveTerm θ k.1.1 l j.1 ≠ 0 := fun h0 => h <| Subtype.ext <| by
    rw [coe_labelDifferential_totalBasis, h0, mul_zero, Submodule.Quotient.mk_zero,
      Submodule.coe_zero]
  by_contra! hne
  refine h0 (by_contra fun _ => h0 (moveTerm_eq_zero θ (fun a q ha haq hq => ?_) j.1))
  exact h0 (moveTerm_eq_zero_of_not_isFarReachable θ ha haq hq (hne a q ha haq hq))

/-- **The parts of the other labels.** Let the last strand of `Z` be black with the label `c`. For
a label `l ≠ c`, the part of `l` maps a basis element at `Z` of pairing `-1` to a combination of
basis elements at `Z` of pairing `-1`. -/
theorem labelDifferential_totalBasis_mem_span_of_ne (hℓ : ℓ.val + 1 = P.numStrands)
    (hc : Z.strandSeq ℓ = .black c) (hlc : l ≠ c) (hk : k.2.1.1 = Z)
    (h2 : k.1.1.blockPairing 2 c = -1) :
    labelDifferential θ hw ht hu l
        (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) ∈
      Submodule.span S (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu ''
        {k' | k'.2.1.1 = Z ∧ k'.1.1.blockPairing 2 c = -1}) := by
  have h := labelDifferential_totalBasis_mem_span (l := l) hw ht hu k
  rw [hk] at h
  refine Submodule.span_mono (Set.image_mono ?_) (mem_span_totalBasis_of_apply_ne_zero ht hu h
    fun j => exists_isFarReachable_of_labelDifferential_apply_ne_zero hw ht hu)
  rintro ⟨j, ⟨_, σ⟩, hσ⟩ ⟨rfl, a, q, ha, haq, hq, hj⟩
  exact ⟨rfl, k.1.2.2.blockPairing_two_eq_neg_one_of_pullLeft hℓ hw ha.1 ha.2 hc h2 hq haq hlc
    hj hσ⟩

end Label

/-! ## A black last strand -/

section BlackLast

variable [LinearOrder V]

omit [DecidableRel Γ.Adj] in
/-- The sign of a label acts on a module over the ring of coefficients as a unit. -/
lemma KLRWObject.exists_units_smul_eq_moveSign_smul (S : Type*) [CommRing S] (M : Type*)
    [AddCommGroup M] [Module S M] {numRed : ℕ} {P : KLRWStructure Γ numRed} (Y : KLRWObject P)
    (i : V) : ∃ u : Sˣ, ∀ x : M, u • x = Y.moveSign i • x := by
  obtain ⟨v, hv⟩ : IsUnit (Y.moveSign i) := isUnit_one.neg.pow _
  refine ⟨Units.map (Int.castRingHom S : ℤ →* S) v, fun x => ?_⟩
  rw [← hv, Units.smul_def]
  exact Int.cast_smul_eq_zsmul S _ x

variable (hw : P.weight = 0) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

/-- **The differential is triangular.** Let the last strand of `Z` be black with the label `c`, and
let `k` be a basis element at `Z` of pairing `-1`, with the cut `(Z, σ)`. There is a basis element
`k'` at `Z` of pairing `1`, with the cut `(Z, cyclePerm a ℓ * σ)`, such that the differential of the
basis element `k` is a unit multiple of the basis element `k'` up to basis elements at `Z` of
pairing `-1`. -/
theorem exists_standardDifferential_totalBasis_sub_mem_span (hℓ : ℓ.val + 1 = P.numStrands)
    (hc : Z.strandSeq ℓ = .black c) {k : Σ i : BlockRep P, i.1.standardIndexSet}
    (hk : k.2.1.1 = Z ∧ k.1.1.blockPairing 2 c = -1) :
    ∃ (k' : Σ i : BlockRep P, i.1.standardIndexSet) (u : Sˣ),
      (k'.2.1.1 = Z ∧ k'.1.1.blockPairing 2 c = 1) ∧
      (∃ a, k.1.1.IsLastRed a ∧ k'.2.1 = (Z, cyclePerm a.val ℓ.val * k.2.1.2)) ∧
      standardDifferential θ hw ht hu
          (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k) -
        u • totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu k' ∈
      Submodule.span S (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu ''
        {k | k.2.1.1 = Z ∧ k.1.1.blockPairing 2 c = -1}) := by
  obtain ⟨rfl, h2⟩ := hk
  obtain ⟨a, ha⟩ := k.1.1.exists_isLastRed two_pos
  obtain ⟨q, haq, hq, hmin, hone, hcut, hmul⟩ :=
    exists_isRightFree_and_standardMorph_mul_pushRightMorph θ k.1.2.2 hℓ hw ha.1 ha.2 hc h2 k.2.2
  obtain ⟨k', hk', hcut'⟩ := hmin.exists_sigma_blockRep hcut
  obtain ⟨u, hu'⟩ := k.1.1.exists_units_smul_eq_moveSign_smul S
    ((i : BlockRep P) → standardModule θ i.1) c
  refine ⟨k', u, ⟨by rw [hcut'], by rw [← hk'.blockPairing_eq, hone]⟩, ⟨a, ha, hcut'⟩, ?_⟩
  rw [standardDifferential_totalBasis, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    labelDifferential_totalBasis_eq hw ht hu ha haq hq hk' (hcut' ▸ hmul), hu',
    add_sub_cancel_left]
  exact sum_mem fun l hl => zsmul_mem (labelDifferential_totalBasis_mem_span_of_ne hw ht hu hℓ hc
    (Finset.ne_of_mem_erase hl) rfl h2) _

omit [LinearOrder V] in
/-- **The bijection of the cuts.** Let the last strand of `Z` be black with the label `c`. A map `e`
that sends a basis element at `Z` of pairing `-1`, with the cut `(Z, σ)`, to a basis element of
pairing `1` with the cut `(Z, cyclePerm a ℓ * σ)`, where `a` is the position of the last red strand,
is a bijection between the two types. -/
theorem bijOn_of_forall_eq_cyclePerm_mul (hw : P.weight = 0) (hℓ : ℓ.val + 1 = P.numStrands)
    (hc : Z.strandSeq ℓ = .black c)
    {e : (Σ i : BlockRep P, i.1.standardIndexSet) → Σ i : BlockRep P, i.1.standardIndexSet}
    (he : ∀ k, k.2.1.1 = Z ∧ k.1.1.blockPairing 2 c = -1 →
      ((e k).2.1.1 = Z ∧ (e k).1.1.blockPairing 2 c = 1) ∧
      ∃ a, k.1.1.IsLastRed a ∧ (e k).2.1 = (Z, cyclePerm a.val ℓ.val * k.2.1.2)) :
    Set.BijOn e {k | k.2.1.1 = Z ∧ k.1.1.blockPairing 2 c = -1}
      {k | k.2.1.1 = Z ∧ k.1.1.blockPairing 2 c = 1} := by
  refine ⟨fun k hk => (he k hk).1, fun k hk k₁ hk₁ h => ?_, fun k' hk' => ?_⟩
  · obtain ⟨-, a, -, ha⟩ := he k hk
    obtain ⟨-, a₁, -, ha₁⟩ := he k₁ hk₁
    obtain ⟨i, ⟨_, σ⟩, hσ⟩ := k
    obtain ⟨i₁, ⟨_, σ₁⟩, hσ₁⟩ := k₁
    obtain ⟨⟨rfl, h2⟩, rfl, h2₁⟩ := And.intro hk hk₁
    have heq := congrArg Prod.snd (ha.symm.trans ((congrArg (fun k => k.2.1) h).trans ha₁))
    exact BlockRep.sigma_ext (Prod.ext rfl
      (i.2.2.eq_and_isFarReachable_of_cyclePerm_mul_eq i₁.2.2 hℓ hw hc h2 h2₁ hσ hσ₁ heq).2.1)
  · obtain ⟨j, ⟨_, π⟩, hπ⟩ := k'
    obtain ⟨rfl, h2⟩ := hk'
    obtain ⟨a, ha⟩ := j.1.exists_isLastRed two_pos
    obtain ⟨U, σ, -, -, hmin, hU2, hred, hblack, -, -, hcut, -, -, -, -, heq⟩ :=
      j.2.2.exists_cut_of_blockPairing_two_eq_one hℓ hw ha.1 ha.2 hc h2 hπ
    obtain ⟨k, hk, hkc⟩ := hmin.exists_sigma_blockRep hcut
    have hkL := And.intro (congrArg Prod.fst hkc) (hk.blockPairing_eq ▸ hU2)
    obtain ⟨-, a', ha', hek⟩ := he k hkL
    refine ⟨k, hkL, BlockRep.sigma_ext (hek.trans (Prod.ext rfl ?_))⟩
    rw [ha'.eq (hk.symm.isLastRed ⟨hred, hblack⟩), hkc]
    exact heq.symm

omit [LinearOrder V] in
/-- The basis elements at a state `Z` whose last strand is black with the label `c` are of the two
types of pairing `-1` and `1`. -/
lemma setOf_eq_union_of_strandSeq_last_eq_black (hw : P.weight = 0)
    (hℓ : ℓ.val + 1 = P.numStrands) (hc : Z.strandSeq ℓ = .black c) :
    {k : Σ i : BlockRep P, i.1.standardIndexSet | k.2.1.1 = Z} =
      {k | k.2.1.1 = Z ∧ k.1.1.blockPairing 2 c = -1} ∪
        {k | k.2.1.1 = Z ∧ k.1.1.blockPairing 2 c = 1} := by
  refine Set.Subset.antisymm ?_ (Set.union_subset (fun _ h => h.1) fun _ h => h.1)
  rintro ⟨i, ⟨_, σ⟩, hσ⟩ rfl
  obtain ⟨a, ha⟩ := i.1.exists_isLastRed two_pos
  exact (i.2.2.blockPairing_two_of_mem_standardIndexSet hℓ hw ha.1 ha.2 hc hσ).imp
    (fun h => ⟨rfl, h.1⟩) fun h => ⟨rfl, h.1⟩

/-- **Exactness at a state with a black last strand**: a combination of basis elements at `Z` that
the differential kills is in the image of the differential. -/
theorem exists_standardDifferential_eq (hℓ : ℓ.val + 1 = P.numStrands)
    (hc : Z.strandSeq ℓ = .black c) {y : (i : BlockRep P) → standardModule θ i.1}
    (hy : y ∈ Submodule.span S
      (totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu '' {k | k.2.1.1 = Z}))
    (h : standardDifferential θ hw ht hu y = 0) :
    ∃ y', standardDifferential θ hw ht hu y' = y := by
  classical
  choose e u he hcut hD using fun (k : Σ i : BlockRep P, i.1.standardIndexSet) hk =>
    exists_standardDifferential_totalBasis_sub_mem_span (θ := θ) hw ht hu hℓ hc (k := k) hk
  rw [setOf_eq_union_of_strandSeq_last_eq_black hw hℓ hc] at hy
  obtain ⟨y', -, hy'⟩ := Module.Basis.exists_mem_span_apply_eq_of_bijOn _
    (D := (standardDifferential θ hw ht hu).restrictScalars S)
    (e := fun k => if hk : _ then e k hk else k) (u := fun k => if hk : _ then u k hk else 1)
    (LinearMap.ext fun x => congr($(standardDifferential_comp_standardDifferential hw ht hu) x))
    (Set.disjoint_left.2 fun k hk hk' => absurd (hk.2.symm.trans hk'.2) (by decide))
    (bijOn_of_forall_eq_cyclePerm_mul hw hℓ hc fun k hk => by
      rw [dite_eq_left hk]
      exact ⟨he k hk, hcut k hk⟩)
    (fun k (hk : _ ∧ _) => by
      rw [dite_eq_left hk, dite_eq_left hk]
      exact hD k hk) hy h
  exact ⟨y', hy'⟩

end BlackLast

/-! ## The main theorem -/

section Main

variable [LinearOrder V] (hw : P.weight = 0)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

/-- **Exactness.** An element of the complex that the differential and the augmentation kill is in
the image of the differential. -/
theorem ker_inf_ker_le_range_standardDifferential :
    LinearMap.ker (standardDifferential (P := P) θ hw ht hu) ⊓
        LinearMap.ker (totalAugmentation hr ht hu) ≤
      LinearMap.range (standardDifferential θ hw ht hu) := by
  refine le_of_forall_mem_span_totalBasis (fun i : BlockRep P => i.2.2.isStandard) ht hu
    fun Z y ⟨hD, hε⟩ hy => ?_
  obtain ⟨ℓ, hℓ⟩ := Z.exists_val_add_one_eq two_pos
  cases hs : Z.strandSeq ℓ with
  | black c => exact exists_standardDifferential_eq hw ht hu hℓ hs hy hD
  | red m =>
    rw [eq_zero_of_totalAugmentation_eq_zero hr ht hu hw hℓ (by rw [hs, StrandData.color_red]) hy
      hε]
    exact zero_mem _

/-- **The complex of standard modules is a resolution of the cup modules.** Let `P` have two red
strands and weight zero, and let the parameters be units. Let `D` be the differential and `ε` the
augmentation of the complex of standard modules. Then `D ∘ D = 0`, `ε ∘ D = 0`, `ε` is surjective,
and the elements that `D` and `ε` kill are the elements of the image of `D`. As `D` lowers the
number of black strands of the last block by one, this is the exactness of the complex in every
degree. -/
theorem standardComplex_exact :
    standardDifferential θ hw ht hu ∘ₗ standardDifferential (P := P) θ hw ht hu = 0 ∧
      totalAugmentation hr ht hu ∘ₗ standardDifferential (P := P) θ hw ht hu = 0 ∧
      Function.Surjective (totalAugmentation (P := P) hr ht hu) ∧
      LinearMap.ker (standardDifferential (P := P) θ hw ht hu) ⊓
          LinearMap.ker (totalAugmentation hr ht hu) =
        LinearMap.range (standardDifferential θ hw ht hu) := by
  have hD := standardDifferential_comp_standardDifferential (P := P) hw ht hu
  have hε := totalAugmentation_comp_standardDifferential (P := P) hr ht hu hw
  refine ⟨hD, hε, totalAugmentation_surjective hr ht hu,
    (ker_inf_ker_le_range_standardDifferential hw hr ht hu).antisymm (le_inf ?_ ?_)⟩
  · exact LinearMap.range_le_ker_iff.2 hD
  · exact LinearMap.range_le_ker_iff.2 hε

end Main

end KLRW
