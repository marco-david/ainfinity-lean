/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.ReducedBasis
public import KLRW.MultiplicityFree.OrientedRep
public import KLRW.Straightening.Interpretation

/-! # Morphisms of a KLRW algebra without repeated strands are polynomials in the dots

Let `P` be a KLRW structure in which every label occurs on exactly one black strand, and `Y` an
object. The order of the strands of `Y` is an orientation (`KLRWObject.isOrientation_before`),
and in its representation `sourceRep θ hP Y` a crossing of two strands that are in the order of
`Y` acts by `1`. A diagram from `Y` in which no two strands cross twice only has such crossings.
With the basis theorem (`KLRW.normalBasis`) this shows that the matrix entry at `(M, Y)` is a
linear equivalence between the morphisms from `Y` to `M` and the polynomials in the variables
`X i`, one for each label.

## Main definitions

* `KLRW.KLRWObject.Before Y d d'`: the strand `d` is left of the strand `d'` in `Y`.
* `KLRW.sourceRep θ hP Y`: the oriented representation for the order of the strands of `Y`.
* `KLRW.normalIndexEquiv hP Y M`: the normal words from `Y` to `M` correspond to the exponents of
  the monomials in the variables `X i`.
* `KLRW.sourceEquiv θ hP Y M`: the linear equivalence `klrwHom θ Y M ≃ₗ[S] MvPolynomial V S`.
* `KLRW.strandMorph θ hP Y M`: the morphism from `Y` to `M` that corresponds to `1`: the diagram
  in which no two strands cross twice.

## Main statements

* `KLRW.wordWeight_before_map_cross`: a reduced word of crossings from `Y` has weight `1` for
  the order of `Y`.
* `KLRW.sourceEquiv_apply`: the equivalence is the matrix entry of the representation.
* `KLRW.sourceEquiv_wordMorph`: the equivalence on words.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ) {P : KLRWStructure Γ numRed}

/-! ## The order of the strands of an object -/

namespace KLRWObject

/-- The strand `d` is left of the strand `d'` in the object `Y`. -/
def Before (Y : KLRWObject P) (d d' : StrandData V numRed) : Prop :=
  ∃ p q, p < q ∧ Y.strandSeq p = d ∧ Y.strandSeq q = d'

variable (hP : ∀ i, P.blackStrands i ≤ 1) (Y M : KLRWObject P)

include hP in
/-- The strands at two positions of `Y` are in the order of the positions. -/
lemma before_strandSeq_iff {p q : Fin P.numStrands} :
    Y.Before (Y.strandSeq p) (Y.strandSeq q) ↔ p < q := by
  refine ⟨fun ⟨p', q', h, hp, hq⟩ => ?_, fun h => ⟨p, q, h, rfl, rfl⟩⟩
  rwa [← Y.strandSeq_injective hP hp, ← Y.strandSeq_injective hP hq]

include hP in
/-- A strand is not left of itself. -/
lemma not_before_self (d : StrandData V numRed) : ¬ Y.Before d d := by
  rintro ⟨p, q, h, rfl, hq⟩
  exact h.ne (Y.strandSeq_injective hP hq).symm

include hP in
/-- If `d` is left of `d'`, then `d'` is not left of `d`. -/
lemma Before.asymm {Y : KLRWObject P} {d d' : StrandData V numRed} (h : Y.Before d d') :
    ¬ Y.Before d' d := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  rw [before_strandSeq_iff hP]
  exact hpq.asymm

include hP in
lemma Before.trans {Y : KLRWObject P} {d d' d'' : StrandData V numRed} (h : Y.Before d d')
    (h' : Y.Before d' d'') : Y.Before d d'' := by
  obtain ⟨p, q, hpq, rfl, rfl⟩ := h
  obtain ⟨q', r, hqr, hq, rfl⟩ := h'
  rw [Y.strandSeq_injective hP hq] at hqr
  exact ⟨p, r, hpq.trans hqr, rfl, rfl⟩

include hP in
/-- Two different strands of an object `M` are in one of the two orders in `Y`. -/
lemma before_or_before {p q : Fin P.numStrands} (hpq : p ≠ q) :
    Y.Before (M.strandSeq p) (M.strandSeq q) ∨ Y.Before (M.strandSeq q) (M.strandSeq p) := by
  obtain ⟨p', hp⟩ := M.exists_strandSeq_eq Y p
  obtain ⟨q', hq⟩ := M.exists_strandSeq_eq Y q
  rw [← hp, ← hq, before_strandSeq_iff hP, before_strandSeq_iff hP]
  refine lt_or_gt_of_ne fun h => hpq (M.strandSeq_injective hP ?_)
  rw [← hp, ← hq, h]

include hP in
/-- For two different strands of `M`, not being left of the other in `Y` means being right of
it. -/
lemma not_before_iff {p q : Fin P.numStrands} (hpq : p ≠ q) :
    ¬ Y.Before (M.strandSeq p) (M.strandSeq q) ↔ Y.Before (M.strandSeq q) (M.strandSeq p) :=
  ⟨(before_or_before hP Y M hpq).resolve_left, Before.asymm hP⟩

include hP in
/-- The order of the strands of an object is an orientation. -/
theorem isOrientation_before : IsOrientation P Y.Before :=
  fun M k => (not_before_iff hP Y M (adjLeft_ne_adjRight k).symm).symm

/-- The red strands are in the same order in all objects. -/
lemma before_red_red_iff (m m' : Fin numRed) : Y.Before (.red m) (.red m') ↔ m < m' := by
  refine ⟨fun ⟨p, q, h, hp, hq⟩ => Y.red_ordered hp hq h, fun h => ?_⟩
  obtain ⟨p, hp⟩ := Y.red_mem m
  obtain ⟨q, hq⟩ := Y.red_mem m'
  refine ⟨p, q, lt_of_not_ge fun hqp => ?_, hp, hq⟩
  rcases hqp.eq_or_lt with rfl | hqp
  · exact h.ne (StrandData.red.inj (hp.symm.trans hq))
  · exact h.asymm (Y.red_ordered hq hp hqp)

end KLRWObject

/-! ## The representation for the order of an object -/

/-- The oriented representation for the order of the strands of the object `Y`: a crossing of two
strands in the order of `Y` acts by `1`. -/
noncomputable def sourceRep (hP : ∀ i, P.blackStrands i ≤ 1) (Y : KLRWObject P) :
    KLRWAlg θ P →ₐ[S] Matrix (KLRWObject P) (KLRWObject P) (MvPolynomial V S) :=
  orientedRep θ hP (Y.isOrientation_before hP)

omit [DecidableEq V] [Fintype V] in
/-- The crossing of two strands in the order of `o` that are not both red acts by `1`. -/
lemma crossWeight_eq_one {o : StrandData V numRed → StrandData V numRed → Prop}
    {d d' : StrandData V numRed} (h : o d d') (hred : ¬ (d.color = .red ∧ d'.color = .red)) :
    crossWeight θ P o d d' = 1 := by
  cases d <;> cases d' <;> simp_all [crossWeight]

/-- A reduced word of crossings from `Y` crosses strands in the order of `Y` only, so its weight
for the order of `Y` is `1`. -/
theorem wordWeight_before_map_cross (Y : KLRWObject P)
    {w : List (Fin (P.numStrands - 1))} (hw : IsReducedWord w) (hc : Y.IsCrossable w) :
    wordWeight θ Y.Before Y (w.map .cross) = 1 := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [List.map_cons, wordWeight_cons, ih hw.1 hc.1, mul_one]
    refine crossWeight_eq_one θ ?_ hc.2
    rw [strandSeq_strandGenSeqEnd_map_cross hc.1]
    exact ⟨_, _, hw.2, rfl, rfl⟩

/-! ## The weight of a normal word -/

/-- A word of dots acts by the product of the weights of its dots. -/
lemma wordWeight_map_dot (o : StrandData V numRed → StrandData V numRed → Prop)
    (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    wordWeight θ o M (ds.map .dot) = (ds.map fun p => dotWeight (M.strandSeq p)).prod := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    rw [List.map_cons, wordWeight_cons, ih, strandGenSeqEnd_map_dot, List.map_cons,
      List.prod_cons, genWeight]

/-- The word with `a p` dots at each position `p` acts by the product of the powers of the
weights of the dots. -/
lemma wordWeight_dotsWord (o : StrandData V numRed → StrandData V numRed → Prop)
    (M : KLRWObject P) (a : Fin P.numStrands → ℕ) :
    wordWeight θ o M (dotsWord a) = ∏ p, dotWeight (M.strandSeq p) ^ a p := by
  rw [dotsWord_eq_map, wordWeight_map_dot, List.map_flatMap, Fin.prod_univ_def]
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def,
    List.map_replicate, List.prod_replicate]

/-- The normal word `(a, v)` from `Y` to `M` acts by the dots `a` on the strands of `M` only. -/
lemma wordWeight_before_normalWord {Y M : KLRWObject P}
    {i : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))} (hi : i ∈ normalIndexSet Y M) :
    wordWeight θ Y.Before Y (dotsWord i.1 ++ i.2.map .cross) =
      ∏ p, dotWeight (M.strandSeq p) ^ i.1 p := by
  rw [wordWeight_append, wordWeight_before_map_cross θ Y hi.1.isReducedWord hi.2.1, mul_one,
    hi.2.2.1, wordWeight_dotsWord]

/-! ## The normal words between two objects -/

namespace KLRWObject

/-- If every label occurs on exactly one black strand, every label occurs in every object. -/
lemma exists_strandSeq_eq_black (hP : ∀ i, P.blackStrands i = 1) (M : KLRWObject P) (i : V) :
    ∃ p, M.strandSeq p = .black i := by
  have h := Straightening.content_apply_eq_count (Γ := Γ) M.strandSeq i
  rw [M.content_eq, hP] at h
  exact List.mem_ofFn.mp (List.count_pos_iff.mp (h ▸ Nat.one_pos))

/-- The position in `M` of the black strand labeled `i`. -/
noncomputable def blackPos (hP : ∀ i, P.blackStrands i = 1) (M : KLRWObject P) (i : V) :
    Fin P.numStrands :=
  (M.exists_strandSeq_eq_black hP i).choose

@[simp] lemma strandSeq_blackPos (hP : ∀ i, P.blackStrands i = 1) (M : KLRWObject P) (i : V) :
    M.strandSeq (M.blackPos hP i) = .black i :=
  (M.exists_strandSeq_eq_black hP i).choose_spec

lemma blackPos_injective (hP : ∀ i, P.blackStrands i = 1) (M : KLRWObject P) :
    Function.Injective (M.blackPos hP) := fun i j h => by
  simpa using congrArg M.strandSeq h

/-- A position of `M` carries a red strand or is the position of a label. -/
lemma color_eq_red_or_exists_blackPos_eq (hP : ∀ i, P.blackStrands i = 1) (M : KLRWObject P)
    (p : Fin P.numStrands) : (M.strandSeq p).color = .red ∨ ∃ i, M.blackPos hP i = p := by
  cases h : M.strandSeq p with
  | red m => exact .inl rfl
  | black i =>
    exact .inr ⟨i, M.strandSeq_injective (fun i => (hP i).le) (by rw [strandSeq_blackPos, h])⟩

/-- Without repeated strands, the strands of `M` are a permutation of those of `Y`. -/
lemma exists_strandSeq_eq_comp_inv (hP : ∀ i, P.blackStrands i ≤ 1) (Y M : KLRWObject P) :
    ∃ π : Equiv.Perm (Fin P.numStrands), M.strandSeq = Y.strandSeq ∘ ⇑π⁻¹ := by
  choose q hq using M.exists_strandSeq_eq Y
  have hinj : Function.Injective q := fun p p' h =>
    M.strandSeq_injective hP (by rw [← hq p, ← hq p', h])
  refine ⟨(Equiv.ofBijective q (Finite.injective_iff_bijective.mp hinj))⁻¹, funext fun p => ?_⟩
  rw [inv_inv]
  exact (hq p).symm

/-- The normal word of a permutation that takes the strands of `Y` to those of `M` never crosses
two red strands, because these are in the same order in `Y` and `M`. -/
lemma isCrossable_normalWord {Y M : KLRWObject P} {π : Equiv.Perm (Fin P.numStrands)}
    (hπ : M.strandSeq = Y.strandSeq ∘ ⇑π⁻¹) : Y.IsCrossable (normalWord π) := by
  rw [isCrossable_iff_of_isReducedWord (isReducedWord_normalWord π), wordPerm_normalWord]
  rintro ⟨p, q⟩ hx ⟨hp, hq⟩
  rw [mem_inversions] at hx
  have hM (r) : M.strandSeq (π r) = Y.strandSeq r := by simp [hπ]
  have hp' := StrandData.eq_red_redIndex _ hp
  have hq' := StrandData.eq_red_redIndex _ hq
  exact (Y.red_ordered hp' hq' hx.1).asymm
    (M.red_ordered ((hM q).trans hq') ((hM p).trans hp') hx.2)

end KLRWObject

/-- Without repeated strands, there is a normal word from `Y` to `M`. -/
lemma exists_isNormalWord_strandGenSeqEnd_eq (hP : ∀ i, P.blackStrands i ≤ 1)
    (Y M : KLRWObject P) : ∃ v, IsNormalWord P.numStrands v ∧ Y.IsCrossable v ∧
      strandGenSeqEnd Y (v.map .cross) = M := by
  obtain ⟨π, hπ⟩ := Y.exists_strandSeq_eq_comp_inv hP M
  have hc := KLRWObject.isCrossable_normalWord hπ
  refine ⟨normalWord π, isNormalWord_normalWord π, hc, KLRWObject.ext ?_⟩
  rw [strandSeq_strandGenSeqEnd_map_cross hc, wordPerm_normalWord, hπ]

/-- Without repeated strands, there is only one normal word from `Y` to `M`. -/
lemma snd_eq_of_mem_normalIndexSet (hP : ∀ i, P.blackStrands i ≤ 1) {Y M : KLRWObject P}
    {i j : (Fin P.numStrands → ℕ) × List (Fin (P.numStrands - 1))}
    (hi : i ∈ normalIndexSet Y M) (hj : j ∈ normalIndexSet Y M) : i.2 = j.2 := by
  refine hi.1.eq_of_wordPerm_eq hj.1 (inv_injective (Equiv.ext fun p => ?_))
  have h := congrArg KLRWObject.strandSeq (hi.2.2.1.trans hj.2.2.1.symm)
  rw [strandSeq_strandGenSeqEnd_map_cross hi.2.1, strandSeq_strandGenSeqEnd_map_cross hj.2.1] at h
  exact Y.strandSeq_injective hP (congrFun h p)

/-- The exponents of the dots of a normal word from `Y` to `M`, label by label. -/
noncomputable def labelExponent (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P)
    (i : normalIndexSet Y M) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => i.1.1 (M.blackPos hP l)

@[simp] lemma labelExponent_apply (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P)
    (i : normalIndexSet Y M) (l : V) : labelExponent hP Y M i l = i.1.1 (M.blackPos hP l) :=
  rfl

lemma labelExponent_injective (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P) :
    Function.Injective (labelExponent hP Y M) := fun i j h => by
  refine Subtype.ext (Prod.ext (funext fun p => ?_)
    (snd_eq_of_mem_normalIndexSet (fun i => (hP i).le) i.2 j.2))
  rcases M.color_eq_red_or_exists_blackPos_eq hP p with hp | ⟨l, rfl⟩
  · rw [i.2.2.2.2 p hp, j.2.2.2.2 p hp]
  · exact DFunLike.congr_fun h l

lemma labelExponent_surjective (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P) :
    Function.Surjective (labelExponent hP Y M) := fun f => by
  obtain ⟨v, hv, hc, hend⟩ := exists_isNormalWord_strandGenSeqEnd_eq (fun i => (hP i).le) Y M
  refine ⟨⟨(fun p => ∑ l, if M.strandSeq p = .black l then f l else 0, v), hv, hc, hend,
    fun p hp => ?_⟩, Finsupp.ext fun l => by simp⟩
  exact Finset.sum_eq_zero fun l _ => ite_eq_right fun h => by simp [h] at hp

/-- The normal words from `Y` to `M` correspond to the exponents of the monomials in the
variables `X i`, one for each label. -/
noncomputable def normalIndexEquiv (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P) :
    normalIndexSet Y M ≃ (V →₀ ℕ) :=
  Equiv.ofBijective _ ⟨labelExponent_injective hP Y M, labelExponent_surjective hP Y M⟩

/-- The dots of a normal word act by the monomial of their exponents. -/
lemma prod_dotWeight_pow (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P)
    (i : normalIndexSet Y M) : ∏ p, dotWeight (M.strandSeq p) ^ i.1.1 p =
      (monomial (normalIndexEquiv hP Y M i) 1 : MvPolynomial V S) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  refine (Fintype.prod_of_injective _ (M.blackPos_injective hP) _ _ (fun p hp => ?_)
    fun l => ?_).symm
  · rw [i.2.2.2.2 p ((M.color_eq_red_or_exists_blackPos_eq hP p).resolve_right hp), pow_zero]
  · rw [KLRWObject.strandSeq_blackPos]
    rfl

/-! ## The equivalence with the polynomials -/

/-- **Morphisms are polynomials in the dots.** If every label occurs on exactly one black strand,
the morphisms from `Y` to `M` correspond to the polynomials in the variables `X i`: a morphism
goes to its matrix entry at `(M, Y)` in the representation for the order of `Y`. The polynomial
`f` corresponds to the diagram from `Y` to `M` in which no two strands cross twice, with the dots
of `f` on top. -/
noncomputable def sourceEquiv (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P) :
    klrwHom θ Y M ≃ₗ[S] MvPolynomial V S :=
  (normalBasis θ Y M).equiv (basisMonomials V S) (normalIndexEquiv hP Y M)

variable (hP : ∀ i, P.blackStrands i = 1) (Y M : KLRWObject P)

/-- The entry at `(M, Y)` of the representation for the order of `Y`, as a linear map on the
morphisms from `Y` to `M`. -/
noncomputable def sourceEntry : klrwHom θ Y M →ₗ[S] MvPolynomial V S :=
  Matrix.entryLinearMap S (MvPolynomial V S) M Y ∘ₗ
    (sourceRep θ (fun i => (hP i).le) Y).toLinearMap ∘ₗ (klrwHom θ Y M).subtype

lemma sourceEntry_apply (x : klrwHom θ Y M) :
    sourceEntry θ hP Y M x = sourceRep θ (fun i => (hP i).le) Y x.val M Y :=
  rfl

/-- The matrix entry of a normal diagram is the monomial of its dots. -/
lemma sourceEntry_normalBasis (i : normalIndexSet Y M) :
    sourceEntry θ hP Y M (normalBasis θ Y M i) = monomial (normalIndexEquiv hP Y M i) 1 := by
  rw [sourceEntry_apply, normalBasis_apply, normalMorph, sourceRep, orientedRep_wordMorph,
    strandGenSeqEnd_dotsWord_append, i.2.2.2.1, Matrix.single_apply_same,
    wordWeight_before_normalWord θ i.2, prod_dotWeight_pow hP]

/-- The equivalence is the matrix entry at `(M, Y)` of the representation for the order of
`Y`. -/
theorem sourceEquiv_apply (x : klrwHom θ Y M) :
    sourceEquiv θ hP Y M x = sourceRep θ (fun i => (hP i).le) Y x.val M Y := by
  have h : (sourceEquiv θ hP Y M).toLinearMap = sourceEntry θ hP Y M :=
    (normalBasis θ Y M).ext fun i => by simp [sourceEquiv, sourceEntry_normalBasis]
  exact LinearMap.congr_fun h x

/-- The matrix of a morphism from `Y` to `M` in the representation for the order of `Y`. -/
theorem sourceRep_apply_coe (x : klrwHom θ Y M) :
    sourceRep θ (fun i => (hP i).le) Y x.val = Matrix.single M Y (sourceEquiv θ hP Y M x) := by
  rw [sourceEquiv_apply]
  exact orientedRep_eq_single_of_mem θ _ _ x.2

/-- The equivalence on a word from `Y` that ends at `M`. -/
theorem sourceEquiv_wordMorph {ops : List (StrandGenOp P)} (h : strandGenSeqEnd Y ops = M) :
    sourceEquiv θ hP Y M ⟨wordMorph θ Y ops, h ▸ wordMorph_mem_klrwHom θ Y ops⟩ =
      wordWeight θ Y.Before Y ops := by
  subst h
  rw [sourceEquiv_apply, sourceRep, orientedRep_wordMorph, Matrix.single_apply_same]

/-- The idempotent of `Y` corresponds to `1`. -/
@[simp] theorem sourceEquiv_idemMorph :
    sourceEquiv θ hP Y Y ⟨idemMorph θ Y, idemMorph_mem_klrwHom⟩ = 1 := by
  simpa only [wordMorph_nil, wordWeight_nil] using sourceEquiv_wordMorph θ hP Y Y (ops := []) rfl

/-- The morphism from `Y` to `M` that corresponds to the polynomial `1`: the diagram from `Y` to
`M` in which no two strands cross twice. -/
noncomputable def strandMorph : klrwHom θ Y M :=
  (sourceEquiv θ hP Y M).symm 1

@[simp] lemma sourceEquiv_strandMorph :
    sourceEquiv θ hP Y M (strandMorph θ hP Y M) = 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- The morphism of `Y` to itself without crossings is the idempotent. -/
@[simp] lemma strandMorph_self : (strandMorph θ hP Y Y : KLRWAlg θ P) = idemMorph θ Y := by
  have h : strandMorph θ hP Y Y = ⟨idemMorph θ Y, idemMorph_mem_klrwHom⟩ :=
    (sourceEquiv θ hP Y Y).injective (by simp)
  rw [h]

end KLRW
