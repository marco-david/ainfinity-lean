/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Basis.NormalWord
public import KLRW.Basis.WordSpan
public import KLRW.PolynomialRep.Operator

/-! # Oriented polynomial representations of a KLRW algebra without repeated strands

Let `P` be a KLRW structure in which every label occurs on at most one black strand. Then no
object has two black strands with the same label, the relations of the KLRW algebra `A` with a
divided difference do not occur, and `A` acts on polynomials by multiplication operators only.

Two strands `d`, `d'` have a *bigon polynomial* `pairPoly θ P d d'` in the variables `X i`, one
for each label: the polynomial in the dots that the two strands crossing twice equal in `A`. (For
two black strands with equal labels it is set to `1`, which has no meaning, since such strands do
not occur.) An *orientation* is a relation `o` on the strands such that, for two strands next to
each other in some object, exactly one of `o d d'` and `o d' d` holds. The crossing of `d` (left)
and `d'` (right), not both red, then acts by `1` if `o d d'` and by the bigon polynomial
otherwise, so that the two crossings of a bigon multiply to the bigon polynomial. A dot on the
black strand labeled `i` acts by `X i`. A crossing of two red strands and a dot on a red strand
act by `0`. This gives a homomorphism of algebras from `A` to the matrices over `S[X i]`
indexed by the objects: a generator from `M` to `N` goes to its weight in the entry `(N, M)`.

## Main definitions

* `KLRW.pairPoly θ P d d'`: the bigon polynomial of two strands.
* `KLRW.IsOrientation P o`: `o` orders the two strands at every crossing of every object.
* `KLRW.crossWeight θ P o d d'`, `KLRW.genWeight θ o g`, `KLRW.wordWeight θ o M ops`: the
  polynomial by which a crossing, a generator and a word act.
* `KLRW.orientedRepFree θ o`: the action of the free algebra on the generators.
* `KLRW.orientedRep θ hP ho`: the representation.

## Main statements

* `KLRW.KLRWObject.strandSeq_injective`: the strands of an object are distinct.
* `KLRW.orientedRep_wordMorph`: a word from `M` acts by its weight in the entry of its end
  and `M`.
-/

@[expose] public section

namespace KLRW

open MvPolynomial

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] (θ : KLRWParams S Γ)

/-! ## Objects without repeated strands -/

section Distinct

variable {P : KLRWStructure Γ numRed}

/-- The number of black strands labeled `i` of an object is `P.blackStrands i`. -/
lemma KLRWObject.card_filter_strandSeq_eq_black (M : KLRWObject P) (i : V) :
    (Finset.univ.filter fun p => M.strandSeq p = .black i).card = P.blackStrands i := by
  rw [← M.content_eq, content, BasisSpan.sum_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases M.strandSeq p <;> simp [simpleRoot, Pi.single_apply, eq_comm]

/-- If every label occurs on at most one black strand, the strands of an object are distinct. -/
theorem KLRWObject.strandSeq_injective (hP : ∀ i, P.blackStrands i ≤ 1) (M : KLRWObject P) :
    Function.Injective M.strandSeq := by
  intro p q hpq
  cases hq : M.strandSeq q with
  | red m => exact M.eq_of_strandSeq_eq_red (hpq.trans hq) hq
  | black i =>
    exact Finset.card_le_one.1 ((M.card_filter_strandSeq_eq_black i).trans_le (hP i)) p
      (by simp [hpq, hq]) q (by simp [hq])

/-- If every label occurs on at most one black strand, no object has two neighbouring black
strands with the same label. -/
lemma KLRWObject.not_sameBlack (hP : ∀ i, P.blackStrands i ≤ 1) (M : KLRWObject P)
    (k : Fin (P.numStrands - 1)) (i : V) : ¬ M.SameBlack k i :=
  fun h => adjLeft_ne_adjRight k (M.strandSeq_injective hP (h.1.trans h.2.symm))

/-- The strand at a position of an object occurs in every other object. -/
lemma KLRWObject.exists_strandSeq_eq (M N : KLRWObject P) (p : Fin P.numStrands) :
    ∃ q, N.strandSeq q = M.strandSeq p := by
  cases hp : M.strandSeq p with
  | red m => exact N.red_mem m
  | black i =>
    have h : 0 < (Finset.univ.filter fun p => M.strandSeq p = .black i).card :=
      Finset.card_pos.2 ⟨p, by simp [hp]⟩
    rw [M.card_filter_strandSeq_eq_black, ← N.card_filter_strandSeq_eq_black] at h
    obtain ⟨q, hq⟩ := Finset.card_pos.1 h
    exact ⟨q, (Finset.mem_filter.1 hq).2⟩

end Distinct

/-! ## The bigon polynomial -/

variable (P : KLRWStructure Γ numRed)

open Classical in
/-- The bigon polynomial of two strands, in the variables `X i` of the dots on the black strands
labeled `i`: `t_{ij} X_i + t_{ji} X_j` for two black strands with adjacent labels `i`, `j`,
`(u_i X_i)ⁿ` with `n = ⟨αᵢ^∨, λₘ⟩` for the black strand `i` and the red strand `m`, `0` for two
red strands, and `1` for two black strands with different, not adjacent labels. For equal labels
the value is also `1`, which has no meaning, since such strands do not occur. -/
noncomputable def pairPoly : StrandData V numRed → StrandData V numRed → MvPolynomial V S
  | .black i, .black j =>
      if h : Γ.Adj i j then C (θ.t ⟨(i, j), h⟩) * X i + C (θ.t ⟨(j, i), h.symm⟩) * X j else 1
  | .black i, .red m => (C (θ.u i) * X i) ^ P.redStrands m i
  | .red m, .black i => (C (θ.u i) * X i) ^ P.redStrands m i
  | .red _, .red _ => 0

variable {P}

omit [DecidableEq V] [Fintype V] in
lemma pairPoly_comm (d d' : StrandData V numRed) : pairPoly θ P d d' = pairPoly θ P d' d := by
  cases d with
  | red m => cases d' <;> rfl
  | black i =>
    cases d' with
    | red m => rfl
    | black j => by_cases h : Γ.Adj i j <;> simp [pairPoly, h, Γ.adj_comm j i, add_comm]

variable (P)

/-! ## Orientations and weights -/

/-- `o` is an orientation for `P`: of two strands next to each other in an object, exactly one
is before the other for `o`. -/
def IsOrientation (o : StrandData V numRed → StrandData V numRed → Prop) : Prop :=
  ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)),
    o (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) ↔
      ¬ o (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k))

variable (o : StrandData V numRed → StrandData V numRed → Prop)

open Classical in
/-- The polynomial by which the crossing of the strands `d` (left) and `d'` (right) acts for the
orientation `o`: `0` for two red strands, `1` if `o d d'`, and the bigon polynomial otherwise. -/
noncomputable def crossWeight : StrandData V numRed → StrandData V numRed → MvPolynomial V S
  | .red _, .red _ => 0
  | d, d' => if o d d' then 1 else pairPoly θ P d d'

/-- The polynomial by which a dot on the strand `d` acts: `X i` for the black strand labeled
`i`, and `0` for a red strand. -/
noncomputable def dotWeight : StrandData V numRed → MvPolynomial V S
  | .black i => X i
  | .red _ => 0

variable {P}

/-- The polynomial by which a generator acts for the orientation `o`. -/
noncomputable def genWeight (g : StrandGenerator P) : MvPolynomial V S :=
  match g.op with
  | .dot p => dotWeight (g.domain.strandSeq p)
  | .cross k =>
      crossWeight θ P o (g.domain.strandSeq (adjLeft k)) (g.domain.strandSeq (adjRight k))
  | .idem => 1

/-- The polynomial by which the word `ops`, applied to `M` from the right to the left, acts for
the orientation `o`: the product of the weights of its generators. -/
noncomputable def wordWeight (M : KLRWObject P) : List (StrandGenOp P) → MvPolynomial V S
  | [] => 1
  | op :: ops => genWeight θ o ⟨strandGenSeqEnd M ops, op⟩ * wordWeight M ops

@[simp] lemma wordWeight_nil (M : KLRWObject P) : wordWeight θ o M [] = 1 := rfl

@[simp] lemma wordWeight_cons (M : KLRWObject P) (op : StrandGenOp P)
    (ops : List (StrandGenOp P)) :
    wordWeight θ o M (op :: ops) =
      genWeight θ o ⟨strandGenSeqEnd M ops, op⟩ * wordWeight θ o M ops := rfl

lemma wordWeight_append (M : KLRWObject P) (ops₁ ops₂ : List (StrandGenOp P)) :
    wordWeight θ o M (ops₁ ++ ops₂) =
      wordWeight θ o (strandGenSeqEnd M ops₂) ops₁ * wordWeight θ o M ops₂ := by
  induction ops₁ with
  | nil => simp
  | cons op ops ih => simp [ih, strandGenSeqEnd_append, mul_assoc]

@[simp] lemma genWeight_dot (M : KLRWObject P) (p : Fin P.numStrands) :
    genWeight θ o ⟨M, .dot p⟩ = dotWeight (M.strandSeq p) := rfl

@[simp] lemma genWeight_cross (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    genWeight θ o ⟨M, .cross k⟩ =
      crossWeight θ P o (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) := rfl

@[simp] lemma genWeight_idem (M : KLRWObject P) : genWeight θ o ⟨M, .idem⟩ = 1 := rfl

/-- The word of `n` dots on the strand at `p` acts by the `n`-th power of the weight of a dot. -/
lemma wordWeight_replicate_dot (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    wordWeight θ o M (List.replicate n (.dot p)) = dotWeight (M.strandSeq p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ']

/-- A word of dots acts by the product of the weights of its dots. -/
lemma wordWeight_map_dot (M : KLRWObject P) (ds : List (Fin P.numStrands)) :
    wordWeight θ o M (ds.map .dot) = (ds.map fun p => dotWeight (M.strandSeq p)).prod := by
  induction ds with
  | nil => rfl
  | cons p ds ih =>
    rw [List.map_cons, wordWeight_cons, ih, strandGenSeqEnd_map_dot, List.map_cons,
      List.prod_cons, genWeight]

/-- The word with `a p` dots at each position `p` acts by the product of the powers of the
weights of the dots. -/
lemma wordWeight_dotsWord (M : KLRWObject P) (a : Fin P.numStrands → ℕ) :
    wordWeight θ o M (dotsWord a) = ∏ p, dotWeight (M.strandSeq p) ^ a p := by
  rw [dotsWord_eq_map, wordWeight_map_dot, List.map_flatMap, Fin.prod_univ_def]
  simp only [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def,
    List.map_replicate, List.prod_replicate]

omit [DecidableEq V] [Fintype V] in
/-- The weight of a dot on a red strand is zero. -/
lemma dotWeight_of_color_eq_red {d : StrandData V numRed} (h : d.color = .red) :
    dotWeight (S := S) d = 0 := by
  rw [d.eq_red_redIndex h, dotWeight]

omit [DecidableEq V] [Fintype V] in
@[simp] lemma crossWeight_red_red (m m' : Fin numRed) :
    crossWeight θ P o (.red m) (.red m') = 0 := rfl

/-- The weight of a crossing of two red strands is zero. -/
lemma crossWeight_of_bothRed {M : KLRWObject P} {k : Fin (P.numStrands - 1)}
    (h : M.BothRed k) :
    crossWeight θ P o (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) = 0 := by
  obtain ⟨hl, hr⟩ := h
  rw [StrandData.eq_red_redIndex _ hl, StrandData.eq_red_redIndex _ hr, crossWeight_red_red]

omit [DecidableEq V] [Fintype V] in
open Classical in
/-- The weight of a crossing of two strands that are not both red. -/
lemma crossWeight_eq_ite {d d' : StrandData V numRed}
    (h : ¬ (d.color = .red ∧ d'.color = .red)) :
    crossWeight θ P o d d' = if o d d' then 1 else pairPoly θ P d d' := by
  cases d <;> cases d' <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h

omit [DecidableEq V] [Fintype V] in
/-- The weights of the two crossings of a bigon multiply to the bigon polynomial. -/
lemma crossWeight_mul_crossWeight {o : StrandData V numRed → StrandData V numRed → Prop}
    {d d' : StrandData V numRed} (h : o d d' ↔ ¬ o d' d) :
    crossWeight θ P o d' d * crossWeight θ P o d d' = pairPoly θ P d d' := by
  by_cases hd : o d' d
  · cases d <;> cases d' <;> simp_all [crossWeight, pairPoly]
  · rw [pairPoly_comm]
    cases d <;> cases d' <;> simp_all [crossWeight, pairPoly]

/-! ### The weights of the two sides of a relation -/

section Relations

variable {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- The weight of a double crossing is the bigon polynomial of the two strands. -/
lemma wordWeight_cross_cross {o : StrandData V numRed → StrandData V numRed → Prop}
    (ho : IsOrientation P o) {d d' : StrandData V numRed} (h : M.AtCross k d d') :
    wordWeight θ o M [.cross k, .cross k] = pairPoly θ P d d' := by
  obtain ⟨rfl, rfl⟩ := h
  rw [← crossWeight_mul_crossWeight θ (ho M k)]
  by_cases hk : M.BothRed k
  · simp [crossWeight_of_bothRed θ o hk]
  · simp [KLRWObject.afterCross_strandSeq_apply, hk]

/-- Distant crossings have the same weights in both orders (`cross_cross_comm`). -/
lemma wordWeight_cross_cross_comm {l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    wordWeight θ o M [.cross l, .cross k] = wordWeight θ o M [.cross k, .cross l] := by
  simp [KLRWObject.afterCross_strandSeq_apply, adjSwap_adjLeft_of_far h,
    adjSwap_adjRight_of_far h, adjSwap_adjLeft_of_far h.symm, adjSwap_adjRight_of_far h.symm,
    mul_comm]

/-- A dot at `p` after the crossing `k` has the same weight as a dot before the crossing on the
same strand (`cross_dot_far_comm`, `dot_slide_left`, `dot_slide_right`). -/
lemma wordWeight_dot_cross (p : Fin P.numStrands) :
    wordWeight θ o M [.dot p, .cross k] = wordWeight θ o M [.cross k, .dot (adjSwap k p)] := by
  by_cases hk : M.BothRed k
  · simp [crossWeight_of_bothRed θ o hk]
  · simp [KLRWObject.afterCross_strandSeq_apply, hk, mul_comm]

/-- The two sides of a braid have the same weight (`braid`). -/
lemma wordWeight_braid (k : Fin (P.numStrands - 2)) :
    wordWeight θ o M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      wordWeight θ o M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] := by
  simp only [wordWeight_cons, wordWeight_nil, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_cross, genWeight_cross, KLRWObject.afterCross_strandSeq_apply,
    KLRWObject.BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, adjLeft_braidCrossRight,
    adjRight_braidCrossRight, adjSwap_braid_apply]
  cases M.strandSeq (braidLeft k) <;> cases M.strandSeq (braidMid k) <;>
    cases M.strandSeq (braidRight k) <;> simp [mul_comm, mul_left_comm, mul_assoc]

end Relations

/-! ## The representation -/

section Free

open FreeAlgebra (ι)

/-- The action of the free algebra on the strand generators: a generator from `M` to `N` acts by
its weight in the entry `(N, M)`. -/
noncomputable def orientedRepFree :
    KLRWFreeAlg S P →ₐ[S] Matrix (KLRWObject P) (KLRWObject P) (MvPolynomial V S) :=
  FreeAlgebra.lift S fun g => Matrix.single g.codomain g.domain (genWeight θ o g)

@[simp] lemma orientedRepFree_ι (g : StrandGenerator P) :
    orientedRepFree θ o (ι S g) = Matrix.single g.codomain g.domain (genWeight θ o g) :=
  FreeAlgebra.lift_ι_apply _ _

/-- A word from `M` acts by its weight in the entry of its end and `M`. -/
theorem orientedRepFree_strandGenSeq (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    orientedRepFree θ o (strandGenSeq S M ops) =
      Matrix.single (strandGenSeqEnd M ops) M (wordWeight θ o M ops) := by
  induction ops with
  | nil => exact orientedRepFree_ι θ o ⟨M, .idem⟩
  | cons op ops ih =>
    rw [strandGenSeq_cons, map_mul, ih, orientedRepFree_ι, Matrix.single_mul_single_same]
    rfl

/-- Two words with the same start, the same end and the same weight act in the same way. -/
lemma orientedRepFree_strandGenSeq_congr {M : KLRWObject P} {ops ops' : List (StrandGenOp P)}
    (hend : strandGenSeqEnd M ops = strandGenSeqEnd M ops')
    (h : wordWeight θ o M ops = wordWeight θ o M ops') :
    orientedRepFree θ o (strandGenSeq S M ops) = orientedRepFree θ o (strandGenSeq S M ops') := by
  rw [orientedRepFree_strandGenSeq, orientedRepFree_strandGenSeq, hend, h]

/-- A word of weight zero acts by zero. -/
lemma orientedRepFree_strandGenSeq_eq_zero {M : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : wordWeight θ o M ops = 0) : orientedRepFree θ o (strandGenSeq S M ops) = 0 := by
  rw [orientedRepFree_strandGenSeq, h, Matrix.single_zero]

variable {o}

/-- A double crossing acts by the bigon polynomial of the two strands. -/
lemma orientedRepFree_cross_cross (ho : IsOrientation P o) {M : KLRWObject P}
    {k : Fin (P.numStrands - 1)} {d d' : StrandData V numRed} (h : M.AtCross k d d') :
    orientedRepFree θ o (strandGenSeq S M [.cross k, .cross k]) =
      Matrix.single M M (pairPoly θ P d d') := by
  rw [orientedRepFree_strandGenSeq, wordWeight_cross_cross θ ho h]
  simp

/-- A power of a dot on a black strand labeled `i`, with a coefficient, acts by a power of a
multiple of `X i`. -/
lemma orientedRepFree_smul_dotPow {M : KLRWObject P} {p : Fin P.numStrands} {i : V}
    (h : M.strandSeq p = .black i) (c : S) (n : ℕ) :
    orientedRepFree θ o (c ^ n • dotPow S M p n) = Matrix.single M M ((C c * X i) ^ n) := by
  rw [map_smul, dotPow, orientedRepFree_strandGenSeq, strandGenSeqEnd_replicate_dot,
    wordWeight_replicate_dot, h, Matrix.smul_single, MvPolynomial.smul_eq_C_mul, mul_pow, C_pow]
  rfl

/-- The action of the free algebra satisfies the relations without parameters. -/
theorem orientedRepFree_eq_of_implicitConRel (ho : IsOrientation P o)
    {x y : KLRWFreeAlg S P} (h : KLRWImplicitConRel x y) :
    orientedRepFree θ o x = orientedRepFree θ o y := by
  cases h with
  | dot_on_red M p hp =>
    rw [map_zero, orientedRepFree_strandGenSeq_eq_zero]
    simp [dotWeight_of_color_eq_red hp]
  | cross_two_red M k hk =>
    rw [map_zero, orientedRepFree_strandGenSeq_eq_zero]
    simp [crossWeight_of_bothRed θ o hk]
  | bad_comp f g h => simp [Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
  | idem_left M f h => simp [← h]
  | idem_right M f h => simp [← h]
  | id_sum => simp [Matrix.sum_single_one]
  | cross_cross_comm M k l h =>
    exact orientedRepFree_strandGenSeq_congr θ o (M.afterCross_comm h)
      (wordWeight_cross_cross_comm θ o h)
  | dot_dot_comm M p q =>
    exact orientedRepFree_strandGenSeq_congr θ o rfl (by simp [mul_comm])
  | cross_dot_far_comm M k p h h' =>
    refine orientedRepFree_strandGenSeq_congr θ o rfl ((wordWeight_dot_cross θ o p).trans ?_)
    rw [adjSwap_apply_of_ne k h h']
  | dot_slide_left M k | dot_slide_right M k =>
    exact orientedRepFree_strandGenSeq_congr θ o rfl
      ((wordWeight_dot_cross θ o _).trans (by simp only [adjSwap_adjLeft, adjSwap_adjRight]))
  | bigon_far M k i j h hij hadj =>
    rw [orientedRepFree_cross_cross θ ho h, orientedRepFree_strandGenSeq]
    simp [pairPoly, hadj]
  | braid M k h =>
    exact orientedRepFree_strandGenSeq_congr θ o (M.afterCross_braid k) (wordWeight_braid θ o k)

/-- The action of the free algebra satisfies the relations with parameters. -/
theorem orientedRepFree_eq_of_explicitConRel (hP : ∀ i, P.blackStrands i ≤ 1)
    (ho : IsOrientation P o) {x y : KLRWFreeAlg S P} (h : KLRWExplicitConRel θ x y) :
    orientedRepFree θ o x = orientedRepFree θ o y := by
  have hbraid (k : Fin (P.numStrands - 2)) : braidLeft k ≠ braidRight k := by simp [Fin.ext_iff]
  cases h with
  | bigon_same M k i h | dot_cross_left M k i h | dot_cross_right M k i h =>
    exact (M.not_sameBlack hP k i h).elim
  | bigon_adjacent M k i j hij h =>
    rw [orientedRepFree_cross_cross θ ho h, map_add, map_smul, map_smul,
      orientedRepFree_strandGenSeq, orientedRepFree_strandGenSeq]
    simp [pairPoly, hij, h.1, h.2, dotWeight, Matrix.smul_single, MvPolynomial.smul_eq_C_mul,
      Matrix.single_add]
  | bigon_red_left M k m i h =>
    exact (orientedRepFree_cross_cross θ ho h).trans (orientedRepFree_smul_dotPow θ h.2 _ _).symm
  | bigon_red_right M k m i h =>
    exact (orientedRepFree_cross_cross θ ho h).trans (orientedRepFree_smul_dotPow θ h.1 _ _).symm
  | braid_adjacent M k i j h =>
    exact (hbraid k (M.strandSeq_injective hP (h.2.1.trans h.2.2.2.symm))).elim
  | braid_red M k m i h =>
    exact (hbraid k (M.strandSeq_injective hP (h.1.trans h.2.2.symm))).elim

/-- The KLRW relations hold in the action of the free algebra. -/
theorem klrwRel_le_ker_orientedRepFree (hP : ∀ i, P.blackStrands i ≤ 1)
    (ho : IsOrientation P o) :
    klrwRel θ P ≤ RingCon.ker (orientedRepFree θ o (P := P)).toRingHom :=
  RingCon.ringConGen_le.2 fun _ _ h => (RingCon.ker_apply _).2 <|
    h.elim (orientedRepFree_eq_of_implicitConRel θ ho)
      (orientedRepFree_eq_of_explicitConRel θ hP ho)

end Free

variable {o}

/-- **The oriented polynomial representation** of a KLRW algebra without repeated black strands:
a generator from `M` to `N` acts by its weight in the entry `(N, M)` of a matrix over the
polynomials in the dots, indexed by the objects. -/
noncomputable def orientedRep (hP : ∀ i, P.blackStrands i ≤ 1) (ho : IsOrientation P o) :
    KLRWAlg θ P →ₐ[S] Matrix (KLRWObject P) (KLRWObject P) (MvPolynomial V S) :=
  (klrwRel θ P).liftₐ (orientedRepFree θ o) (klrwRel_le_ker_orientedRepFree θ hP ho)

/-- A word from `M` acts by its weight in the entry of its end and `M`. -/
theorem orientedRep_wordMorph (hP : ∀ i, P.blackStrands i ≤ 1) (ho : IsOrientation P o)
    (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    orientedRep θ hP ho (wordMorph θ M ops) =
      Matrix.single (strandGenSeqEnd M ops) M (wordWeight θ o M ops) :=
  orientedRepFree_strandGenSeq θ o M ops

/-- The idempotent of an object acts by the diagonal matrix unit. -/
lemma orientedRep_idemMorph (hP : ∀ i, P.blackStrands i ≤ 1) (ho : IsOrientation P o)
    (M : KLRWObject P) : orientedRep θ hP ho (idemMorph θ M) = Matrix.single M M 1 :=
  (congrArg _ (wordMorph_nil θ M).symm).trans (orientedRep_wordMorph θ hP ho M [])

/-- A morphism from `M` to `N` acts by a matrix with one entry, at `(N, M)`. -/
theorem orientedRep_eq_single_of_mem (hP : ∀ i, P.blackStrands i ≤ 1) (ho : IsOrientation P o)
    {M N : KLRWObject P} {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ M N) :
    orientedRep θ hP ho x = Matrix.single N M (orientedRep θ hP ho x N M) := by
  conv_lhs => rw [← (mem_klrwHom_iff x).1 hx, ← wordMorph_nil, ← wordMorph_nil, map_mul, map_mul,
    orientedRep_wordMorph, orientedRep_wordMorph]
  simp [Matrix.single_mul_mul_single]

end KLRW
