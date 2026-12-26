/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.ForMathlib.GradedCoefficients
public import KLRW.Grading.ParameterDegree
public import KLRW.Grading.Relations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # The gradings of the KLRW algebra that rescale the parameters

Let the coefficients form a graded commutative ring `S`, with components `ℛ n`, and let the
generators of the KLRW algebra have the degrees given by weights `w`
(`KLRW/Grading/ParameterDegree.lean`). If the parameters `θ` are homogeneous of the degrees
`w.paramDegree`, the relations are homogeneous for the *total degree*, the sum of the degrees of
the coefficient and of the generators. So the KLRW algebra is a graded ring, whose components are
additive subgroups: multiplication by a coefficient of degree `m` raises the degree by `m`.

The main example is a polynomial ring `S = k[x_i]` whose variables have degrees `v i`, with
`ℛ = MvPolynomial.weightedHomogeneousSubmodule k v`. For the universal parameters these are the
gradings of LePage–Shende (arXiv:2505.00327v1, Section 2, "Gradings") with integral degrees; their
`u`-grading has half-integral degrees, and here it appears after doubling.

The case analysis over the relations repeats the one of `KLRW/Grading/Relations.lean`. The
`q`-grading, defined there first, has coefficients of degree `0` and components that are
submodules, and it is stated with other degrees on the free algebra. The `q`-grading of the KLRW
algebra is the total grading for the weights `GeneratorWeights.qWeights`
(`KLRW/Grading/QWeights.lean`).

## Main definitions

* `KLRW.KLRWParams.IsHomogeneous ℛ w θ`: the parameters have the degrees `w.paramDegree`.
* `KLRW.KLRWAlg.totalGrading ℛ w θ P n`: the elements of total degree `n` of the KLRW algebra.
* `KLRW.KLRWAlg.totalGradedRing`: the KLRW algebra is a graded ring for the total degree.

## Main statements

* `KLRW.univParams_isHomogeneous`: the universal parameters are homogeneous, for all weights `w`,
  if each variable has the degree of its parameter.
* `KLRW.KLRWImplicitConRel.isTotalRelPair`, `KLRW.KLRWExplicitConRel.isTotalRelPair`: the relations
  are homogeneous for the total degree.
* `KLRW.KLRWAlg.wordMorph_mem_totalGrading`, `KLRW.KLRWAlg.smul_mem_totalGrading`: the total
  degrees of words and of multiples.
-/

@[expose] public section

noncomputable section

namespace KLRW

open FreeAlgebra

variable {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} {numRed : ℕ} {S τ : Type*} [CommRing S]
  [SetLike τ S]

/-- The parameters `θ` are homogeneous for the weights `w` of the generators and the grading `ℛ` of
the coefficients: every parameter has the degree `w.paramDegree` that makes the relations of the
KLRW algebra homogeneous. -/
structure KLRWParams.IsHomogeneous (ℛ : ℤ → τ) (w : GeneratorWeights V) (θ : KLRWParams S Γ) :
    Prop where
  /-- The degree of `r i` is that of a crossing and a dot, for strands labeled `i`. -/
  r (i : V) : θ.r i ∈ ℛ (w.paramDegree (Γ := Γ) (.r i))
  /-- The degree of `t (i, j)` is that of two crossings, minus that of a dot. -/
  t (d : Γ.Dart) : θ.t d ∈ ℛ (w.paramDegree (.t d))
  /-- The degree of `u i` is that of two crossings, minus that of a dot. -/
  u (i : V) : θ.u i ∈ ℛ (w.paramDegree (Γ := Γ) (.u i))

omit [DecidableEq V] in
/-- The universal parameters are homogeneous for all weights, if each variable has the degree of
its parameter. -/
theorem univParams_isHomogeneous {k : Type*} [CommRing k] (w : GeneratorWeights V) :
    (univParams k Γ).IsHomogeneous (MvPolynomial.weightedHomogeneousSubmodule k w.paramDegree) w :=
  ⟨fun _ => MvPolynomial.isWeightedHomogeneous_X _ _ _,
    fun _ => MvPolynomial.isWeightedHomogeneous_X _ _ _,
    fun _ => MvPolynomial.isWeightedHomogeneous_X _ _ _⟩

variable [Fintype V] [DecidableRel Γ.Adj] {P : KLRWStructure Γ numRed} (ℛ : ℤ → τ)
  (w : GeneratorWeights V)

variable (P) in
/-- The elements of total degree `n` of the free algebra on the generators of the KLRW algebra. -/
abbrev totalHomogeneousFree (n : ℤ) : AddSubgroup (KLRWFreeAlg S P) :=
  totalHomogeneous ℛ w.generatorDegree n

section Relations

variable {ℛ w} [SetLike.GradedMonoid ℛ]

/-! ## Words and the relations -/

/-- A generator has its total degree. -/
lemma ι_mem_totalHomogeneousFree (g : StrandGenerator P) :
    ι S g ∈ totalHomogeneousFree P ℛ w (w.generatorDegree g) :=
  ι_mem_totalHomogeneous g

/-- A word has the total degree of its generators. -/
lemma strandGenSeq_mem_totalHomogeneousFree (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    strandGenSeq S M ops ∈ totalHomogeneousFree P ℛ w (w.wordDegree M ops) := by
  induction ops with
  | nil => exact ι_mem_totalHomogeneousFree (StrandGenerator.mk M .idem)
  | cons op ops ih =>
    have h := mul_mem_totalHomogeneous
      (ι_mem_totalHomogeneousFree (StrandGenerator.mk (strandGenSeqEnd M ops) op)) ih
    exact h

/-- A word has the total degree `n` if its generators do. -/
lemma strandGenSeq_mem_totalHomogeneousFree_of_eq {M : KLRWObject P} {ops : List (StrandGenOp P)}
    {n : ℤ} (h : w.wordDegree M ops = n) :
    strandGenSeq S M ops ∈ totalHomogeneousFree P ℛ w n :=
  h ▸ strandGenSeq_mem_totalHomogeneousFree M ops

/-- A multiple of a word by a homogeneous coefficient has the sum of the degrees. -/
lemma smul_strandGenSeq_mem_totalHomogeneousFree {M : KLRWObject P} {ops : List (StrandGenOp P)}
    {m n : ℤ} {c : S} (hc : c ∈ ℛ m)
    (h : m + w.wordDegree M ops = n) :
    c • strandGenSeq S M ops ∈ totalHomogeneousFree P ℛ w n :=
  h ▸ smul_mem_totalHomogeneous hc
    (strandGenSeq_mem_totalHomogeneousFree M ops)

variable (ℛ w) in
/-- The pair `(x, y)` is a homogeneous relation of the KLRW algebra for the total degree. -/
abbrev IsTotalRelPair (θ : KLRWParams S Γ)
    (x y : KLRWFreeAlg S P) : Prop :=
  IsTotalHomogeneousRelPair ℛ w.generatorDegree
    (klrwRel θ P) x y

variable (θ : KLRWParams S Γ) (M : KLRWObject P)

/-- Two words of the same degree form a homogeneous relation. -/
lemma isTotalRelPair_strandGenSeq {ops ops' : List (StrandGenOp P)}
    (h : w.wordDegree M ops = w.wordDegree M ops') :
    IsTotalRelPair ℛ w θ (strandGenSeq _ M ops) (strandGenSeq _ M ops') :=
  .of_mem (strandGenSeq_mem_totalHomogeneousFree M _) (strandGenSeq_mem_totalHomogeneousFree M _) h

/-- Two words form a homogeneous relation if the first one is zero in the KLRW algebra. -/
lemma isTotalRelPair_strandGenSeq_of_eq_zero {ops ops' : List (StrandGenOp P)}
    (h : wordMorph θ M ops = 0) :
    IsTotalRelPair ℛ w θ (strandGenSeq _ M ops) (strandGenSeq _ M ops') :=
  ⟨_, _, strandGenSeq_mem_totalHomogeneousFree M _, strandGenSeq_mem_totalHomogeneousFree M _,
    .inr h⟩

/-- The two sides of a relation that slides a dot through a crossing form a homogeneous relation. -/
lemma isTotalRelPair_dot_cross (l : Fin (P.numStrands - 1)) {p q : Fin P.numStrands}
    (h : adjSwap l p = q) :
    IsTotalRelPair ℛ w θ (strandGenSeq _ M [.dot p, .cross l])
      (strandGenSeq _ M [.cross l, .dot q]) :=
  isTotalRelPair_strandGenSeq θ M (h ▸ w.wordDegree_dot_cross M l p)

/-- The two sides of the braid relation without correction term form a homogeneous relation:
they have the same degree, or the left side is zero. -/
lemma isTotalRelPair_braid (l : Fin (P.numStrands - 2)) :
    IsTotalRelPair ℛ w θ
      (strandGenSeq _ M [.cross (braidCrossLeft l), .cross (braidCrossRight l),
        .cross (braidCrossLeft l)])
      (strandGenSeq _ M [.cross (braidCrossRight l), .cross (braidCrossLeft l),
        .cross (braidCrossRight l)]) := by
  by_cases h : (M.afterCross (braidCrossLeft l)).BothRed (braidCrossRight l)
  · exact isTotalRelPair_strandGenSeq_of_eq_zero θ M (wordMorph_braid_eq_zero θ h)
  · exact isTotalRelPair_strandGenSeq θ M (w.wordDegree_braid M h)

/-- The two sides of a relation without parameters form a homogeneous relation. -/
theorem KLRWImplicitConRel.isTotalRelPair {x y : KLRWFreeAlg S P}
    (h : KLRWImplicitConRel x y) : IsTotalRelPair ℛ w θ x y := by
  cases h with
  | dot_on_red M p _ | cross_two_red M p _ =>
    exact .of_mem (strandGenSeq_mem_totalHomogeneousFree M _) (zero_mem _) rfl
  | bad_comp f g _ =>
    exact .of_mem (mul_mem_totalHomogeneous (ι_mem_totalHomogeneousFree g)
      (ι_mem_totalHomogeneousFree f)) (zero_mem _) rfl
  | idem_left M f _ =>
    exact .of_mem (mul_mem_totalHomogeneous (ι_mem_totalHomogeneousFree _)
      (ι_mem_totalHomogeneousFree f)) (ι_mem_totalHomogeneousFree f) (zero_add _)
  | idem_right M f _ =>
    exact .of_mem (mul_mem_totalHomogeneous (ι_mem_totalHomogeneousFree f)
      (ι_mem_totalHomogeneousFree _)) (ι_mem_totalHomogeneousFree f) (add_zero _)
  | id_sum =>
    exact .of_mem (sum_mem fun M _ => ι_mem_totalHomogeneousFree (StrandGenerator.mk M .idem))
      one_mem_totalHomogeneous rfl
  | cross_cross_comm M k l h =>
    exact isTotalRelPair_strandGenSeq θ M (w.wordDegree_cross_cross_comm M h)
  | dot_dot_comm M p q => exact isTotalRelPair_strandGenSeq θ M (by simp [add_comm])
  | cross_dot_far_comm M k p hl hr =>
    exact isTotalRelPair_dot_cross θ M k (adjSwap_apply_of_ne k hl hr)
  | dot_slide_left M k _ => exact isTotalRelPair_dot_cross θ M k (adjSwap_adjLeft k)
  | dot_slide_right M k _ => exact isTotalRelPair_dot_cross θ M k (adjSwap_adjRight k)
  | bigon_far M k i j h hij hadj =>
    refine isTotalRelPair_strandGenSeq θ M ?_
    rw [w.wordDegree_bigon, w.moveDegree_cross, h.1, h.2,
      w.crossDegree_black_black_of_not_adj P hij hadj, mul_zero, w.wordDegree_nil]
  | braid M k _ => exact isTotalRelPair_braid θ M k

variable {θ}

/-- The two sides of the bigon of two black strands with adjacent labels form a homogeneous
relation. -/
lemma KLRWParams.IsHomogeneous.isTotalRelPair_bigon_adjacent (hθ : θ.IsHomogeneous ℛ w)
    {l : Fin (P.numStrands - 1)} {i j : V} (hij : Γ.Adj i j)
    (h : M.AtCross l (.black i) (.black j)) :
    IsTotalRelPair ℛ w θ (strandGenSeq _ M [.cross l, .cross l])
      (θ.t ⟨(i, j), hij⟩ • strandGenSeq _ M [.dot (adjLeft l)] +
        θ.t ⟨(j, i), hij.symm⟩ • strandGenSeq _ M [.dot (adjRight l)]) := by
  refine .of_mem (strandGenSeq_mem_totalHomogeneousFree M _)
    (add_mem (smul_strandGenSeq_mem_totalHomogeneousFree (hθ.t _) ?_)
      (smul_strandGenSeq_mem_totalHomogeneousFree (hθ.t _) ?_)) (w.wordDegree_bigon M l)
  · simp [GeneratorWeights.paramDegree, h.1, h.2, w.crossDegree_black_black_of_adj P hij]
  · simp [GeneratorWeights.paramDegree, h.1, h.2, w.crossDegree_black_black_of_adj P hij,
      w.cross_comm j i]

/-- The two sides of the bigon of a red strand `m` and a black strand `i` form a homogeneous
relation. -/
lemma KLRWParams.IsHomogeneous.isTotalRelPair_bigon_red (hθ : θ.IsHomogeneous ℛ w)
    {l : Fin (P.numStrands - 1)} {p : Fin P.numStrands} {m : Fin numRed} {i : V}
    (h : w.moveDegree M (.cross l) = P.redStrands m i * w.red i)
    (hp : M.strandSeq p = .black i) :
    IsTotalRelPair ℛ w θ (strandGenSeq _ M [.cross l, .cross l])
      (θ.u i ^ P.redStrands m i • dotPow _ M p (P.redStrands m i)) := by
  refine .of_mem (strandGenSeq_mem_totalHomogeneousFree M _)
    (smul_strandGenSeq_mem_totalHomogeneousFree (SetLike.pow_mem_graded _ (hθ.u i)) rfl) ?_
  rw [w.wordDegree_bigon, h, ← List.map_replicate, w.wordDegree_map_dot]
  simp only [hp, List.map_replicate, List.sum_replicate, nsmul_eq_mul, w.dotDegree_black,
    GeneratorWeights.paramDegree]
  ring

/-- The correction term `r i * u i ^ n • Σ_{a < n} y_p^a y_q^(n-1-a)` of the braid relation around
a red strand is homogeneous, of degree `2 n * w.red i + w.cross i i`. For `n = 0` it is zero. -/
lemma KLRWParams.IsHomogeneous.sum_dotMonomial_mem (hθ : θ.IsHomogeneous ℛ w) {i : V}
    {p q : Fin P.numStrands} (hp : M.strandSeq p = .black i) (hq : M.strandSeq q = .black i)
    (n : ℕ) :
    (θ.r i * θ.u i ^ n) • ∑ a ∈ Finset.range n, dotMonomial _ M p a q (n - 1 - a) ∈
      totalHomogeneousFree P ℛ w (2 * (n * w.red i) + w.cross i i) := by
  rw [Finset.smul_sum]
  refine sum_mem fun a ha => smul_strandGenSeq_mem_totalHomogeneousFree
    (SetLike.mul_mem_graded (hθ.r i) (SetLike.pow_mem_graded n (hθ.u i))) ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 ha)
  rw [show a + b + 1 - 1 - a = b by omega, ← List.map_replicate, ← List.map_replicate,
    ← List.map_append, w.wordDegree_map_dot]
  simp only [hp, hq, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul, w.dotDegree_black, GeneratorWeights.paramDegree]
  push_cast
  ring

/-- The difference of the two sides of a braid relation with outer strands black `i` is
homogeneous. -/
lemma strandGenSeq_braid_sub_mem {l : Fin (P.numStrands - 2)} {i : V} {d : StrandData V numRed}
    (h : M.AtBraid l (.black i) d (.black i)) :
    strandGenSeq S M [.cross (braidCrossLeft l), .cross (braidCrossRight l),
        .cross (braidCrossLeft l)] -
      strandGenSeq _ M [.cross (braidCrossRight l), .cross (braidCrossLeft l),
        .cross (braidCrossRight l)] ∈
      totalHomogeneousFree P ℛ w (2 * w.crossDegree P (.black i) d + w.cross i i) := by
  have hM := M.not_bothRed_afterCross_braidCrossLeft h.1
  have hd := w.wordDegree_braid_of_black M h
  exact sub_mem (strandGenSeq_mem_totalHomogeneousFree_of_eq hd)
    (strandGenSeq_mem_totalHomogeneousFree_of_eq ((w.wordDegree_braid M hM).symm.trans hd))

/-- A dot after a crossing of two black strands labeled `i` has the degree of the parameter
`r i`. -/
lemma strandGenSeq_dot_cross_mem_totalHomogeneousFree {l : Fin (P.numStrands - 1)} {i : V}
    (h : M.SameBlack l i) {p : Fin P.numStrands} (hp : M.strandSeq (adjSwap l p) = .black i) :
    strandGenSeq S M [.dot p, .cross l] ∈
      totalHomogeneousFree P ℛ w (w.paramDegree (Γ := Γ) (.r i)) :=
  strandGenSeq_mem_totalHomogeneousFree_of_eq (w.wordDegree_dot_cross_of_sameBlack M h hp)

/-- A dot before a crossing of two black strands labeled `i` has the degree of the parameter
`r i`. -/
lemma strandGenSeq_cross_dot_mem_totalHomogeneousFree {l : Fin (P.numStrands - 1)} {i : V}
    (h : M.SameBlack l i) {p : Fin P.numStrands} (hp : M.strandSeq p = .black i) :
    strandGenSeq S M [.cross l, .dot p] ∈
      totalHomogeneousFree P ℛ w (w.paramDegree (Γ := Γ) (.r i)) :=
  strandGenSeq_mem_totalHomogeneousFree_of_eq (w.wordDegree_cross_dot_of_sameBlack M h hp)

/-- The two sides of a relation with homogeneous parameters form a homogeneous relation. -/
theorem KLRWExplicitConRel.isTotalRelPair (hθ : θ.IsHomogeneous ℛ w)
    {x y : KLRWFreeAlg S P} (h : KLRWExplicitConRel θ x y) :
    IsTotalRelPair ℛ w θ x y := by
  cases h with
  | bigon_same M k i _ =>
    exact .of_mem (strandGenSeq_mem_totalHomogeneousFree M _) (zero_mem _) rfl
  | bigon_adjacent M k i j hij h => exact hθ.isTotalRelPair_bigon_adjacent M hij h
  | bigon_red_left M k m i h => exact hθ.isTotalRelPair_bigon_red M (by simp [h.1, h.2]) h.2
  | bigon_red_right M k m i h => exact hθ.isTotalRelPair_bigon_red M (by simp [h.1, h.2]) h.1
  | braid_adjacent M k i j h =>
    refine .of_mem (strandGenSeq_braid_sub_mem M h.2)
      (smul_strandGenSeq_mem_totalHomogeneousFree (SetLike.mul_mem_graded (hθ.r i) (hθ.t _)) rfl) ?_
    simp only [GeneratorWeights.paramDegree, w.crossDegree_black_black_of_adj P h.1,
      w.wordDegree_nil]
    ring
  | braid_red M k m i h =>
    exact .of_mem (strandGenSeq_braid_sub_mem M h) (hθ.sum_dotMonomial_mem M h.1 h.2.2 _) rfl
  | dot_cross_left M k i h =>
    exact .of_mem (sub_mem
      (strandGenSeq_dot_cross_mem_totalHomogeneousFree M h (by rw [adjSwap_adjLeft, h.2]))
      (strandGenSeq_cross_dot_mem_totalHomogeneousFree M h h.2))
      (smul_strandGenSeq_mem_totalHomogeneousFree (hθ.r i) (add_zero _)) rfl
  | dot_cross_right M k i h =>
    exact .of_mem (sub_mem
      (strandGenSeq_cross_dot_mem_totalHomogeneousFree M h h.1)
      (strandGenSeq_dot_cross_mem_totalHomogeneousFree M h (by rw [adjSwap_adjRight, h.1])))
      (smul_strandGenSeq_mem_totalHomogeneousFree (hθ.r i) (add_zero _)) rfl

end Relations

/-! ## The grading -/

namespace KLRWAlg

/-- The elements of total degree `n` of the KLRW algebra, when the coefficients have the grading `ℛ`
and the generators the degrees given by `w`: the sums of images of products of a homogeneous
coefficient and generators whose degrees add up to `n`. -/
def totalGrading (ℛ : ℤ → τ) (w : GeneratorWeights V) (θ : KLRWParams S Γ)
    (P : KLRWStructure Γ numRed) (n : ℤ) : AddSubgroup (KLRWAlg θ P) :=
  quotientTotalGrading ℛ w.generatorDegree
    (fun x y => KLRWImplicitConRel x y ∨ KLRWExplicitConRel θ x y) n

variable {ℛ w} {θ : KLRWParams S Γ}

variable (P) in
/-- If the parameters are homogeneous, the KLRW algebra is a graded ring for the total degree. -/
abbrev totalGradedRing [AddSubmonoidClass τ S] [GradedRing ℛ] (hθ : θ.IsHomogeneous ℛ w) :
    GradedRing (totalGrading ℛ w θ P) :=
  quotientTotalGradedRing _ _ _ fun _ _ h => h.elim (·.isTotalRelPair θ) (·.isTotalRelPair hθ)

lemma mk'_mem_totalGrading {n : ℤ} {x : KLRWFreeAlg S P}
    (hx : x ∈ totalHomogeneousFree P ℛ w n) : (klrwRel θ P).mk' x ∈ totalGrading ℛ w θ P n :=
  mk'_mem_quotientTotalGrading hx

variable [SetLike.GradedMonoid ℛ]

instance : SetLike.GradedMonoid (totalGrading ℛ w θ P) :=
  quotientTotalGrading.gradedMonoid

/-- A word has the total degree of its generators. -/
theorem wordMorph_mem_totalGrading (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    wordMorph θ M ops ∈ totalGrading ℛ w θ P (w.wordDegree M ops) :=
  mk'_mem_totalGrading (strandGenSeq_mem_totalHomogeneousFree M ops)

/-- The idempotents have total degree `0`. -/
theorem idemMorph_mem_totalGrading (X : KLRWObject P) :
    idemMorph θ X ∈ totalGrading ℛ w θ P 0 :=
  wordMorph_mem_totalGrading X []

/-- The degree of a multiple by a homogeneous coefficient is the sum of the degrees. -/
theorem smul_mem_totalGrading {m n : ℤ} {c : S} {a : KLRWAlg θ P}
    (hc : c ∈ ℛ m) (ha : a ∈ totalGrading ℛ w θ P n) :
    c • a ∈ totalGrading ℛ w θ P (m + n) := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact mk'_mem_totalGrading
    (smul_mem_totalHomogeneous hc hx)

end KLRWAlg

end KLRW
