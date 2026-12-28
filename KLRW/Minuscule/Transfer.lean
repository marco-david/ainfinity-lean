/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.Basic

/-! # Ideals of the KLRW algebra and the relations at a crossing

Let `A` be the KLRW algebra and `f` the violated idempotent. Each relation of `A` at a crossing `k`
or a braid of an object `M` expresses the idempotent `e_M`, or a dot on `M`, by words that start
with a crossing. So `e_M` or the dot lies in an ideal if certain elements at the crossed object do.

The lemmas are proved for left ideals. Let `J'` be a left ideal at the crossed object and `J` a left
ideal at `M`, such that right multiplication by the crossing `k` of `M` maps `J'` into `J`. The
names contain `mem_leftIdeal`. The versions for a two-sided ideal `I` are the case `J = J' = I`.

## Main statements

* `KLRW.idemMorph_mem_leftIdeal_of_isFarCross`, `KLRW.idemMorph_mem_of_isFarCross`: `e_M` lies in
  the ideal if the idempotent of the object after a far crossing does.
* `KLRW.idemMorph_mem_leftIdeal_of_sameBlack`, `KLRW.idemMorph_mem_of_sameBlack`: the nilHecke
  relations.
* `KLRW.idemMorph_mem_leftIdeal_of_braidAdjacent`, `KLRW.idemMorph_mem_of_braidAdjacent`: the braid
  relation.
* `KLRW.idemMorph_mem_span_violatedIdem_of_color_last_eq_black`: if the last strand of `Y` is black,
  then `e_Y ∈ A f A`.
* `KLRW.idemMorph_mem_span_violatedIdem_of_forall_lt`: if a black strand crosses every strand to
  its left with trivial bigon relation, then `e_M ∈ A f A` (for all parameters).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}

/-! ## Ideals of the KLRW algebra -/

section Ideals

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}
variable {I : TwoSidedIdeal (KLRWAlg θ P)} {J : Ideal (KLRWAlg θ P)} {M : KLRWObject P}

/-- A unit scalar does not affect membership in a left ideal. -/
lemma mem_leftIdeal_of_isUnit_smul_mem {c : S} (hc : IsUnit c) {x : KLRWAlg θ P}
    (h : c • x ∈ J) : x ∈ J :=
  ((J.restrictScalars S).smul_mem_iff_of_isUnit hc).1 h

/-- A word lies in a left ideal if its part next to the source does. -/
lemma wordMorph_append_mem_leftIdeal (pre mid : List (StrandGenOp P))
    (h : wordMorph θ M mid ∈ J) : wordMorph θ M (pre ++ mid) ∈ J := by
  rw [wordMorph_append]
  exact J.mul_mem_left _ h

variable (I) in
/-- Right multiplication preserves the left ideal of a two-sided ideal. -/
lemma mul_mem_asIdeal (a : KLRWAlg θ P) : ∀ x ∈ I.asIdeal, x * a ∈ I.asIdeal := fun _ hx =>
  TwoSidedIdeal.mem_asIdeal.2
    (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mem_asIdeal.1 hx))

/-- If the multiple `c • x` of an element `x` by a unit `c` of the ring of coefficients lies in a
two-sided ideal, then so does `x`. Stated for the ideals of a KLRW algebra, the case used here. -/
lemma _root_.TwoSidedIdeal.mem_of_isUnit_smul_mem {c : S} (hc : IsUnit c) {x : KLRWAlg θ P}
    (h : c • x ∈ I) : x ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1
    (mem_leftIdeal_of_isUnit_smul_mem hc (TwoSidedIdeal.mem_asIdeal.2 h))

@[deprecated (since := "2026-12-28")]
alias mem_of_isUnit_smul_mem := TwoSidedIdeal.mem_of_isUnit_smul_mem

/-- A word lies in a two-sided ideal if a word in the middle of it does. -/
lemma wordMorph_append_append_mem (pre mid post : List (StrandGenOp P))
    (h : wordMorph θ (strandGenSeqEnd M post) mid ∈ I) :
    wordMorph θ M (pre ++ mid ++ post) ∈ I := by
  rw [wordMorph_append_append]
  exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ h)

/-- The idempotent of a violated object lies in the two-sided ideal of the violated
idempotent. -/
lemma idemMorph_mem_span_violatedIdem_of_isViolated (hM : IsViolated M) :
    idemMorph θ M ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  rw [← idemMorph_mul_violatedIdem_of_isViolated hM]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl)

end Ideals

section LastStrand

variable {S : Type*} [CommRing S] {numRed : ℕ} {P : KLRWStructure Γ numRed}
  {θ : KLRWParams S Γ} {Y : KLRWObject P} {ℓ : Fin P.numStrands}

open KLRWObject in
/-- If the last strand of `Y` is black, the idempotent of `Y` lies in the ideal of the violated
idempotent. -/
theorem idemMorph_mem_span_violatedIdem_of_color_last_eq_black (hℓ : ℓ.val + 1 = P.numStrands)
    (hY : (Y.strandSeq ℓ).color = .black) :
    idemMorph θ Y ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  refine idemMorph_mem_span_violatedIdem_of_isViolated (.inl (by_contra fun h => ?_))
  exact absurd (hY.symm.trans (not_isRightViolated_iff.1 h ℓ hℓ)) (by decide)

end LastStrand

variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}

/-! ## Transfer along one relation, for left ideals

Let `J` and `J'` be left ideals such that right multiplication by the crossing `k` of `M` maps `J'`
into `J`. Each lemma uses one relation at a crossing or a braid of `M` to show that `e_M`, or a dot
on `M`, lies in `J`. -/

section LeftIdeal

variable {J J' : Ideal (KLRWAlg θ P)} {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- If right multiplication by the crossing `k` of `M` maps the left ideal `J'` into `J`, then a
word that starts with this crossing lies in `J` if a word in the middle, directly after the
crossing, lies in `J'`. -/
lemma wordMorph_append_append_cross_mem_leftIdeal
    (hJ : ∀ x ∈ J', x * wordMorph θ M [.cross k] ∈ J) (pre mid : List (StrandGenOp P))
    (h : wordMorph θ (M.afterCross k) mid ∈ J') : wordMorph θ M (pre ++ mid ++ [.cross k]) ∈ J := by
  rw [wordMorph_append]
  exact hJ _ (wordMorph_append_mem_leftIdeal pre mid h)

/-- If the square of the crossing `k` of `M` is the identity, then `e_M ∈ J` if the idempotent of
the crossed object lies in `J'`. -/
lemma idemMorph_mem_leftIdeal_of_bigon_eq (hJ : ∀ x ∈ J', x * wordMorph θ M [.cross k] ∈ J)
    (hk : wordMorph θ M [.cross k, .cross k] = wordMorph θ M [])
    (h : idemMorph θ (M.afterCross k) ∈ J') : idemMorph θ M ∈ J := by
  rw [← wordMorph_nil, ← hk]
  exact wordMorph_append_append_cross_mem_leftIdeal hJ [.cross k] [] h

/-- A far crossing is invertible, so `e_M ∈ J` if the crossed object has its idempotent in `J'`. -/
lemma idemMorph_mem_leftIdeal_of_isFarCross (hJ : ∀ x ∈ J', x * wordMorph θ M [.cross k] ∈ J)
    (hk : M.IsFarCross k) (h : idemMorph θ (M.afterCross k) ∈ J') : idemMorph θ M ∈ J := by
  obtain ⟨i, j, hij, hne, hadj⟩ := hk
  exact idemMorph_mem_leftIdeal_of_bigon_eq hJ (wordMorph_bigon_far θ hij hne hadj) h

/-- The red analogue of `idemMorph_mem_leftIdeal_of_isFarCross`: the crossing of a red strand and a
black strand whose label pairs to zero with the red weight is invertible. -/
lemma idemMorph_mem_leftIdeal_of_atCross_red (hJ : ∀ x ∈ J', x * wordMorph θ M [.cross k] ∈ J)
    {m : Fin numRed} {j : V} (hk : M.AtCross k (.red m) (.black j)) (hm : P.redStrands m j = 0)
    (h : idemMorph θ (M.afterCross k) ∈ J') : idemMorph θ M ∈ J := by
  refine idemMorph_mem_leftIdeal_of_bigon_eq hJ ?_ h
  rw [wordMorph_bigon_red_left θ hk, hm, pow_zero, one_smul, List.replicate_zero]

/-- The dot on the right strand of a far crossing is conjugate to the dot on the left strand of
the crossed object. -/
lemma wordMorph_dot_adjRight_eq_of_isFarCross (hk : M.IsFarCross k) :
    wordMorph θ M [.dot (adjRight k)] =
      wordMorph θ M [.cross k, .dot (adjLeft k), .cross k] := by
  have hslide := wordMorph_dot_slide_right θ hk.afterCross.not_sameBlack
  obtain ⟨i, j, hij, hne, hadj⟩ := hk
  rw [← wordMorph_mul_idemMorph, ← wordMorph_nil, ← wordMorph_bigon_far θ hij hne hadj,
    wordMorph_mul_wordMorph θ M M (by simp)]
  change wordMorph θ M ([.dot (adjRight k), .cross k] ++ [.cross k]) =
    wordMorph θ M ([.cross k, .dot (adjLeft k)] ++ [.cross k])
  rw [wordMorph_append, wordMorph_append]
  exact congrArg (· * _) hslide

/-- At a far crossing, the dot on the right strand lies in `J` if the dot on the left strand of the
crossed object lies in `J'`. -/
lemma wordMorph_dot_mem_leftIdeal_of_isFarCross
    (hJ : ∀ x ∈ J', x * wordMorph θ M [.cross k] ∈ J) (hk : M.IsFarCross k)
    (h : wordMorph θ (M.afterCross k) [.dot (adjLeft k)] ∈ J') :
    wordMorph θ M [.dot (adjRight k)] ∈ J := by
  rw [wordMorph_dot_adjRight_eq_of_isFarCross hk]
  exact wordMorph_append_append_cross_mem_leftIdeal hJ [.cross k] [.dot (adjLeft k)] h

/-- At a crossing of black strands with adjacent labels, the bigon relation expresses the dot on
the right strand by the dot on the left strand and a word through the crossed object. -/
lemma wordMorph_dot_mem_leftIdeal_of_adj (hJ : ∀ x ∈ J', x * wordMorph θ M [.cross k] ∈ J)
    (ht : ∀ d, IsUnit (θ.t d)) {i j : V} (hij : Γ.Adj i j) (hk : M.AtCross k (.black i) (.black j))
    (h : idemMorph θ (M.afterCross k) ∈ J') (hdot : wordMorph θ M [.dot (adjLeft k)] ∈ J) :
    wordMorph θ M [.dot (adjRight k)] ∈ J := by
  refine mem_leftIdeal_of_isUnit_smul_mem (ht ⟨(j, i), hij.symm⟩) ?_
  rw [eq_sub_of_add_eq' (wordMorph_bigon_adjacent θ hij hk).symm]
  exact sub_mem (wordMorph_append_append_cross_mem_leftIdeal hJ [.cross k] [] h)
    (Submodule.smul_of_tower_mem _ _ hdot)

/-- At a crossing of a red strand and a black strand, the power of the dot in the bigon relation
lies in `J` if the idempotent of the crossed object lies in `J'`. -/
lemma wordMorph_replicate_dot_mem_leftIdeal_of_red
    (hJ : ∀ x ∈ J', x * wordMorph θ M [.cross k] ∈ J) (hu : ∀ i, IsUnit (θ.u i)) {m : Fin numRed}
    {j : V} (hk : M.AtCross k (.red m) (.black j)) (h : idemMorph θ (M.afterCross k) ∈ J') :
    wordMorph θ M (List.replicate (P.redStrands m j) (.dot (adjRight k))) ∈ J := by
  refine mem_leftIdeal_of_isUnit_smul_mem ((hu j).pow (P.redStrands m j)) ?_
  rw [← wordMorph_bigon_red_left θ hk]
  exact wordMorph_append_append_cross_mem_leftIdeal hJ [.cross k] [] h

/-- If the dot on the left one of two black strands with the same label lies in `J`, then so does
their crossing. The crossing does not change the object, so there is only one ideal `J`. -/
lemma wordMorph_cross_mem_leftIdeal_of_sameBlack
    (hJ : ∀ x ∈ J, x * wordMorph θ M [.cross k] ∈ J) (hr : ∀ i, IsUnit (θ.r i)) {j : V}
    (hk : M.SameBlack k j) (h : wordMorph θ M [.dot (adjLeft k)] ∈ J) :
    wordMorph θ M [.cross k] ∈ J := by
  have hend : strandGenSeqEnd M [.cross k] = M := M.afterCross_of_sameBlack hk
  have hrel := congrArg (· * wordMorph θ M [.cross k]) (wordMorph_dot_cross_right θ hk)
  simp only [sub_mul, smul_mul_assoc, wordMorph_mul_wordMorph θ M M hend, List.cons_append,
    List.nil_append] at hrel
  rw [wordMorph_cons, wordMorph_bigon_same θ hk, mul_zero] at hrel
  refine mem_leftIdeal_of_isUnit_smul_mem (hr j) ?_
  rw [← sub_eq_zero.1 hrel.symm]
  exact wordMorph_append_append_cross_mem_leftIdeal hJ [.cross k] [.dot (adjLeft k)]
    ((M.afterCross_of_sameBlack hk).symm ▸ h)

/-- The nilHecke relations: if the dot on the left one of two black strands with the same label
lies in `J`, then `e_M ∈ J`. -/
lemma idemMorph_mem_leftIdeal_of_sameBlack (hJ : ∀ x ∈ J, x * wordMorph θ M [.cross k] ∈ J)
    (hr : ∀ i, IsUnit (θ.r i)) {j : V} (hk : M.SameBlack k j)
    (h : wordMorph θ M [.dot (adjLeft k)] ∈ J) : idemMorph θ M ∈ J := by
  have hcross := wordMorph_cross_mem_leftIdeal_of_sameBlack hJ hr hk h
  refine mem_leftIdeal_of_isUnit_smul_mem (hr j) ?_
  rw [← wordMorph_nil, ← sub_eq_of_eq_add' (sub_eq_iff_eq_add.1
    (wordMorph_dot_cross_right θ hk).symm)]
  exact sub_mem (wordMorph_append_mem_leftIdeal [.cross k] [.dot (adjLeft k)] h)
    (wordMorph_append_mem_leftIdeal [.dot (adjRight k)] [.cross k] hcross)

/-- The braid relation of black strands `j`, `i`, `j` with adjacent labels expresses `e_M` by two
words, through the two objects reached by one crossing of the braid. -/
lemma idemMorph_mem_leftIdeal_of_braidAdjacent {b : Fin (P.numStrands - 2)}
    {J₁ J₂ : Ideal (KLRWAlg θ P)}
    (hJ₁ : ∀ x ∈ J₁, x * wordMorph θ M [.cross (braidCrossLeft b)] ∈ J)
    (hJ₂ : ∀ x ∈ J₂, x * wordMorph θ M [.cross (braidCrossRight b)] ∈ J)
    (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) {i j : V} (hb : M.BraidAdjacent b j i)
    (hleft : idemMorph θ (M.afterCross (braidCrossLeft b)) ∈ J₁)
    (hright : idemMorph θ (M.afterCross (braidCrossRight b)) ∈ J₂) : idemMorph θ M ∈ J := by
  refine mem_leftIdeal_of_isUnit_smul_mem ((hr j).mul (ht ⟨(j, i), hb.1⟩)) ?_
  rw [← wordMorph_nil, ← sub_eq_of_eq_add' (wordMorph_braid_adjacent' θ hb)]
  exact sub_mem
    (wordMorph_append_append_cross_mem_leftIdeal hJ₁ [.cross _, .cross _] [] hleft)
    (wordMorph_append_append_cross_mem_leftIdeal hJ₂ [.cross _, .cross _] [] hright)

end LeftIdeal

/-! ## Transfer along one relation, for two-sided ideals

Let `I` be a two-sided ideal. Each lemma uses one relation at a crossing or a braid of `M` to show
that `e_M`, or a dot on `M`, lies in `I`. -/

section Transfer

variable {I : TwoSidedIdeal (KLRWAlg θ P)} {M : KLRWObject P} {k : Fin (P.numStrands - 1)}

/-- A far crossing is invertible, so `e_M ∈ I` if the crossed object has its idempotent in
`I`. -/
lemma idemMorph_mem_of_isFarCross (hk : M.IsFarCross k)
    (h : idemMorph θ (M.afterCross k) ∈ I) : idemMorph θ M ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (idemMorph_mem_leftIdeal_of_isFarCross (mul_mem_asIdeal I _) hk
    (TwoSidedIdeal.mem_asIdeal.2 h))

/-- The red analogue of `idemMorph_mem_of_isFarCross`: the crossing of a red strand and a black
strand whose label pairs to zero with the red weight is invertible, so `e_M ∈ I` if the crossed
object has its idempotent in `I`. -/
lemma idemMorph_mem_of_atCross_red {m : Fin numRed} {j : V}
    (hk : M.AtCross k (.red m) (.black j)) (hm : P.redStrands m j = 0)
    (h : idemMorph θ (M.afterCross k) ∈ I) : idemMorph θ M ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (idemMorph_mem_leftIdeal_of_atCross_red (mul_mem_asIdeal I _) hk hm
    (TwoSidedIdeal.mem_asIdeal.2 h))

/-- At a far crossing, the dot on the right strand lies in `I` if the dot on the left strand of
the crossed object does. -/
lemma wordMorph_dot_mem_of_isFarCross (hk : M.IsFarCross k)
    (h : wordMorph θ (M.afterCross k) [.dot (adjLeft k)] ∈ I) :
    wordMorph θ M [.dot (adjRight k)] ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (wordMorph_dot_mem_leftIdeal_of_isFarCross (mul_mem_asIdeal I _) hk
    (TwoSidedIdeal.mem_asIdeal.2 h))

/-- At a crossing of black strands with adjacent labels, the bigon relation expresses the dot on
the right strand by the dot on the left strand and a word through the crossed object. -/
lemma wordMorph_dot_mem_of_adj (ht : ∀ d, IsUnit (θ.t d)) {i j : V} (hij : Γ.Adj i j)
    (hk : M.AtCross k (.black i) (.black j)) (h : idemMorph θ (M.afterCross k) ∈ I)
    (hdot : wordMorph θ M [.dot (adjLeft k)] ∈ I) : wordMorph θ M [.dot (adjRight k)] ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (wordMorph_dot_mem_leftIdeal_of_adj (mul_mem_asIdeal I _) ht hij hk
    (TwoSidedIdeal.mem_asIdeal.2 h) (TwoSidedIdeal.mem_asIdeal.2 hdot))

/-- At a crossing of a red strand and a black strand, the power of the dot in the bigon relation
lies in `I` if the idempotent of the crossed object does. -/
lemma wordMorph_replicate_dot_mem_of_red (hu : ∀ i, IsUnit (θ.u i)) {m : Fin numRed} {j : V}
    (hk : M.AtCross k (.red m) (.black j)) (h : idemMorph θ (M.afterCross k) ∈ I) :
    wordMorph θ M (List.replicate (P.redStrands m j) (.dot (adjRight k))) ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (wordMorph_replicate_dot_mem_leftIdeal_of_red (mul_mem_asIdeal I _)
    hu hk (TwoSidedIdeal.mem_asIdeal.2 h))

/-- If the dot on the left one of two black strands with the same label lies in `I`, then so does
their crossing. -/
lemma wordMorph_cross_mem_of_sameBlack (hr : ∀ i, IsUnit (θ.r i)) {j : V} (hk : M.SameBlack k j)
    (h : wordMorph θ M [.dot (adjLeft k)] ∈ I) : wordMorph θ M [.cross k] ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (wordMorph_cross_mem_leftIdeal_of_sameBlack (mul_mem_asIdeal I _)
    hr hk (TwoSidedIdeal.mem_asIdeal.2 h))

/-- The nilHecke relations: if the dot on the left one of two black strands with the same label
lies in `I`, then `e_M ∈ I`. -/
lemma idemMorph_mem_of_sameBlack (hr : ∀ i, IsUnit (θ.r i)) {j : V} (hk : M.SameBlack k j)
    (h : wordMorph θ M [.dot (adjLeft k)] ∈ I) : idemMorph θ M ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (idemMorph_mem_leftIdeal_of_sameBlack (mul_mem_asIdeal I _) hr hk
    (TwoSidedIdeal.mem_asIdeal.2 h))

/-- The braid relation of black strands `j`, `i`, `j` with adjacent labels expresses `e_M` by two
words, through the two objects reached by one crossing of the braid. -/
lemma idemMorph_mem_of_braidAdjacent (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d))
    {b : Fin (P.numStrands - 2)} {i j : V} (hb : M.BraidAdjacent b j i)
    (hleft : idemMorph θ (M.afterCross (braidCrossLeft b)) ∈ I)
    (hright : idemMorph θ (M.afterCross (braidCrossRight b)) ∈ I) : idemMorph θ M ∈ I :=
  TwoSidedIdeal.mem_asIdeal.1 (idemMorph_mem_leftIdeal_of_braidAdjacent (mul_mem_asIdeal I _)
    (mul_mem_asIdeal I _) hr ht hb (TwoSidedIdeal.mem_asIdeal.2 hleft)
    (TwoSidedIdeal.mem_asIdeal.2 hright))

end Transfer

/-! ## A black strand that crosses freely -/

/-- **A black strand that crosses freely to the left end.** If every strand left of the black
strand labeled `j` at the position `p` of `M` is black with a label different from and not
adjacent to `j`, or red with a weight that pairs to zero with `j`, then the idempotent of `M`
lies in the two-sided ideal of the violated idempotent. -/
theorem idemMorph_mem_span_violatedIdem_of_forall_lt {M : KLRWObject P} {p : Fin P.numStrands}
    {j : V} (hp : M.strandSeq p = .black j)
    (h : ∀ q < p, (∃ i, M.strandSeq q = .black i ∧ i ≠ j ∧ ¬ Γ.Adj i j) ∨
      ∃ m, M.strandSeq q = .red m ∧ P.redStrands m j = 0) :
    idemMorph θ M ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  induction p using WellFoundedLT.induction generalizing M with
  | ind p ih =>
    rcases Nat.eq_zero_or_pos p.val with h0 | h0
    · refine idemMorph_mem_span_violatedIdem_of_isViolated (.inr (by_contra fun hv => ?_))
      simpa [hp] using KLRWObject.not_isLeftViolated_iff.1 hv p h0
    obtain ⟨k, rfl⟩ := exists_adjRight_eq h0
    have hlt := adjLeft_lt_adjRight k
    have hcross := ih _ hlt (KLRWObject.afterCross_strandSeq_adjLeft hp) fun q hq => by
      rw [KLRWObject.afterCross_strandSeq_of_ne hq.ne (hq.trans hlt).ne]
      exact h q (hq.trans hlt)
    obtain ⟨i, hi, hij, hadj⟩ | ⟨m, hm, hm0⟩ := h _ hlt
    · exact idemMorph_mem_of_isFarCross ⟨i, j, ⟨hi, hp⟩, hij, hadj⟩ hcross
    · exact idemMorph_mem_of_atCross_red ⟨hm, hp⟩ hm0 hcross

end KLRW
