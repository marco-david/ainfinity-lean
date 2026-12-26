/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Exactness.SpanningFamily
public import KLRW.Minuscule.Exit

/-! # The presentation of `A e_X / A f A e_X` for a minuscule state `X`

Let `X` be a minuscule state, let `A` be the KLRW algebra and `f` its violated idempotent. This
file proves that the left module `A e_X / A f A e_X` is presented by the *exits* of the far class
of `X`: the crossings that are not far, of the states that are reached from `X` by far crossings.
The parameters of the KLRW algebra are units, the graph, the labels of the red strands and the
commutative ring of coefficients are arbitrary. For the presentation the last strand of `X`
must be red. A minuscule state with one red strand and a black strand is itself violated, so
`A e_X / A f A e_X` is zero for it, and only the statements about boundaries and exactness have
content.

A family `g` of exits *generates* if the morphism of every exit is the morphism of a member of
the family times an element of `A`. The presentation holds for every such family, in particular
for a family with one exit for each pair of strands that some exit crosses
(`KLRW/Minuscule/Exit.lean`). So `A e_X / A f A e_X` has the generator `e_X` and one relation for
each such pair. These pairs are the covering pairs of the heap of `X`
(`KLRW.KLRWObject.Exit.mem_range_pair_iff` in `KLRW/Minuscule/Heap.lean`).

## Main definitions

* `KLRW.exitComplex θ g`: the two-term complex of a family of exits `g` of `X`, with the summand
  `X` in degree `0` and one summand in degree `1` for every member of the family.
* `KLRW.KLRWObject.Exit.ofPair`: the family with one exit for each pair of strands that some exit
  crosses.
* `KLRW.KLRWObject.IsMinuscule.cokernelEquiv`: for a family `g` that generates, the cokernel of
  the first differential of the complex of projective left modules of `exitComplex θ g` is
  `A e_X / A f A e_X`.
* `KLRW.KLRWObject.IsMinuscule.pairCokernelEquiv`: the same for the family `Exit.ofPair`.

## Main statements

* `KLRW.KLRWObject.Exit.exists_morph_eq_morph_ofPair_mul`: the family `Exit.ofPair` generates.
* `KLRW.KLRWObject.IsFarReachable.farMorph_mul_wordMorph_dot_mem_of_exit_mem`: the composite of a
  dot on a state of the class with the far morphism to `X` lies in every right ideal that contains
  the morphisms of the exits with a black right strand. This uses only local properties of the
  states of the class, so it also applies to the standard states of `KLRW/Standard/Basic.lean`.
* `KLRW.KLRWObject.IsMinuscule.farMorph_mul_wordMorph_dot_mem_boundarySpan`: the composite of a
  dot on a state of the class with the far morphism to `X` is a boundary.
* `KLRW.KLRWObject.IsMinuscule.exists_sub_mem_span_violatedIdem`: the far morphisms, one for each
  state of the class, span `e_X A` modulo `A f A`.
* `KLRW.KLRWObject.IsMinuscule.mem_span_violatedIdem_of_not_isFarReachable`: a morphism to `X`
  from a state outside the class lies in `A f A`.
* `KLRW.KLRWObject.IsMinuscule.isExactInDegree_zero_exitComplex`: for a family `g` that
  generates, the complex of morphisms from a state outside the class to `exitComplex θ g` is
  exact in degree `0`.
* `KLRW.KLRWObject.IsMinuscule.isExactInDegree_zero_exitComplex_ofPair`: the same for the family
  `Exit.ofPair`.

## Proof

The far morphisms `farMorph θ X Y` satisfy the hypotheses of `KLRW/Exactness/SpanningFamily.lean`:
their span plus the boundaries is stable under right multiplication by the generators. A far
crossing takes a far morphism to a far morphism, and any other crossing takes it to the morphism of
an exit, or to zero if it crosses two red strands. The morphism of an exit is a boundary, because
the family generates and the boundaries form a right ideal.

For a dot on the strand `p` of a state `Y` of the class we use induction on `p`. The strand to
the left of `p` is one of the following; let `k` be the crossing of the two strands.

* A red strand. Then it is the first strand, its pairing with the label of `p` is `1`, and the
  dot is a unit times the bigon at `k`. The bigon is a boundary, because `k` is an exit.
* A black strand with an adjacent label. Then the bigon at `k` is a combination of the dots on
  the two strands, with units as coefficients. The bigon is a boundary, because `k` is an exit,
  and the dot on the left strand is one by induction.
* A black strand with a distinct label that is not adjacent. Then `k` is far, and the dot slides
  through it to the position on the left, in another state of the class.
* A black strand with the same label. This does not occur in a minuscule state.

In each case the right strand of the exit is black. So the argument works for every right ideal
that contains the morphisms of these exits, and it is stated in this form.
-/

@[expose] public section

namespace KLRW

open CategoryTheory CategoryTheory.IdempotentSumComplex

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

variable {κ : Type} [Finite κ]

/-! ## The complex of a family of exits -/

variable (θ : KLRWParams S Γ) {X : KLRWObject P} (g : κ → X.Exit)

/-- The two-term complex of a family of exits `g` of `X`. It has the summand `none` of degree `0`,
at the object `X`, and for every `c : κ` the summand `some c` of degree `1`, at the target of the
exit `g c`. All idempotents are identities. The component of the differential from the summand of
`c` to the summand `X` is the morphism of the exit `g c`; all other components are zero. -/
noncomputable def exitComplex : IdempotentSumComplex (KLRWCat θ P) where
  ι := Option κ
  fintype := Fintype.ofFinite _
  deg a := a.elim 0 fun _ => 1
  obj a := .of θ (a.elim X fun c => (g c).target)
  idem _ := 𝟙 _
  idem_idem _ := Category.comp_id _
  d
    | some c, none => ⟨(g c).morph θ, (g c).morph_mem_klrwHom θ⟩
    | _, some _ => 0
    | none, none => 0
  d_eq_zero := by rintro (_ | i) (_ | j) h <;> first | rfl | exact absurd rfl h
  idem_comp_d _ _ := Category.id_comp _
  d_comp_idem _ _ := Category.comp_id _
  sum_d_comp_d a c := Finset.sum_eq_zero fun b _ => by
    rcases b with _ | b
    · rcases c with _ | c <;> exact Limits.comp_zero
    · rcases a with _ | a <;> exact Limits.zero_comp

namespace exitComplex

/-- The component of the differential from the summand of `c` to the summand `X` is the morphism
of the exit `g c`. -/
@[simp] lemma d_some_none_val (c : κ) :
    ((exitComplex θ g).d (some c) none).val = (g c).morph θ := rfl

variable {θ g} in
/-- The summand at `X` is the only summand of degree `0`. -/
lemma deg_eq_zero_iff (a : (exitComplex θ g).ι) : (exitComplex θ g).deg a = 0 ↔ a = none := by
  rcases a with _ | c
  · exact iff_of_true rfl rfl
  · exact iff_of_false one_ne_zero (Option.some_ne_none c)

end exitComplex

/-! ## Families of exits that generate -/

namespace KLRWObject.Exit

variable {θ g} in
/-- If the family `g` generates, the morphism of every exit is a boundary. -/
lemma morph_mem_boundarySpan
    (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z) (e : X.Exit) :
    e.morph θ ∈ boundarySpan (exitComplex θ g) none := by
  obtain ⟨c, z, h⟩ := hg e
  exact Submodule.subset_span ⟨some c, z, h⟩

/-- The family of all exits generates. It is indexed by `Fin n`, where `n` is the number of exits,
because the summands of an `IdempotentSumComplex` are indexed by a type in the lowest universe. -/
lemma exists_morph_eq_morph_equivFin_symm_mul (e : X.Exit) :
    ∃ c z, e.morph θ = ((Finite.equivFin X.Exit).symm c).morph θ * z :=
  ⟨Finite.equivFin X.Exit e, 1, by rw [Equiv.symm_apply_apply, mul_one]⟩

/-- An exit for each pair of strands that some exit crosses. -/
noncomputable def ofPair (c : Set.range (Exit.pair (X := X))) : X.Exit := c.2.choose

/-- The exit of a pair crosses this pair. -/
@[simp] lemma pair_ofPair (c : Set.range (Exit.pair (X := X))) : (ofPair c).pair = c.1 :=
  c.2.choose_spec

/-- The family with one exit for each pair generates: every exit is, up to a morphism between the
targets, the exit of its pair. -/
lemma exists_morph_eq_morph_ofPair_mul (e : X.Exit) :
    ∃ c z, e.morph θ = (ofPair (X := X) c).morph θ * z :=
  ⟨⟨e.pair, e, rfl⟩, exists_morph_eq_morph_mul θ (pair_ofPair _)⟩

end KLRWObject.Exit

/-! ## Dots are boundaries -/

namespace KLRWObject

variable {θ} {g} {Y : KLRWObject P} {k : Fin (P.numStrands - 1)} {i j : V}

/-- The bigon at a crossing of a state of the class that is not far lies in every right ideal `N`
that contains the morphism of this exit. -/
lemma IsFarReachable.farMorph_mul_bigon_mem_of_exit_mem {N : Submodule S (KLRWAlg θ P)}
    (hN : ∀ a ∈ N, ∀ z, a * z ∈ N) (h : X.IsFarReachable Y) (hk : ¬ Y.IsFarCross k)
    (hred : ¬ Y.BothRed k) (he : (⟨Y, k, h, hk, hred⟩ : X.Exit).morph θ ∈ N) :
    farMorph θ X Y * wordMorph θ Y [.cross k, .cross k] ∈ N := by
  rw [wordMorph_cons, ← mul_assoc]
  exact hN _ he _

/-- The bigon at a crossing of a state of the class that is not far is a boundary. -/
lemma IsFarReachable.farMorph_mul_bigon_mem_boundarySpan
    (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z) (h : X.IsFarReachable Y)
    (hk : ¬ Y.IsFarCross k) (hred : ¬ Y.BothRed k) :
    farMorph θ X Y * wordMorph θ Y [.cross k, .cross k] ∈
      boundarySpan (exitComplex θ g) none :=
  h.farMorph_mul_bigon_mem_of_exit_mem (fun _ => mul_mem_boundarySpan) hk hred
    (Exit.morph_mem_boundarySpan hg _)

/-- A dot slides through a far crossing: the dot on the right strand is the far crossing, a dot on
the left strand, and the far crossing back. -/
lemma IsFarCross.wordMorph_dot_adjRight (hk : Y.IsFarCross k) :
    wordMorph θ Y [.dot (adjRight k)] =
      wordMorph θ (Y.afterCross k) [.cross k] *
        wordMorph θ (Y.afterCross k) [.dot (adjLeft k)] * wordMorph θ Y [.cross k] := by
  rw [wordMorph_dot_adjRight_eq_of_isFarCross hk, wordMorph_cons,
    wordMorph_cons θ Y (.dot (adjLeft k)), ← mul_assoc]
  rfl

/-- The dot to the right of a far crossing, reduced to the dot on the left in another state of the
class. -/
lemma IsFarReachable.farMorph_mul_dot_eq (h : X.IsFarReachable Y) (hk : Y.IsFarCross k) :
    farMorph θ X Y * wordMorph θ Y [.dot (adjRight k)] =
      farMorph θ X (Y.afterCross k) * wordMorph θ (Y.afterCross k) [.dot (adjLeft k)] *
        wordMorph θ Y [.cross k] := by
  rw [hk.wordMorph_dot_adjRight, ← farMorph_mul_wordMorph_cross θ h hk]
  simp only [mul_assoc]

section RightIdeal

variable {N : Submodule S (KLRWAlg θ P)} (hN : ∀ a ∈ N, ∀ z, a * z ∈ N)
variable (hexit : ∀ e : X.Exit, (e.state.strandSeq (adjRight e.crossing)).color = .black →
  e.morph θ ∈ N)

include hN hexit

/-- Let the right ideal `N` contain the morphisms of the exits with a black right strand. The dot to
the right of a crossing of black strands with adjacent labels lies in `N` if the dot on the left
does. -/
lemma IsFarReachable.farMorph_mul_dot_mem_of_adj_of_exit_mem (ht : ∀ d, IsUnit (θ.t d))
    (h : X.IsFarReachable Y) (hij : Y.AtCross k (.black i) (.black j)) (hadj : Γ.Adj i j)
    (hL : farMorph θ X Y * wordMorph θ Y [.dot (adjLeft k)] ∈ N) :
    farMorph θ X Y * wordMorph θ Y [.dot (adjRight k)] ∈ N := by
  have hk : ¬ Y.IsFarCross k := by
    rintro ⟨i', j', h', -, hadj'⟩
    cases hij.1.symm.trans h'.1
    cases hij.2.symm.trans h'.2
    exact hadj' hadj
  have hb := h.farMorph_mul_bigon_mem_of_exit_mem hN hk (by simp [BothRed, hij.1])
    (hexit _ (by rw [hij.2]; rfl))
  rw [wordMorph_bigon_adjacent θ hadj hij, mul_add, mul_smul_comm, mul_smul_comm,
    Submodule.add_mem_iff_right _ (Submodule.smul_mem _ _ hL)] at hb
  exact (Submodule.smul_mem_iff_of_isUnit _ (ht _)).1 hb

/-- Let the right ideal `N` contain the morphisms of the exits with a black right strand. The dot to
the right of a red strand lies in `N` if the pairing of the red strand with the label of the dotted
strand is `1`. -/
lemma IsFarReachable.farMorph_mul_dot_mem_of_red_of_exit_mem (hu : ∀ i, IsUnit (θ.u i))
    (h : X.IsFarReachable Y) {m : Fin numRed} (hm : Y.AtCross k (.red m) (.black j))
    (h1 : P.redStrands m j = 1) :
    farMorph θ X Y * wordMorph θ Y [.dot (adjRight k)] ∈ N := by
  have hk : ¬ Y.IsFarCross k := fun ⟨_, _, h', _⟩ => by cases hm.1.symm.trans h'.1
  have hb := h.farMorph_mul_bigon_mem_of_exit_mem hN hk (by simp [BothRed, hm.2])
    (hexit _ (by rw [hm.2]; rfl))
  rw [wordMorph_bigon_red_left θ hm, h1, pow_one, mul_smul_comm] at hb
  exact (Submodule.smul_mem_iff_of_isUnit _ (hu j)).1 hb

/-- The step of the induction on the position of the dot. Let the right ideal `N` contain the
morphisms of the exits with a black right strand. Let the crossing `k` of `Y` not cross two black
strands with the same label, and let a red left strand of `k` have pairing `1` with the label of a
black right strand. Then the dot on the right strand of `k` lies in `N` if, for all states of the
class, the dot on the left strand does. -/
lemma IsFarReachable.farMorph_mul_dot_adjRight_mem_of_exit_mem (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (h : X.IsFarReachable Y) (hsame : ∀ i, ¬ Y.SameBlack k i)
    (hone : ∀ m i, Y.AtCross k (.red m) (.black i) → P.redStrands m i = 1)
    (hL : ∀ W, X.IsFarReachable W → farMorph θ X W * wordMorph θ W [.dot (adjLeft k)] ∈ N) :
    farMorph θ X Y * wordMorph θ Y [.dot (adjRight k)] ∈ N := by
  rcases hj : Y.strandSeq (adjRight k) with j | m
  swap
  · rw [wordMorph_dot_on_red θ (by rw [hj]; rfl), mul_zero]
    exact zero_mem _
  rcases hi : Y.strandSeq (adjLeft k) with i | m
  swap
  · exact h.farMorph_mul_dot_mem_of_red_of_exit_mem hN hexit hu ⟨hi, hj⟩ (hone m j ⟨hi, hj⟩)
  by_cases hadj : Γ.Adj i j
  · exact h.farMorph_mul_dot_mem_of_adj_of_exit_mem hN hexit ht ⟨hi, hj⟩ hadj (hL Y h)
  have hk : Y.IsFarCross k := ⟨i, j, ⟨hi, hj⟩, fun e => hsame j ⟨e ▸ hi, hj⟩, hadj⟩
  rw [h.farMorph_mul_dot_eq hk]
  exact hN _ (hL _ (h.afterCross hk)) _

/-- **Dots lie in the right ideal of the exits with a black right strand.** Suppose that in every
state of the far class of `X` the first strand is red, neighbouring black strands have distinct
labels, and a black strand directly to the right of a red strand has pairing `1` with its label.
Let `N` be a right ideal that contains the morphisms of the exits with a black right strand. Then
the composite of a dot on a state of the class with the far morphism to `X` lies in `N`. -/
theorem IsFarReachable.farMorph_mul_wordMorph_dot_mem_of_exit_mem
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hfirst : ∀ W, X.IsFarReachable W → ∀ p : Fin P.numStrands, p.val = 0 →
      (W.strandSeq p).color = .red)
    (hsame : ∀ W, X.IsFarReachable W → ∀ k i, ¬ W.SameBlack k i)
    (hone : ∀ W, X.IsFarReachable W → ∀ k m i, W.AtCross k (.red m) (.black i) →
      P.redStrands m i = 1)
    (h : X.IsFarReachable Y) (p : Fin P.numStrands) :
    farMorph θ X Y * wordMorph θ Y [.dot p] ∈ N := by
  obtain ⟨n, hn⟩ : ∃ n, p.val = n := ⟨_, rfl⟩
  induction n generalizing Y p with
  | zero =>
    rw [wordMorph_dot_on_red θ (hfirst Y h p hn), mul_zero]
    exact zero_mem _
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, p = adjRight k := ⟨⟨n, by omega⟩, Fin.ext hn⟩
    exact h.farMorph_mul_dot_adjRight_mem_of_exit_mem hN hexit ht hu (hsame Y h k)
      (hone Y h k) fun W hW => ih hW _ (Nat.succ.inj hn)

end RightIdeal

/-- The dot to the right of a crossing of black strands with adjacent labels is a boundary if the
dot on the left is one. -/
lemma IsFarReachable.farMorph_mul_dot_mem_of_adj
    (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z) (ht : ∀ d, IsUnit (θ.t d))
    (h : X.IsFarReachable Y) (hij : Y.AtCross k (.black i) (.black j)) (hadj : Γ.Adj i j)
    (hL : farMorph θ X Y * wordMorph θ Y [.dot (adjLeft k)] ∈
      boundarySpan (exitComplex θ g) none) :
    farMorph θ X Y * wordMorph θ Y [.dot (adjRight k)] ∈
      boundarySpan (exitComplex θ g) none :=
  h.farMorph_mul_dot_mem_of_adj_of_exit_mem (fun _ => mul_mem_boundarySpan)
    (fun e _ => Exit.morph_mem_boundarySpan hg e) ht hij hadj hL

/-- The dot to the right of a red strand is a boundary if the pairing of the red strand with the
label of the dotted strand is `1`. -/
lemma IsFarReachable.farMorph_mul_dot_mem_of_red
    (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z) (hu : ∀ i, IsUnit (θ.u i))
    (h : X.IsFarReachable Y) {m : Fin numRed} (hm : Y.AtCross k (.red m) (.black j))
    (h1 : P.redStrands m j = 1) :
    farMorph θ X Y * wordMorph θ Y [.dot (adjRight k)] ∈
      boundarySpan (exitComplex θ g) none :=
  h.farMorph_mul_dot_mem_of_red_of_exit_mem (fun _ => mul_mem_boundarySpan)
    (fun e _ => Exit.morph_mem_boundarySpan hg e) hu hm h1

namespace IsMinuscule

variable [DecidableRel Γ.Adj]

/-- A red strand of a minuscule state to the left of a black strand with label `j` has pairing `1`
with `j`: it is the first strand. -/
lemma redStrands_eq_one (hY : Y.IsMinuscule) {m : Fin numRed}
    (hm : Y.AtCross k (.red m) (.black j)) : P.redStrands m j = 1 := by
  have hk : k.val = 0 := by
    have h := hY.val_eq_zero_or_of_color_eq_red (adjLeft k) (by rw [hm.1]; rfl)
    rw [val_adjLeft] at h
    omega
  have h := hY.pairingBefore_eq_one _ _ hm.2
  rw [Y.pairingBefore_adjRight_of_val_eq_zero hk, hm.1, StrandData.pairing_red] at h
  exact_mod_cast h

/-- **Dots are boundaries.** Let `X` be minuscule. The composite of a dot on a state of the far
class of `X` with the far morphism to `X` is a boundary of the complex of a family of exits that
generates. -/
theorem farMorph_mul_wordMorph_dot_mem_boundarySpan (hX : X.IsMinuscule)
    (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))
    (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z) (h : X.IsFarReachable Y)
    (p : Fin P.numStrands) :
    farMorph θ X Y * wordMorph θ Y [.dot p] ∈ boundarySpan (exitComplex θ g) none :=
  h.farMorph_mul_wordMorph_dot_mem_of_exit_mem (fun _ => mul_mem_boundarySpan)
    (fun e _ => Exit.morph_mem_boundarySpan hg e) ht hu
    (fun _ hW => (hW.isMinuscule hX).color_eq_red_of_val_eq_zero)
    (fun _ hW => (hW.isMinuscule hX).not_sameBlack)
    (fun _ hW _ _ _ => (hW.isMinuscule hX).redStrands_eq_one) p

end IsMinuscule

/-! ## The far morphisms span modulo the boundaries -/

/-- The span of the far morphisms to `X`, one for each state of the far class of `X`. -/
local notation "𝔽(" X ")" =>
  Submodule.span S (Set.range fun Z : {Z // IsFarReachable X Z} => farMorph θ X (Subtype.val Z))

/-- The composite of a crossing that ends at a state of the class with the far morphism to `X` is
a far morphism, a boundary or zero. -/
lemma IsFarReachable.farMorph_mul_wordMorph_cross_mem
    (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z) (h : X.IsFarReachable Y)
    (k : Fin (P.numStrands - 1)) :
    farMorph θ X Y * wordMorph θ (Y.afterCross k) [.cross k] ∈
      𝔽(X) ⊔ boundarySpan (exitComplex θ g) none := by
  by_cases hk : Y.IsFarCross k
  · rw [farMorph_mul_wordMorph_cross θ h hk]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨_, h.afterCross hk⟩, rfl⟩)
  by_cases hred : Y.BothRed k
  · rw [wordMorph_cross_two_red θ ((Y.bothRed_afterCross_iff k).2 hred), mul_zero]
    exact zero_mem _
  · exact Submodule.mem_sup_right (Exit.morph_mem_boundarySpan hg ⟨Y, k, h, hk, hred⟩)

/-- A far morphism from `Y`, times a generator that does not end at `Y`, is zero. -/
lemma farMorph_mul_wordMorph_eq_zero {M : KLRWObject P} {op : StrandGenOp P}
    (h : op.apply M ≠ Y) : farMorph θ X Y * wordMorph θ M [op] = 0 := by
  rw [← mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ X Y), ← wordMorph_nil, mul_assoc,
    wordMorph_mul_wordMorph_of_ne θ _ _ (ops₂ := [op]) h, mul_zero]

variable (θ X g) in
/-- The idempotent `e_X` is a far morphism, so it lies in the span of the far morphisms and the
boundaries. -/
lemma idemMorph_mem_span_farMorph_sup_boundarySpan :
    idemMorph θ X ∈ 𝔽(X) ⊔ boundarySpan (exitComplex θ g) none :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨⟨X, .refl X⟩, farMorph_self θ X⟩)

namespace IsMinuscule

variable [DecidableRel Γ.Adj]

/-- The product of a far morphism with a generator is a combination of far morphisms plus a
boundary. -/
lemma farMorph_mul_wordMorph_mem (hX : X.IsMinuscule) (ht : ∀ d, IsUnit (θ.t d))
    (hu : ∀ i, IsUnit (θ.u i)) (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z)
    (h : X.IsFarReachable Y) (M : KLRWObject P) (op : StrandGenOp P) :
    farMorph θ X Y * wordMorph θ M [op] ∈ 𝔽(X) ⊔ boundarySpan (exitComplex θ g) none := by
  by_cases hM : op.apply M = Y
  swap
  · exact farMorph_mul_wordMorph_eq_zero (θ := θ) (X := X) hM ▸ zero_mem _
  subst hM
  cases op with
  | dot p =>
    exact Submodule.mem_sup_right (hX.farMorph_mul_wordMorph_dot_mem_boundarySpan ht hu hg h p)
  | cross k => simpa using h.farMorph_mul_wordMorph_cross_mem hg k
  | idem =>
    rw [wordMorph_cons_idem, wordMorph_nil, StrandGenOp.apply_idem,
      mul_idemMorph_of_mem _ (farMorph_mem_klrwHom θ X M)]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨M, h⟩, rfl⟩)

variable (hX : X.IsMinuscule)
variable (hr : ∀ i, IsUnit (θ.r i)) (ht : ∀ d, IsUnit (θ.t d)) (hu : ∀ i, IsUnit (θ.u i))

include hX hr ht hu

variable (g) in
/-- The components of the differential of the complex of a family of exits lie in `A f A`. -/
lemma d_none_mem_span_violatedIdem (a : (exitComplex θ g).ι) :
    ((exitComplex θ g).d a none).val ∈ TwoSidedIdeal.span {violatedIdem θ P} := by
  rcases a with _ | c
  · exact zero_mem _
  · rw [exitComplex.d_some_none_val, ← mul_idemMorph_of_mem _ ((g c).morph_mem_klrwHom θ)]
    exact TwoSidedIdeal.mul_mem_left _ _ _
      (((g c).isFarReachable.isMinuscule hX).idemMorph_afterCross_mem_span_violatedIdem hr ht hu
        (g c).not_isFarCross (g c).not_bothRed)

/-! ## The presentation -/

/-- **The far morphisms span.** Let `X` be minuscule. The far morphisms to `X`, one for each state
of the far class of `X`, span `e_X A` modulo the two-sided ideal `A f A`. -/
theorem exists_sub_mem_span_violatedIdem (x : KLRWAlg θ P) :
    ∃ u ∈ 𝔽(X), idemMorph θ X * x - u ∈ TwoSidedIdeal.span {violatedIdem θ P} :=
  KLRW.exists_sub_mem_span_violatedIdem
    (T := exitComplex θ (Finite.equivFin X.Exit).symm) (a₀ := none)
    (fun Y : {Y // X.IsFarReachable Y} => farMorph_mem_klrwHom θ X Y.1)
    (idemMorph_mem_span_farMorph_sup_boundarySpan θ X _)
    (fun Y => hX.farMorph_mul_wordMorph_mem ht hu
      (Exit.exists_morph_eq_morph_equivFin_symm_mul θ) Y.2)
    (hX.d_none_mem_span_violatedIdem _ hr ht hu) x

/-- **Vanishing outside the class.** Let `X` be minuscule. A morphism to `X` from a state outside
the far class of `X` lies in the two-sided ideal `A f A`. -/
theorem mem_span_violatedIdem_of_not_isFarReachable {Z : KLRWObject P}
    (hZ : ¬ X.IsFarReachable Z) {x : KLRWAlg θ P} (hx : x ∈ klrwHom θ Z X) :
    x ∈ TwoSidedIdeal.span {violatedIdem θ P} :=
  mem_span_violatedIdem_of_forall_ne
    (T := exitComplex θ (Finite.equivFin X.Exit).symm) (a₀ := none)
    (fun Y : {Y // X.IsFarReachable Y} => farMorph_mem_klrwHom θ X Y.1)
    (idemMorph_mem_span_farMorph_sup_boundarySpan θ X _)
    (fun Y => hX.farMorph_mul_wordMorph_mem ht hu
      (Exit.exists_morph_eq_morph_equivFin_symm_mul θ) Y.2)
    (hX.d_none_mem_span_violatedIdem _ hr ht hu) (fun Y h => hZ (Eq.subst h Y.2)) hx

variable (hg : ∀ e : X.Exit, ∃ c z, e.morph θ = (g c).morph θ * z)

omit hr in
include hg in
/-- **Exactness in degree `0`.** Let `X` be minuscule and let `g` be a family of exits that
generates. For a state `Z` outside the far class of `X`, the complex of morphisms from `Z` to the
complex of the family `g` is exact in degree `0`. -/
theorem isExactInDegree_zero_exitComplex {Z : KLRWObject P} (hZ : ¬ X.IsFarReachable Z) :
    (exitComplex θ g).IsExactInDegree S (KLRWCat.of θ Z) 0 :=
  isExactInDegree_zero_of_forall_ne (T := exitComplex θ g) (a₀ := none)
    (fun Y : {Y // X.IsFarReachable Y} => farMorph_mem_klrwHom θ X Y.1)
    (idemMorph_mem_span_farMorph_sup_boundarySpan θ X g)
    (fun Y => hX.farMorph_mul_wordMorph_mem ht hu hg Y.2)
    exitComplex.deg_eq_zero_iff (fun Y h => hZ (Eq.subst h Y.2))

include hg in
/-- **The presentation of `A e_X / A f A e_X`.** Let `X` be minuscule with a red last strand,
and let `g` be a family of exits that generates. The cokernel of the first differential of the
complex of projective left modules of the complex of the family `g` is the left module
`A e_X / A f A e_X`, the left ideal generated by `e_X` in `A / A f A`. In other words, this module
has the generator `e_X` and one relation for every member of the family. -/
noncomputable def cokernelEquiv (hlast : ¬ IsRightViolated X) :
    (leftModule (exitComplex θ g) 0 ⧸ LinearMap.range (leftDRestrict (exitComplex θ g) 0))
      ≃ₗ[KLRWAlg θ P]
      Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} :=
  leftCokernelEquivOfSpanning (T := exitComplex θ g) (a₀ := none)
    (fun Y : {Y // X.IsFarReachable Y} => farMorph_mem_klrwHom θ X Y.1)
    (idemMorph_mem_span_farMorph_sup_boundarySpan θ X g)
    (fun Y => hX.farMorph_mul_wordMorph_mem ht hu hg Y.2)
    exitComplex.deg_eq_zero_iff rfl (hX.d_none_mem_span_violatedIdem g hr ht hu)
    fun Y => (Y.2.isMinuscule hX).not_isViolated (Y.2.isRightViolated_iff.not.1 hlast)

/-! ## The presentation by the pairs of strands -/

omit hr in
/-- **Exactness in degree `0` for the pairs.** Let `X` be minuscule. For a state `Z` outside the
far class of `X`, the complex of morphisms from `Z` to the complex with one exit for each pair of
strands is exact in degree `0`. -/
theorem isExactInDegree_zero_exitComplex_ofPair {Z : KLRWObject P}
    (hZ : ¬ X.IsFarReachable Z) :
    (exitComplex θ (Exit.ofPair (X := X))).IsExactInDegree S (KLRWCat.of θ Z) 0 :=
  hX.isExactInDegree_zero_exitComplex ht hu (Exit.exists_morph_eq_morph_ofPair_mul θ) hZ

/-- **The presentation of `A e_X / A f A e_X` by the pairs of strands.** Let `X` be minuscule with
a red last strand. The left module `A e_X / A f A e_X` has the generator `e_X` and one relation for
each pair of strands of `X` that are neighbours, at a crossing that is not far, in some state of the
far class. -/
noncomputable def pairCokernelEquiv (hlast : ¬ IsRightViolated X) :
    (leftModule (exitComplex θ (Exit.ofPair (X := X))) 0 ⧸
      LinearMap.range (leftDRestrict (exitComplex θ (Exit.ofPair (X := X))) 0))
      ≃ₗ[KLRWAlg θ P]
      Submodule.span (KLRWAlg θ P)
        {(Submodule.Quotient.mk (idemMorph θ X) :
          KLRWAlg θ P ⧸ (TwoSidedIdeal.span {violatedIdem θ P}).asIdeal)} :=
  hX.cokernelEquiv hr ht hu (Exit.exists_morph_eq_morph_ofPair_mul θ) hlast

end IsMinuscule

end KLRWObject

end KLRW
