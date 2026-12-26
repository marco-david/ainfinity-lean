/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Minuscule.FarClass

/-! # Homogeneous representations of the KLRW algebra

A set `C` of states is *homogeneous* if far crossings do not leave it and no state of `C`
contains

* two neighbouring black strands with the same label,
* three neighbouring black strands labeled `i`, `j`, `i` with `i` and `j` adjacent,
* a red strand between two black strands with the same label, if the pairing is `1`,
* a red strand next to a black strand, if the pairing is `0`.

The free module on `C` is then a representation of the KLRW algebra: dots act by zero, a far
crossing of a state of `C` takes its basis vector to the basis vector of the crossed state, and
every other crossing acts by zero. In the excluded configurations a relation would force a
constant to act by zero. A red strand between two black strands with the same label is allowed if
the pairing is at least `2`: then every term of the correction of the braid relation has a dot.
Without red strands these are the homogeneous representations of Kleshchev and Ram.

No assumption on the ring of coefficients or on the parameters is needed.

## Main definitions

* `KLRW.IsHomogeneousClass C`: the set `C` of states is homogeneous.
* `KLRW.homogeneousRep θ hC`: the representation of the KLRW algebra on the functions on `C`.

* `KLRW.KLRWObject.IsHomogeneousWord M ops`: every move of the word `ops` at `M` is the identity or
  a far crossing.
* `KLRW.homogeneousGenAction S C g`: the action of the generator `g` on the functions on `C`.
* `KLRW.homogeneousRepFree S C`: the action of the free algebra on the generators.

## Main statements

* `KLRW.homogeneousRepFree_strandGenSeq`: a homogeneous word acts by the matrix unit from its
  start to its end, and every other word acts by zero.
* `KLRW.homogeneousRepFree_eq_of_implicitConRel`, `KLRW.homogeneousRepFree_eq_of_explicitConRel`:
  the action of the free algebra satisfies the defining relations of the KLRW algebra.
* `KLRW.homogeneousRep_farMorph`: the canonical morphism from `Y` to `X` of two states of `C`
  in one far class takes the basis vector of `Y` to the basis vector of `X`.
* `KLRW.homogeneousRep_eq_zero_of_mem_span_violatedIdem`: if no state of `C` is violated, the
  two-sided ideal `A f A` acts by zero.
* `KLRW.exists_linearMap_wordMorph_eq_ite`: a linear functional with the value `1` on the
  homogeneous words that start at a state of `C` and `0` on all other words that start at it.

## References

* A. Kleshchev and A. Ram, *Homogeneous representations of Khovanov-Lauda algebras*,
  J. Eur. Math. Soc. 12 (2010).
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V}
variable {numRed : ℕ} {P : KLRWStructure Γ numRed}
variable {S : Type*} [CommRing S]

/-- A set `C` of states is *homogeneous* if far crossings do not leave it and no state of `C` has
a local configuration at which a relation other than the one for the square of a far crossing
has a constant term. On the free module on such a set the KLRW algebra acts by
`KLRW.homogeneousRep`. -/
structure IsHomogeneousClass (C : Set (KLRWObject P)) : Prop where
  /-- A far crossing of a state of `C` leads to a state of `C`. -/
  afterCross_mem : ∀ {M : KLRWObject P} {k : Fin (P.numStrands - 1)},
    M ∈ C → M.IsFarCross k → M.afterCross k ∈ C
  /-- No state of `C` has two neighbouring black strands with the same label. -/
  not_sameBlack : ∀ {M : KLRWObject P} (k : Fin (P.numStrands - 1)) (i : V),
    M ∈ C → ¬ M.SameBlack k i
  /-- No state of `C` has neighbouring black strands labeled `i`, `j`, `i` with `i` and `j`
  adjacent. -/
  not_braidAdjacent : ∀ {M : KLRWObject P} (k : Fin (P.numStrands - 2)) (i j : V),
    M ∈ C → ¬ M.BraidAdjacent k i j
  /-- In a state of `C`, a red strand between two black strands with the same label does not
  have pairing `1` with this label. Then every term of the correction of the braid relation has
  a dot. -/
  redStrands_ne_one_of_braidRed : ∀ {M : KLRWObject P} {k : Fin (P.numStrands - 2)}
    {m : Fin numRed} {i : V}, M ∈ C → M.BraidRed k m i → P.redStrands m i ≠ 1
  /-- In a state of `C`, a black strand to the right of a red strand pairs positively with its
  label. -/
  redStrands_pos_of_red_black : ∀ {M : KLRWObject P} {k : Fin (P.numStrands - 1)}
    {m : Fin numRed} {i : V}, M ∈ C → M.AtCross k (.red m) (.black i) → 0 < P.redStrands m i
  /-- In a state of `C`, a black strand to the left of a red strand pairs positively with its
  label. -/
  redStrands_pos_of_black_red : ∀ {M : KLRWObject P} {k : Fin (P.numStrands - 1)}
    {m : Fin numRed} {i : V}, M ∈ C → M.AtCross k (.black i) (.red m) → 0 < P.redStrands m i

/-! ## Homogeneous words -/

namespace KLRWObject

variable (M : KLRWObject P)

/-- The moves that act on the basis vector of `M` in a homogeneous representation without killing
it: the identity and the far crossings. -/
def IsHomogeneousMove : StrandGenOp P → Prop
  | .dot _ => False
  | .cross k => M.IsFarCross k
  | .idem => True

@[simp] lemma isHomogeneousMove_dot (p : Fin P.numStrands) :
    M.IsHomogeneousMove (.dot p) ↔ False := Iff.rfl

@[simp] lemma isHomogeneousMove_cross (k : Fin (P.numStrands - 1)) :
    M.IsHomogeneousMove (.cross k) ↔ M.IsFarCross k := Iff.rfl

@[simp] lemma isHomogeneousMove_idem : M.IsHomogeneousMove .idem := trivial

/-- Every move of the word `ops`, applied to `M` from the right to the left, is the identity or a
far crossing. These are the words that act by a matrix unit in a homogeneous representation; all
other words act by zero. -/
def IsHomogeneousWord : List (StrandGenOp P) → Prop
  | [] => True
  | op :: ops => IsHomogeneousWord ops ∧ (strandGenSeqEnd M ops).IsHomogeneousMove op

@[simp] lemma isHomogeneousWord_nil : M.IsHomogeneousWord [] := trivial

@[simp] lemma isHomogeneousWord_cons (op : StrandGenOp P) (ops : List (StrandGenOp P)) :
    M.IsHomogeneousWord (op :: ops) ↔
      M.IsHomogeneousWord ops ∧ (strandGenSeqEnd M ops).IsHomogeneousMove op :=
  Iff.rfl

variable {M} in
/-- The last part of a homogeneous word is homogeneous. -/
lemma IsHomogeneousWord.of_append {ops ops' : List (StrandGenOp P)}
    (h : M.IsHomogeneousWord (ops ++ ops')) : M.IsHomogeneousWord ops' := by
  induction ops with
  | nil => exact h
  | cons op ops ih => exact ih h.1

/-- A word of crossings is homogeneous if and only if all its crossings are far. -/
lemma isHomogeneousWord_map_cross_iff (w : List (Fin (P.numStrands - 1))) :
    M.IsHomogeneousWord (w.map .cross) ↔ M.IsFarWord w := by
  induction w with
  | nil => simp
  | cons k w ih => simp [ih]

/-- A word that contains a dot is not homogeneous. -/
lemma not_isHomogeneousWord_of_dot_mem {ops : List (StrandGenOp P)} {p : Fin P.numStrands}
    (h : .dot p ∈ ops) : ¬ M.IsHomogeneousWord ops := by
  induction ops with
  | nil => simp at h
  | cons op ops ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact fun hw => ih h hw.1

/-- A positive power of a dot is not a homogeneous word. -/
lemma not_isHomogeneousWord_replicate_dot (p : Fin P.numStrands) {n : ℕ} (hn : 0 < n) :
    ¬ M.IsHomogeneousWord (List.replicate n (.dot p)) :=
  M.not_isHomogeneousWord_of_dot_mem (List.mem_replicate.2 ⟨hn.ne', rfl⟩)

variable {M}

/-- A crossing with a red strand on the left is not far. -/
lemma AtCross.not_isFarCross_of_red_left {k : Fin (P.numStrands - 1)} {m : Fin numRed}
    {d : StrandData V numRed} (h : M.AtCross k (.red m) d) : ¬ M.IsFarCross k := by
  simp [IsFarCross, AtCross, h.1]

/-- A crossing with a red strand on the right is not far. -/
lemma AtCross.not_isFarCross_of_red_right {k : Fin (P.numStrands - 1)} {m : Fin numRed}
    {d : StrandData V numRed} (h : M.AtCross k d (.red m)) : ¬ M.IsFarCross k := by
  simp [IsFarCross, AtCross, h.2]

/-- A crossing of two black strands with adjacent labels is not far. -/
lemma AtCross.not_isFarCross_of_adj {k : Fin (P.numStrands - 1)} {i j : V}
    (h : M.AtCross k (.black i) (.black j)) (hij : Γ.Adj i j) : ¬ M.IsFarCross k := by
  rintro ⟨i', j', h', -, hadj⟩
  obtain ⟨rfl⟩ := h.1.symm.trans h'.1
  obtain ⟨rfl⟩ := h.2.symm.trans h'.2
  exact hadj hij

/-- A crossing does not change whether a distant crossing is far. -/
lemma isFarCross_afterCross_of_far {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    (M.afterCross l).IsFarCross k ↔ M.IsFarCross k := by
  simp only [IsFarCross, AtCross, afterCross_strandSeq_apply, adjSwap_adjLeft_of_far h,
    adjSwap_adjRight_of_far h, ite_self]

/-- Crossing the left two strands of a braid, if this crossing is far. -/
lemma AtBraid.afterCross_left {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}
    (h : M.AtBraid k a b c) (hk : M.IsFarCross (braidCrossLeft k)) :
    (M.afterCross (braidCrossLeft k)).AtBraid k b a c :=
  h.afterCross_left_of_not_bothRed hk.not_bothRed

/-- Crossing the right two strands of a braid, if this crossing is far. -/
lemma AtBraid.afterCross_right {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}
    (h : M.AtBraid k a b c) (hk : M.IsFarCross (braidCrossRight k)) :
    (M.afterCross (braidCrossRight k)).AtBraid k a c b :=
  h.afterCross_right_of_not_bothRed hk.not_bothRed

/-- The left crossing of a braid is far if and only if the left two strands are far. -/
lemma AtBraid.isFarCross_left_iff {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}
    (h : M.AtBraid k a b c) : M.IsFarCross (braidCrossLeft k) ↔ StrandData.IsFar Γ a b := by
  rw [isFarCross_iff_isFar, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, h.1, h.2.1]

/-- The right crossing of a braid is far if and only if the right two strands are far. -/
lemma AtBraid.isFarCross_right_iff {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}
    (h : M.AtBraid k a b c) : M.IsFarCross (braidCrossRight k) ↔ StrandData.IsFar Γ b c := by
  rw [isFarCross_iff_isFar, adjLeft_braidCrossRight, adjRight_braidCrossRight, h.2.1, h.2.2]

/-- The strands at a braid are black with labels that are pairwise distinct and not adjacent if and
only if they are pairwise far. -/
lemma AtBraid.exists_black_iff_isFar {k : Fin (P.numStrands - 2)} {a b c : StrandData V numRed}
    (h : M.AtBraid k a b c) :
    (∃ i j l, M.AtBraid k (.black i) (.black j) (.black l) ∧ (i ≠ j ∧ ¬ Γ.Adj i j) ∧
        (i ≠ l ∧ ¬ Γ.Adj i l) ∧ (j ≠ l ∧ ¬ Γ.Adj j l)) ↔
      StrandData.IsFar Γ a b ∧ StrandData.IsFar Γ a c ∧ StrandData.IsFar Γ b c := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  constructor
  · rintro ⟨i, j, l, ⟨hi, hj, hl⟩, hij, hil, hjl⟩
    exact ⟨⟨i, j, ⟨hi, hj⟩, hij⟩, ⟨i, l, ⟨hi, hl⟩, hil⟩, ⟨j, l, ⟨hj, hl⟩, hjl⟩⟩
  · rintro ⟨⟨i, j, ⟨hi, hj⟩, hij⟩, ⟨i', l, ⟨hi', hl⟩, hil⟩, ⟨j', l', ⟨hj', hl'⟩, hjl⟩⟩
    cases hi.symm.trans hi'
    cases hj.symm.trans hj'
    cases hl.symm.trans hl'
    exact ⟨i, j, l, ⟨hi, hj, hl⟩, hij, hil, hjl⟩

/-- Crossing three strands along a braid, starting on the left, is homogeneous if and only if the
strands are black and their labels are pairwise distinct and not adjacent. -/
lemma isHomogeneousWord_braid_left_iff (k : Fin (P.numStrands - 2)) :
    M.IsHomogeneousWord [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] ↔
      ∃ i j l, M.AtBraid k (.black i) (.black j) (.black l) ∧ (i ≠ j ∧ ¬ Γ.Adj i j) ∧
        (i ≠ l ∧ ¬ Γ.Adj i l) ∧ (j ≠ l ∧ ¬ Γ.Adj j l) := by
  simp only [isHomogeneousWord_cons, isHomogeneousWord_nil, true_and, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, isHomogeneousMove_cross]
  have hb : M.AtBraid k _ _ _ := ⟨rfl, rfl, rfl⟩
  rw [hb.exists_black_iff_isFar, and_assoc, ← hb.isFarCross_left_iff]
  refine and_congr_right fun h₁ => ?_
  have hb' := hb.afterCross_left h₁
  rw [← hb'.isFarCross_right_iff]
  exact and_congr_right fun h₂ => (hb'.afterCross_right h₂).isFarCross_left_iff

/-- Crossing three strands along a braid, starting on the right, is homogeneous if and only if the
strands are black and their labels are pairwise distinct and not adjacent. -/
lemma isHomogeneousWord_braid_right_iff (k : Fin (P.numStrands - 2)) :
    M.IsHomogeneousWord [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] ↔
      ∃ i j l, M.AtBraid k (.black i) (.black j) (.black l) ∧ (i ≠ j ∧ ¬ Γ.Adj i j) ∧
        (i ≠ l ∧ ¬ Γ.Adj i l) ∧ (j ≠ l ∧ ¬ Γ.Adj j l) := by
  simp only [isHomogeneousWord_cons, isHomogeneousWord_nil, true_and, strandGenSeqEnd_cons,
    strandGenSeqEnd_nil, StrandGenOp.apply_cross, isHomogeneousMove_cross]
  have hb : M.AtBraid k _ _ _ := ⟨rfl, rfl, rfl⟩
  rw [hb.exists_black_iff_isFar, and_comm (a := StrandData.IsFar Γ _ _),
    and_comm (a := StrandData.IsFar Γ _ _), ← hb.isFarCross_right_iff, and_assoc, and_assoc]
  refine and_congr_right fun h₁ => ?_
  have hb' := hb.afterCross_right h₁
  rw [← hb'.isFarCross_left_iff]
  exact and_congr_right fun h₂ => (hb'.afterCross_left h₂).isFarCross_right_iff

/-- The braid around a red strand that starts on the left is not homogeneous. -/
lemma BraidRed.not_isHomogeneousWord_left {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : M.BraidRed k m i) :
    ¬ M.IsHomogeneousWord [.cross (braidCrossLeft k), .cross (braidCrossRight k),
      .cross (braidCrossLeft k)] := fun hw => by
  obtain ⟨_, _, _, hb, -⟩ := (M.isHomogeneousWord_braid_left_iff k).1 hw
  exact absurd (h.2.1.symm.trans hb.2.1) (by simp)

/-- The braid around a red strand that starts on the right is not homogeneous. -/
lemma BraidRed.not_isHomogeneousWord_right {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V}
    (h : M.BraidRed k m i) :
    ¬ M.IsHomogeneousWord [.cross (braidCrossRight k), .cross (braidCrossLeft k),
      .cross (braidCrossRight k)] := fun hw => by
  obtain ⟨_, _, _, hb, -⟩ := (M.isHomogeneousWord_braid_right_iff k).1 hw
  exact absurd (h.2.1.symm.trans hb.2.1) (by simp)

end KLRWObject

/-- A homogeneous word does not leave a homogeneous set of states. -/
lemma IsHomogeneousClass.strandGenSeqEnd_mem {C : Set (KLRWObject P)} (hC : IsHomogeneousClass C)
    {M : KLRWObject P} (hM : M ∈ C) {ops : List (StrandGenOp P)} (h : M.IsHomogeneousWord ops) :
    strandGenSeqEnd M ops ∈ C := by
  induction ops with
  | nil => exact hM
  | cons op ops ih =>
    cases op with
    | dot p => exact h.2.elim
    | cross k => exact hC.afterCross_mem (ih h.1) h.2
    | idem => exact ih h.1

/-! ## The action of the free algebra -/

section Free

open FreeAlgebra (ι)

variable (S) (C : Set (KLRWObject P))

open Classical in
/-- The action of a generator on the functions on `C`: extend the function by zero to all states,
move its value at the start of the generator to the end of the generator if the move is the
identity or a far crossing, and restrict to `C`. All other generators act by zero. -/
noncomputable def homogeneousGenAction (g : StrandGenerator P) : Module.End S (C → S) :=
  if g.domain.IsHomogeneousMove g.op then
    LinearMap.funLeft S S Subtype.val ∘ₗ LinearMap.single S (fun _ => S) g.codomain ∘ₗ
      LinearMap.proj g.domain ∘ₗ Function.ExtendByZero.linearMap S S Subtype.val
  else 0

open Classical in
lemma homogeneousGenAction_apply (g : StrandGenerator P) (v : C → S) (Z : C) :
    homogeneousGenAction S C g v Z =
      if g.domain.IsHomogeneousMove g.op ∧ Z.val = g.codomain then
        Function.extend Subtype.val v 0 g.domain else 0 := by
  by_cases h : g.domain.IsHomogeneousMove g.op <;>
    simp [homogeneousGenAction, h, LinearMap.funLeft_apply, Pi.single_apply]

/-- The action of the free algebra on the strand generators: each generator acts by
`homogeneousGenAction`. -/
noncomputable def homogeneousRepFree : KLRWFreeAlg S P →ₐ[S] Module.End S (C → S) :=
  FreeAlgebra.lift S (homogeneousGenAction S C)

@[simp] lemma homogeneousRepFree_ι (g : StrandGenerator P) :
    homogeneousRepFree S C (ι S g) = homogeneousGenAction S C g :=
  FreeAlgebra.lift_ι_apply _ _

variable {C}

omit [CommRing S] in
/-- The extension by zero of a function on `C` vanishes outside `C`. -/
lemma extend_val_of_notMem [Zero S] {M : KLRWObject P} (hM : M ∉ C) (v : C → S) :
    Function.extend Subtype.val v 0 M = 0 :=
  Function.extend_apply' _ _ _ (by simpa using hM)

omit [CommRing S] in
/-- The extension by zero of a function on `C` has the same values on `C`. -/
lemma extend_val_of_mem [Zero S] {M : KLRWObject P} (hM : M ∈ C) (v : C → S) :
    Function.extend Subtype.val v 0 M = v ⟨M, hM⟩ :=
  Subtype.val_injective.extend_apply v 0 ⟨M, hM⟩

open Classical in
/-- A homogeneous word acts by the matrix unit from its start to its end, and every other word
acts by zero. -/
theorem homogeneousRepFree_strandGenSeq (hC : IsHomogeneousClass C) (M : KLRWObject P)
    (ops : List (StrandGenOp P)) (v : C → S) (Z : C) :
    homogeneousRepFree S C (strandGenSeq S M ops) v Z =
      if M.IsHomogeneousWord ops ∧ Z.val = strandGenSeqEnd M ops then
        Function.extend Subtype.val v 0 M else 0 := by
  induction ops generalizing Z with
  | nil =>
    rw [show strandGenSeq S M [] = ι S ⟨M, .idem⟩ from rfl, homogeneousRepFree_ι,
      homogeneousGenAction_apply]
    simp
  | cons op ops ih =>
    rw [strandGenSeq_cons, map_mul, Module.End.mul_apply, homogeneousRepFree_ι,
      homogeneousGenAction_apply]
    by_cases hend : strandGenSeqEnd M ops ∈ C
    · rw [extend_val_of_mem S hend, ih]
      simp only [KLRWObject.isHomogeneousWord_cons, StrandGenerator.codomain_mk,
        strandGenSeqEnd_cons]
      split_ifs <;> tauto
    · rw [extend_val_of_notMem S hend, ite_self]
      split_ifs with h
      · exact (extend_val_of_notMem S (fun hM => hend (hC.strandGenSeqEnd_mem hM h.1.1)) v).symm
      · rfl

variable {S} {M : KLRWObject P}

/-- A word that is not homogeneous, or that starts outside `C`, acts by zero. -/
lemma homogeneousRepFree_strandGenSeq_eq_zero (hC : IsHomogeneousClass C)
    {ops : List (StrandGenOp P)} (h : M ∈ C → ¬ M.IsHomogeneousWord ops) :
    homogeneousRepFree S C (strandGenSeq S M ops) = 0 := by
  refine LinearMap.ext fun v => funext fun Z => ?_
  rw [homogeneousRepFree_strandGenSeq S hC]
  by_cases hM : M ∈ C
  · simp [h hM]
  · simp [extend_val_of_notMem S hM]

/-- Two words with the same start and the same end that are both homogeneous or both not
homogeneous act in the same way. -/
lemma homogeneousRepFree_strandGenSeq_congr (hC : IsHomogeneousClass C)
    {ops ops' : List (StrandGenOp P)} (h : M.IsHomogeneousWord ops ↔ M.IsHomogeneousWord ops')
    (hend : strandGenSeqEnd M ops = strandGenSeqEnd M ops') :
    homogeneousRepFree S C (strandGenSeq S M ops) =
      homogeneousRepFree S C (strandGenSeq S M ops') := by
  classical
  refine LinearMap.ext fun v => funext fun Z => ?_
  simp only [homogeneousRepFree_strandGenSeq S hC, h, hend]

end Free

/-! ## The relations -/

section Relations

open FreeAlgebra (ι)

variable {C : Set (KLRWObject P)} {M : KLRWObject P}

/-- A composite of generators with mismatched objects acts by zero (`bad_comp`). -/
lemma homogeneousRepFree_bad_comp {f g : StrandGenerator P} (h : f.codomain ≠ g.domain) :
    homogeneousRepFree S C (ι S g * ι S f) = 0 := by
  classical
  refine LinearMap.ext fun v => funext fun Z => ?_
  rw [map_mul, Module.End.mul_apply, homogeneousRepFree_ι, homogeneousRepFree_ι,
    homogeneousGenAction_apply]
  by_cases hg : g.domain ∈ C
  · rw [extend_val_of_mem S hg, homogeneousGenAction_apply]
    simp [h.symm]
  · simp [extend_val_of_notMem S hg]

/-- Idempotents are left identities (`idem_left`). -/
lemma homogeneousRepFree_idem_left (f : StrandGenerator P) :
    homogeneousRepFree S C (ι S ⟨f.codomain, .idem⟩ * ι S f) =
      homogeneousRepFree S C (ι S f) := by
  classical
  refine LinearMap.ext fun v => funext fun Z => ?_
  rw [map_mul, Module.End.mul_apply]
  simp only [homogeneousRepFree_ι, homogeneousGenAction_apply S C ⟨_, .idem⟩]
  by_cases hZ : Z.val = f.codomain
  · simp [← hZ]
  · simp [hZ, homogeneousGenAction_apply]

/-- Idempotents are right identities (`idem_right`). -/
lemma homogeneousRepFree_idem_right (f : StrandGenerator P) :
    homogeneousRepFree S C (ι S f * ι S ⟨f.domain, .idem⟩) =
      homogeneousRepFree S C (ι S f) := by
  classical
  refine LinearMap.ext fun v => funext fun Z => ?_
  rw [map_mul, Module.End.mul_apply]
  simp only [homogeneousRepFree_ι, homogeneousGenAction_apply]
  by_cases hf : f.domain ∈ C
  · simp [extend_val_of_mem S hf, homogeneousGenAction_apply]
  · simp [extend_val_of_notMem S hf]

/-- The idempotents sum to the identity (`id_sum`). -/
lemma homogeneousRepFree_id_sum :
    homogeneousRepFree S C (∑ M : KLRWObject P, ι S ⟨M, .idem⟩) = 1 := by
  classical
  refine LinearMap.ext fun v => funext fun Z => ?_
  simp [homogeneousGenAction_apply]

/-- The action of the free algebra satisfies the relations without parameters. -/
theorem homogeneousRepFree_eq_of_implicitConRel (hC : IsHomogeneousClass C)
    {x y : KLRWFreeAlg S P} (h : KLRWImplicitConRel x y) :
    homogeneousRepFree S C x = homogeneousRepFree S C y := by
  cases h with
  | dot_on_red M p hp =>
    rw [map_zero, homogeneousRepFree_strandGenSeq_eq_zero hC (by simp)]
  | cross_two_red M k hk =>
    rw [map_zero, homogeneousRepFree_strandGenSeq_eq_zero hC]
    simpa using fun _ (h : M.IsFarCross k) => h.not_bothRed hk
  | bad_comp f g h => rw [homogeneousRepFree_bad_comp h, map_zero]
  | idem_left M f h => exact h ▸ homogeneousRepFree_idem_left f
  | idem_right M f h => exact h ▸ homogeneousRepFree_idem_right f
  | id_sum => rw [homogeneousRepFree_id_sum, map_one]
  | cross_cross_comm M k l h =>
    refine homogeneousRepFree_strandGenSeq_congr hC ?_ (M.afterCross_comm h)
    simp [KLRWObject.isFarCross_afterCross_of_far h, and_comm,
      KLRWObject.isFarCross_afterCross_of_far h.symm]
  | dot_dot_comm M p q | cross_dot_far_comm M k p | dot_slide_left M k | dot_slide_right M k =>
    exact homogeneousRepFree_strandGenSeq_congr hC (by simp) rfl
  | bigon_far M k i j h hij hadj =>
    have hk : M.IsFarCross k := ⟨i, j, h, hij, hadj⟩
    exact homogeneousRepFree_strandGenSeq_congr hC (by simp [hk, hk.afterCross])
      (M.afterCross_afterCross k)
  | braid M k h =>
    exact homogeneousRepFree_strandGenSeq_congr hC
      ((M.isHomogeneousWord_braid_left_iff k).trans (M.isHomogeneousWord_braid_right_iff k).symm)
      (M.afterCross_braid k)

/-- A double crossing that is not far acts by zero. -/
lemma homogeneousRepFree_cross_cross_eq_zero (hC : IsHomogeneousClass C)
    {k : Fin (P.numStrands - 1)} (h : ¬ M.IsFarCross k) :
    homogeneousRepFree S C (strandGenSeq S M [.cross k, .cross k]) = 0 :=
  homogeneousRepFree_strandGenSeq_eq_zero hC (by simp [h])

/-- A positive power of a dot acts by zero. -/
lemma homogeneousRepFree_dotPow_eq_zero (hC : IsHomogeneousClass C) (p : Fin P.numStrands)
    {n : ℕ} (hn : M ∈ C → 0 < n) : homogeneousRepFree S C (dotPow S M p n) = 0 :=
  homogeneousRepFree_strandGenSeq_eq_zero hC fun hM =>
    M.not_isHomogeneousWord_replicate_dot p (hn hM)

/-- Every word that starts outside `C` acts by zero. -/
lemma homogeneousRepFree_strandGenSeq_of_notMem (hC : IsHomogeneousClass C) (hM : M ∉ C)
    (ops : List (StrandGenOp P)) : homogeneousRepFree S C (strandGenSeq S M ops) = 0 :=
  homogeneousRepFree_strandGenSeq_eq_zero hC fun h => absurd h hM

/-- A product of `a` and `b` dots acts by zero if `a + b` is positive. -/
lemma homogeneousRepFree_dotMonomial_eq_zero (hC : IsHomogeneousClass C)
    (p q : Fin P.numStrands) {a b : ℕ} (h : M ∈ C → 0 < a + b) :
    homogeneousRepFree S C (dotMonomial S M p a q b) = 0 := by
  refine homogeneousRepFree_strandGenSeq_eq_zero hC fun hM => ?_
  obtain ha | hb : 0 < a ∨ 0 < b := by have := h hM; omega
  · exact M.not_isHomogeneousWord_of_dot_mem (p := p) (by simp [ha.ne'])
  · exact M.not_isHomogeneousWord_of_dot_mem (p := q) (by simp [hb.ne'])

/-- The correction of the braid relation around a red strand acts by zero: it is a sum of
diagrams with `n - 1` dots, and `n ≠ 1`. -/
lemma homogeneousRepFree_sum_dotMonomial_eq_zero (hC : IsHomogeneousClass C)
    (p q : Fin P.numStrands) {n : ℕ} (hn : M ∈ C → n ≠ 1) :
    homogeneousRepFree S C
      (∑ a ∈ Finset.range n, dotMonomial S M p a q (n - 1 - a)) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun a ha => homogeneousRepFree_dotMonomial_eq_zero hC p q fun hM => ?_
  have := hn hM
  have := Finset.mem_range.1 ha
  omega

/-- The action of the free algebra satisfies the relations with parameters. -/
theorem homogeneousRepFree_eq_of_explicitConRel (θ : KLRWParams S Γ) (hC : IsHomogeneousClass C)
    {x y : KLRWFreeAlg S P} (h : KLRWExplicitConRel θ x y) :
    homogeneousRepFree S C x = homogeneousRepFree S C y := by
  have hzero {M : KLRWObject P} (hM : M ∉ C) (ops : List (StrandGenOp P)) :=
    homogeneousRepFree_strandGenSeq_of_notMem (S := S) hC hM ops
  cases h with
  | bigon_same M k i h => rw [hzero fun hM => hC.not_sameBlack k i hM h, map_zero]
  | bigon_adjacent M k i j hij h =>
    rw [homogeneousRepFree_cross_cross_eq_zero hC (h.not_isFarCross_of_adj hij), map_add,
      map_smul, map_smul, homogeneousRepFree_strandGenSeq_eq_zero hC (by simp),
      homogeneousRepFree_strandGenSeq_eq_zero hC (by simp), smul_zero, smul_zero, add_zero]
  | bigon_red_left M k m i h =>
    rw [homogeneousRepFree_cross_cross_eq_zero hC h.not_isFarCross_of_red_left, map_smul,
      homogeneousRepFree_dotPow_eq_zero hC _ fun hM => hC.redStrands_pos_of_red_black hM h,
      smul_zero]
  | bigon_red_right M k m i h =>
    rw [homogeneousRepFree_cross_cross_eq_zero hC h.not_isFarCross_of_red_right, map_smul,
      homogeneousRepFree_dotPow_eq_zero hC _ fun hM => hC.redStrands_pos_of_black_red hM h,
      smul_zero]
  | braid_adjacent M k i j h =>
    simp [hzero fun hM => hC.not_braidAdjacent k i j hM h]
  | braid_red M k m i h =>
    rw [map_sub, homogeneousRepFree_strandGenSeq_eq_zero hC fun _ => h.not_isHomogeneousWord_left,
      homogeneousRepFree_strandGenSeq_eq_zero hC fun _ => h.not_isHomogeneousWord_right,
      sub_zero, map_smul, homogeneousRepFree_sum_dotMonomial_eq_zero hC _ _ fun hM =>
        hC.redStrands_ne_one_of_braidRed hM h, smul_zero]
  | dot_cross_left M k i h | dot_cross_right M k i h =>
    simp [hzero fun hM => hC.not_sameBlack k i hM h]

/-- The KLRW relations hold in the action of the free algebra. -/
theorem klrwRel_le_ker_homogeneousRepFree (θ : KLRWParams S Γ) (hC : IsHomogeneousClass C) :
    klrwRel θ P ≤ RingCon.ker (homogeneousRepFree S C).toRingHom :=
  RingCon.ringConGen_le.2 fun _ _ h => (RingCon.ker_apply _).2 <|
    h.elim (homogeneousRepFree_eq_of_implicitConRel hC)
      (homogeneousRepFree_eq_of_explicitConRel θ hC)

end Relations

/-! ## The homogeneous representation -/

variable (θ : KLRWParams S Γ) {C : Set (KLRWObject P)}

/-- **The homogeneous representation** of the KLRW algebra on the free module on a homogeneous
set `C` of states. The idempotent of a state of `C` is the projection to its basis vector, a far
crossing of a state of `C` takes its basis vector to the basis vector of the crossed state, and
all other generators act by zero. -/
noncomputable def homogeneousRep (hC : IsHomogeneousClass C) :
    KLRWAlg θ P →ₐ[S] Module.End S (C → S) :=
  (klrwRel θ P).liftₐ (homogeneousRepFree S C) (klrwRel_le_ker_homogeneousRepFree θ hC)

variable (hC : IsHomogeneousClass C) {X Y : KLRWObject P}

/-- A word acts in the homogeneous representation as in the action of the free algebra. -/
lemma homogeneousRep_wordMorph (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    homogeneousRep θ hC (wordMorph θ M ops) = homogeneousRepFree S C (strandGenSeq S M ops) :=
  rfl

/-- The canonical morphism from `Y` to `X`, two states of `C` in one far class, takes the basis
vector of `Y` to the basis vector of `X` and all other basis vectors to zero. -/
theorem homogeneousRep_farMorph (hX : X ∈ C) (hY : Y ∈ C) (h : X.IsFarReachable Y)
    (v : C → S) :
    homogeneousRep θ hC (farMorph θ X Y) v = Pi.single ⟨X, hX⟩ (v ⟨Y, hY⟩) := by
  classical
  obtain ⟨w, hw, hend⟩ := h
  funext Z
  rw [farMorph_eq_wordMorph θ hw hend, homogeneousRep_wordMorph,
    homogeneousRepFree_strandGenSeq S hC, hend, extend_val_of_mem S hY]
  simp [Y.isHomogeneousWord_map_cross_iff, hw, Pi.single_apply, Subtype.ext_iff]

/-- The idempotent of a state outside `C` acts by zero. -/
theorem homogeneousRep_idemMorph_of_notMem {M : KLRWObject P} (hM : M ∉ C) :
    homogeneousRep θ hC (idemMorph θ M) = 0 := by
  rw [← wordMorph_nil, homogeneousRep_wordMorph, homogeneousRepFree_strandGenSeq_of_notMem hC hM]

/-- If no state of `C` is violated, the two-sided ideal `A f A` acts by zero in the homogeneous
representation. -/
theorem homogeneousRep_eq_zero_of_mem_span_violatedIdem (hviol : ∀ M ∈ C, ¬ IsViolated M)
    {x : KLRWAlg θ P} (hx : x ∈ TwoSidedIdeal.span {violatedIdem θ P}) :
    homogeneousRep θ hC x = 0 := by
  have hf : homogeneousRep θ hC (violatedIdem θ P) = 0 := by
    rw [violatedIdem, map_sum]
    exact Finset.sum_eq_zero fun M hM => homogeneousRep_idemMorph_of_notMem θ hC fun h =>
      hviol M h (Finset.mem_filter.1 hM).2
  refine (TwoSidedIdeal.mem_ker (homogeneousRep θ hC)).1 (TwoSidedIdeal.span_le.2 ?_ hx)
  simpa [TwoSidedIdeal.mem_ker] using hf

open Classical in
/-- For a state `Y` of a homogeneous set, there is a linear functional on the KLRW algebra with
the value `1` on the homogeneous words that start at `Y` and `0` on all other words that start at
`Y`. -/
theorem exists_linearMap_wordMorph_eq_ite {S : Type*} [CommRing S] (θ : KLRWParams S Γ)
    {C : Set (KLRWObject P)} (hC : IsHomogeneousClass C) {Y : KLRWObject P} (hY : Y ∈ C) :
    ∃ χ : KLRWAlg θ P →ₗ[S] S, ∀ ops : List (StrandGenOp P),
      χ (wordMorph θ Y ops) = if Y.IsHomogeneousWord ops then 1 else 0 := by
  -- the sum of the coordinates of the image of the basis vector of `Y`
  refine ⟨(∑ Z : C, LinearMap.proj Z) ∘ₗ LinearMap.applyₗ (Pi.single ⟨Y, hY⟩ 1) ∘ₗ
    (homogeneousRep θ hC).toLinearMap, fun ops => ?_⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
    LinearMap.sum_apply, LinearMap.proj_apply, homogeneousRep_wordMorph,
    homogeneousRepFree_strandGenSeq S hC, extend_val_of_mem S hY, Pi.single_eq_same]
  by_cases h : Y.IsHomogeneousWord ops
  · rw [Finset.sum_eq_single_of_mem ⟨_, hC.strandGenSeqEnd_mem hY h⟩ (Finset.mem_univ _)]
    · simp [h]
    · exact fun Z _ hZ => ite_eq_right fun hZ' => hZ (Subtype.ext hZ'.2)
  · simp [h]

end KLRW
