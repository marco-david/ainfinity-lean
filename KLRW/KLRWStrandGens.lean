/-
Copyright (c) 2026 Lillian Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lillian Liu, Marco David
-/

module
public import Mathlib
public import KLRW.KLRWObjects

/-! # Generators of the KLRW algebra
Need to do: Add summary about file here -/

@[expose] public section
namespace KLRW
open FreeAlgebra (ι)

/-! ## Adjacent strands

A crossing index `k : Fin (n - 1)` names the crossing `ψ_k` of the adjacent strands `adjLeft k`
and `adjRight k`; `adjSwap k` swaps those two strands. A braid index `k : Fin (n - 2)` names the
three strands `braidLeft k`, `braidMid k`, `braidRight k` and the two crossings
`braidCrossLeft k`, `braidCrossRight k` between them. -/

/-- The left strand of the adjacent pair indexed by `k`. -/
def adjLeft {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k, by omega⟩

/-- The right strand of the adjacent pair indexed by `k`. -/
def adjRight {n : ℕ} (k : Fin (n - 1)) : Fin n := ⟨k + 1, by omega⟩

@[simp] lemma val_adjLeft {n : ℕ} (k : Fin (n - 1)) : (adjLeft k).val = k.val := rfl

@[simp] lemma val_adjRight {n : ℕ} (k : Fin (n - 1)) : (adjRight k).val = k.val + 1 := rfl

lemma adjLeft_ne_adjRight {n : ℕ} (k : Fin (n - 1)) : adjLeft k ≠ adjRight k :=
  fun h => by simpa using congrArg Fin.val h

/-- The permutation swapping the two strands crossed at `k`. -/
def adjSwap {n : ℕ} (k : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (adjLeft k) (adjRight k)

/-- `adjSwap k` exchanges positions `k` and `k + 1` and fixes every other position. -/
lemma adjSwap_val {n : ℕ} (k : Fin (n - 1)) (p : Fin n) :
    (adjSwap k p).val =
      if p.val = k.val then k.val + 1 else if p.val = k.val + 1 then k.val else p.val := by
  simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all

@[simp] lemma adjSwap_adjLeft {n : ℕ} (k : Fin (n - 1)) : adjSwap k (adjLeft k) = adjRight k :=
  Equiv.swap_apply_left _ _

@[simp] lemma adjSwap_adjRight {n : ℕ} (k : Fin (n - 1)) : adjSwap k (adjRight k) = adjLeft k :=
  Equiv.swap_apply_right _ _

lemma adjSwap_apply_of_ne {n : ℕ} (k : Fin (n - 1)) {p : Fin n}
    (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) : adjSwap k p = p :=
  Equiv.swap_apply_of_ne_of_ne h₁ h₂

/-- `adjSwap k` keeps every pair of positions other than `(k, k + 1)` in order. -/
lemma adjSwap_lt_adjSwap {n : ℕ} (k : Fin (n - 1)) {p q : Fin n} (hpq : p < q)
    (h : ¬ (p = adjLeft k ∧ q = adjRight k)) : adjSwap k p < adjSwap k q := by
  have h' : ¬ (p.val = k.val ∧ q.val = k.val + 1) := fun ⟨h₁, h₂⟩ =>
    h ⟨Fin.ext (h₁.trans (val_adjLeft k).symm), Fin.ext (h₂.trans (val_adjRight k).symm)⟩
  rw [Fin.lt_def] at hpq ⊢
  rw [adjSwap_val, adjSwap_val]
  split_ifs <;> omega

/-- The left strand of the braid at `k` (position `k`). -/
def braidLeft {n : ℕ} (k : Fin (n - 2)) : Fin n := ⟨k, by omega⟩

/-- The middle strand of the braid at `k` (position `k + 1`). -/
def braidMid {n : ℕ} (k : Fin (n - 2)) : Fin n := ⟨k + 1, by omega⟩

/-- The right strand of the braid at `k` (position `k + 2`). -/
def braidRight {n : ℕ} (k : Fin (n - 2)) : Fin n := ⟨k + 2, by omega⟩

/-- The crossing between the left and middle strands of the braid at `k`. -/
def braidCrossLeft {n : ℕ} (k : Fin (n - 2)) : Fin (n - 1) := ⟨k, by omega⟩

/-- The crossing between the middle and right strands of the braid at `k`. -/
def braidCrossRight {n : ℕ} (k : Fin (n - 2)) : Fin (n - 1) := ⟨k + 1, by omega⟩

@[simp] lemma val_braidLeft {n : ℕ} (k : Fin (n - 2)) : (braidLeft k).val = k.val := rfl
@[simp] lemma val_braidMid {n : ℕ} (k : Fin (n - 2)) : (braidMid k).val = k.val + 1 := rfl
@[simp] lemma val_braidRight {n : ℕ} (k : Fin (n - 2)) : (braidRight k).val = k.val + 2 := rfl
@[simp] lemma val_braidCrossLeft {n : ℕ} (k : Fin (n - 2)) : (braidCrossLeft k).val = k.val := rfl
@[simp] lemma val_braidCrossRight {n : ℕ} (k : Fin (n - 2)) :
    (braidCrossRight k).val = k.val + 1 := rfl

@[simp] lemma adjLeft_braidCrossLeft {n : ℕ} (k : Fin (n - 2)) :
    adjLeft (braidCrossLeft k) = braidLeft k := rfl
@[simp] lemma adjRight_braidCrossLeft {n : ℕ} (k : Fin (n - 2)) :
    adjRight (braidCrossLeft k) = braidMid k := rfl
@[simp] lemma adjLeft_braidCrossRight {n : ℕ} (k : Fin (n - 2)) :
    adjLeft (braidCrossRight k) = braidMid k := rfl
@[simp] lemma adjRight_braidCrossRight {n : ℕ} (k : Fin (n - 2)) :
    adjRight (braidCrossRight k) = braidRight k := rfl

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}

/-! ## Strand generators

A generator is a local move (`StrandGenOp`) at an object, like the generators `y_k e(𝐢)`,
`ψ_k e(𝐢)` and `e(𝐢)` of the literature. -/

/-- A local move: a dot, a crossing, or the identity. -/
inductive StrandGenOp (P : KLRWStructure Γ numRed) where
  /-- Put a dot on a strand. -/
  | dot : Fin P.numStrands → StrandGenOp P
  /-- Cross two adjacent strands. -/
  | cross : Fin (P.numStrands - 1) → StrandGenOp P
  /-- Do nothing. -/
  | idem : StrandGenOp P
  deriving Repr

/-- A generator of the KLRW algebra: the move `op` at the object `domain`. -/
structure StrandGenerator (P : KLRWStructure Γ numRed) where
  /-- The object the generator starts from. -/
  domain : KLRWObject P
  /-- The move. -/
  op : StrandGenOp P

/-- The free `S`-algebra on the strand generators. -/
abbrev KLRWFreeAlg (S : Type*) [CommRing S] (P : KLRWStructure Γ numRed) :=
  FreeAlgebra S (StrandGenerator P)

variable {P : KLRWStructure Γ numRed}

/-! ## The strands at a crossing or a braid

Which strands meet at the crossing `k` or at the braid `k` of an object. These are the conditions
under which the KLRW relations (`KLRWAlgebra.lean`) apply; `BothRed` is also needed here, to define
`KLRWObject.afterCross`. -/

/-- The two strands crossed at `k` in `M` are both red. -/
def KLRWObject.BothRed (M : KLRWObject P) (k : Fin (P.numStrands - 1)) : Prop :=
  (M.strandSeq (adjLeft k)).color = .red ∧ (M.strandSeq (adjRight k)).color = .red

instance (M : KLRWObject P) (k : Fin (P.numStrands - 1)) : Decidable (M.BothRed k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The strands crossed at `k` in `M` are `d` (left) and `d'` (right). -/
def KLRWObject.AtCross (M : KLRWObject P) (k : Fin (P.numStrands - 1))
    (d d' : StrandData V numRed) : Prop :=
  M.strandSeq (adjLeft k) = d ∧ M.strandSeq (adjRight k) = d'

/-- The strands of the braid at `k` in `M` are `d₁`, `d₂`, `d₃`. -/
def KLRWObject.AtBraid (M : KLRWObject P) (k : Fin (P.numStrands - 2))
    (d₁ d₂ d₃ : StrandData V numRed) : Prop :=
  M.strandSeq (braidLeft k) = d₁ ∧ M.strandSeq (braidMid k) = d₂ ∧
    M.strandSeq (braidRight k) = d₃

/-- The strands crossed at `k` are both black with label `i`. -/
def KLRWObject.SameBlack (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (i : V) : Prop :=
  M.AtCross k (.black i) (.black i)

/-- The braid at `k` is black `i`, black `j`, black `i`, with `i` and `j` adjacent. -/
def KLRWObject.BraidAdjacent (M : KLRWObject P) (k : Fin (P.numStrands - 2)) (i j : V) :
    Prop :=
  Γ.Adj i j ∧ M.AtBraid k (.black i) (.black j) (.black i)

/-- The braid at `k` is black `i`, red `m`, black `i`. -/
def KLRWObject.BraidRed (M : KLRWObject P) (k : Fin (P.numStrands - 2)) (m : Fin numRed)
    (i : V) : Prop :=
  M.AtBraid k (.black i) (.red m) (.black i)

/-- The braid at `k` has a correction term. -/
def KLRWObject.BraidHasCorrection (M : KLRWObject P) (k : Fin (P.numStrands - 2)) : Prop :=
  (∃ i j, M.BraidAdjacent k i j) ∨ (∃ m i, M.BraidRed k m i)

/-! ## Crossing strands -/

/-- The object obtained from `M` by crossing the strands at positions `k` and `k + 1`. Red
strands cannot cross, so at a crossing of two red strands this is `M` (and the crossing is zero
in the algebra). -/
def KLRWObject.afterCross (M : KLRWObject P) (k : Fin (P.numStrands - 1)) : KLRWObject P :=
  if h : M.BothRed k then M else
  { strandSeq := M.strandSeq ∘ adjSwap k
    content_eq := (content_comp_perm _ _ _).trans M.content_eq
    red_ordered := by
      intro p q m m' hp hq hpq
      refine M.red_ordered hp hq (adjSwap_lt_adjSwap k hpq ?_)
      rintro ⟨rfl, rfl⟩
      simp only [Function.comp_apply, adjSwap_adjLeft, adjSwap_adjRight] at hp hq
      unfold KLRWObject.BothRed at h
      exact h ⟨by simp [hq], by simp [hp]⟩ }

lemma KLRWObject.afterCross_of_bothRed (M : KLRWObject P) {k : Fin (P.numStrands - 1)}
    (h : M.BothRed k) : M.afterCross k = M :=
  dite_eq_left h

lemma KLRWObject.afterCross_strandSeq (M : KLRWObject P) {k : Fin (P.numStrands - 1)}
    (h : ¬ M.BothRed k) : (M.afterCross k).strandSeq = M.strandSeq ∘ adjSwap k := by
  unfold KLRWObject.afterCross
  rw [dite_eq_right h]

/-! ## Applying moves, and products of generators -/

variable {S : Type*} [CommRing S]
variable (M : KLRWObject P)

/-- The object obtained by applying `op` to `M`. -/
def StrandGenOp.apply : StrandGenOp P → KLRWObject P
  | .dot _ => M
  | .cross k => M.afterCross k
  | .idem => M

@[simp] lemma StrandGenOp.apply_dot (p : Fin P.numStrands) : (StrandGenOp.dot p).apply M = M :=
  rfl
@[simp] lemma StrandGenOp.apply_cross (k : Fin (P.numStrands - 1)) :
    (StrandGenOp.cross k).apply M = M.afterCross k := rfl
@[simp] lemma StrandGenOp.apply_idem : (StrandGenOp.idem : StrandGenOp P).apply M = M := rfl

/-- The object a generator ends at. -/
def StrandGenerator.codomain (g : StrandGenerator P) : KLRWObject P :=
  g.op.apply g.domain

@[simp] lemma StrandGenerator.codomain_mk (op : StrandGenOp P) :
    (StrandGenerator.mk M op).codomain = op.apply M := rfl

/-- The object reached from `M` after applying `ops`, right to left. -/
def strandGenSeqEnd (ops : List (StrandGenOp P)) : KLRWObject P :=
  ops.foldr (fun op N => op.apply N) M

@[simp] lemma strandGenSeqEnd_nil : strandGenSeqEnd M [] = M := rfl

/-- The first move of the list is applied last. -/
@[simp] lemma strandGenSeqEnd_cons (op : StrandGenOp P) (ops : List (StrandGenOp P)) :
    strandGenSeqEnd M (op :: ops) = op.apply (strandGenSeqEnd M ops) := rfl

/-- Applying `ops₁ ++ ops₂` means applying `ops₂` first, then `ops₁`. -/
lemma strandGenSeqEnd_append (ops₁ ops₂ : List (StrandGenOp P)) :
    strandGenSeqEnd M (ops₁ ++ ops₂) = strandGenSeqEnd (strandGenSeqEnd M ops₂) ops₁ := by
  simp only [strandGenSeqEnd, List.foldr_append]

/-- The last move of the list is applied first. -/
@[simp] lemma strandGenSeqEnd_append_singleton (ops : List (StrandGenOp P)) (op : StrandGenOp P) :
    strandGenSeqEnd M (ops ++ [op]) = strandGenSeqEnd (op.apply M) ops :=
  strandGenSeqEnd_append M ops [op]

variable (S) in
/-- The product of the generators described by `ops`, applied right to left starting at `M`. -/
def strandGenSeq : List (StrandGenOp P) → KLRWFreeAlg S P
  | [] => ι S (StrandGenerator.mk M .idem)
  | op :: ops => ι S (StrandGenerator.mk (strandGenSeqEnd M ops) op) * strandGenSeq ops

lemma strandGenSeq_cons (op : StrandGenOp P) (ops : List (StrandGenOp P)) :
    strandGenSeq S M (op :: ops) =
      ι S (StrandGenerator.mk (strandGenSeqEnd M ops) op) * strandGenSeq S M ops :=
  rfl

variable (S) in
/-- `y_pⁿ`: `n` dots on strand `p` of `M`. -/
def dotPow (p : Fin P.numStrands) (n : ℕ) : KLRWFreeAlg S P :=
  strandGenSeq S M (List.replicate n (.dot p))

variable (S) in
/-- `y_p^a y_q^b` at `M`. -/
def dotMonomial (p : Fin P.numStrands) (a : ℕ) (q : Fin P.numStrands) (b : ℕ) :
    KLRWFreeAlg S P :=
  strandGenSeq S M (List.replicate a (.dot p) ++ List.replicate b (.dot q))

end KLRW
