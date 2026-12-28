/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.BaseChange

/-! # Rescaling the generators of the KLRW algebra

Multiplying every generator of the KLRW algebra by a scalar turns the relations with parameters
`θ` into the relations with other parameters `θ'`. This file defines the scalars and shows that
the rescaled generators satisfy the relations for `θ'`, on the level of the free algebra.

## The rescaling

A rescaling `ρ : KLRWRescaling S Γ` consists of scalars `β i = ρ.dot i`, `γ i j = ρ.cross i j`
and `δ i = ρ.red i`. It multiplies

* a dot on a black strand labeled `i` by `β i`, and a dot on a red strand by `1`;
* a crossing of black strands labeled `i` (left) and `j` (right) by `γ i j`;
* a crossing of the red strand `m` (left) and a black strand `i` (right) by `δ i ^ ⟨αᵢ^∨, λₘ⟩`,
  and a crossing of a black strand and a red strand (right) by `1`;
* a crossing of two red strands by `0` (it is zero in the KLRW algebra anyway);
* an idempotent by `1`.

## Compatibility

The rescaled generators satisfy the relations for `θ'` under the four conditions of
`KLRWRescaling.IsCompatible`. When the scalars are units, they say `θ'.r i = θ.r i / (β i γ i i)`,
`θ'.t (i, j) = β i θ.t (i, j) / (γ i j γ j i)`, `θ'.u i = β i θ.u i / δ i`, and
`γ i j γ j i = 1` for distinct non-adjacent `i` and `j`.

A crossing of two red strands gets the scalar `0` because of the braid relation at a red, a black
and a red strand: its two words cross the black strand with different red strands, so their other
scalars differ. Both words are zero in the KLRW algebra.

## Main definitions

* `KLRW.KLRWRescaling`: the scalars of a rescaling.
* `KLRW.KLRWRescaling.opScale`, `KLRW.KLRWRescaling.seqScale`: the scalar of a generator and of
  a word.
* `KLRW.KLRWRescaling.freeMap`: the algebra endomorphism of the free algebra that multiplies
  every generator by its scalar.
* `KLRW.KLRWRescaling.IsCompatible`: the condition under which the rescaling carries the
  relations for `θ` to those for `θ'`.
* `KLRW.KLRWRescaling.map φ ρ`: the image of the rescaling `ρ` under a ring homomorphism `φ`.

## Main statements

* `KLRW.KLRWRescaling.freeMap_strandGenSeq`: a word is multiplied by the product of the scalars
  of its generators.
* `KLRW.KLRWRescaling.klrwRel_freeMap`: the rescaling carries the KLRW congruence for `θ` into
  the one for `θ'`.
* `KLRW.KLRWRescaling.IsCompatible.map`: if `ρ` carries `θ` to `θ'`, then its image under `φ`
  carries `θ.map φ` to `θ'.map φ`.
-/

@[expose] public section

namespace KLRW

open FreeAlgebra (ι)

variable {V : Type*} {Γ : SimpleGraph V} {S : Type*}

/-- The scalars of a rescaling of the generators of the KLRW algebra: a dot on a black strand
labeled `i` is multiplied by `dot i`, a crossing of black strands labeled `i` (left) and `j`
(right) by `cross i j`, and a crossing of the red strand `m` (left) with a black strand labeled `i`
by `red i ^ ⟨αᵢ^∨, λₘ⟩`. -/
structure KLRWRescaling (S : Type*) (Γ : SimpleGraph V) where
  /-- The scalar of a dot on a black strand labeled `i`. -/
  dot : V → S
  /-- The scalar of a crossing of black strands labeled `i` (left) and `j` (right). -/
  cross : V → V → S
  /-- The scalar `δ i` of a crossing of a red strand (left) with a black strand labeled `i`:
  the crossing with the red strand `m` is multiplied by `δ i ^ ⟨αᵢ^∨, λₘ⟩`. -/
  red : V → S

namespace KLRWRescaling

variable [CommRing S] (ρ : KLRWRescaling S Γ)

/-- The rescaling `ρ` carries the relations of the KLRW algebra with parameters `θ` to those with
parameters `θ'`. With `β = ρ.dot`, `γ = ρ.cross` and `δ = ρ.red`, this asks
`θ.r i = β i γ i i θ'.r i`, `β i θ.t (i, j) = γ i j γ j i θ'.t (i, j)`,
`β i θ.u i = δ i θ'.u i`, and `γ i j γ j i = 1` for distinct non-adjacent `i` and `j`. -/
structure IsCompatible (θ θ' : KLRWParams S Γ) : Prop where
  r_eq : ∀ i, θ.r i = ρ.dot i * ρ.cross i i * θ'.r i
  t_eq : ∀ d : Γ.Dart,
    ρ.dot d.fst * θ.t d = ρ.cross d.fst d.snd * ρ.cross d.snd d.fst * θ'.t d
  u_eq : ∀ i, ρ.dot i * θ.u i = ρ.red i * θ'.u i
  cross_mul_cross : ∀ i j, i ≠ j → ¬ Γ.Adj i j → ρ.cross i j * ρ.cross j i = 1

/-- The rescaling `ρ'` undoes the rescaling `ρ`: their scalars are inverse to each other. -/
structure IsInverse (ρ ρ' : KLRWRescaling S Γ) : Prop where
  dot_mul : ∀ i, ρ.dot i * ρ'.dot i = 1
  cross_mul : ∀ i j, ρ.cross i j * ρ'.cross i j = 1
  red_mul : ∀ i, ρ.red i * ρ'.red i = 1

variable {ρ}

lemma IsInverse.symm {ρ' : KLRWRescaling S Γ} (h : ρ.IsInverse ρ') : ρ'.IsInverse ρ :=
  ⟨fun i => by rw [mul_comm, h.dot_mul], fun i j => by rw [mul_comm, h.cross_mul],
    fun i => by rw [mul_comm, h.red_mul]⟩

/-- If `ρ` carries the parameters `θ` to `θ'` and `ρ'` undoes `ρ`, then `ρ'` carries `θ'` to
`θ`. -/
lemma IsCompatible.symm {θ θ' : KLRWParams S Γ} {ρ' : KLRWRescaling S Γ}
    (hρ : ρ.IsCompatible θ θ') (h : ρ.IsInverse ρ') : ρ'.IsCompatible θ' θ where
  r_eq i := by
    linear_combination (-(ρ'.dot i * ρ'.cross i i)) * hρ.r_eq i - θ'.r i * h.cross_mul i i -
      θ'.r i * ρ.cross i i * ρ'.cross i i * h.dot_mul i
  t_eq d := by
    linear_combination (-(ρ'.cross d.fst d.snd * ρ'.cross d.snd d.fst * ρ'.dot d.fst)) *
      hρ.t_eq d + ρ'.cross d.fst d.snd * ρ'.cross d.snd d.fst * θ.t d * h.dot_mul d.fst -
      ρ'.dot d.fst * θ'.t d * h.cross_mul d.fst d.snd -
      ρ'.dot d.fst * θ'.t d * ρ.cross d.fst d.snd * ρ'.cross d.fst d.snd *
        h.cross_mul d.snd d.fst
  u_eq i := by
    linear_combination (-(ρ'.red i * ρ'.dot i)) * hρ.u_eq i - ρ'.dot i * θ'.u i * h.red_mul i +
      ρ'.red i * θ.u i * h.dot_mul i
  cross_mul_cross i j hij hadj := by
    linear_combination (-(ρ'.cross i j * ρ'.cross j i)) * hρ.cross_mul_cross i j hij hadj +
      ρ.cross j i * ρ'.cross j i * h.cross_mul i j + h.cross_mul j i

/-! ## The image under a ring homomorphism -/

section Map

variable {T : Type*} [CommRing T] (φ : S →+* T)

/-- The image of a rescaling under a ring homomorphism: `φ` is applied to every scalar. -/
def map (ρ : KLRWRescaling S Γ) : KLRWRescaling T Γ where
  dot i := φ (ρ.dot i)
  cross i j := φ (ρ.cross i j)
  red i := φ (ρ.red i)

@[simp] lemma map_dot (ρ : KLRWRescaling S Γ) (i : V) :
    (ρ.map φ).dot i = φ (ρ.dot i) := rfl

@[simp] lemma map_cross (ρ : KLRWRescaling S Γ) (i j : V) :
    (ρ.map φ).cross i j = φ (ρ.cross i j) := rfl

@[simp] lemma map_red (ρ : KLRWRescaling S Γ) (i : V) :
    (ρ.map φ).red i = φ (ρ.red i) := rfl

/-- If `ρ` carries the parameters `θ` to `θ'`, then its image under `φ` carries `θ.map φ` to
`θ'.map φ`. -/
lemma IsCompatible.map {θ θ' : KLRWParams S Γ} (hρ : ρ.IsCompatible θ θ') :
    (ρ.map φ).IsCompatible (θ.map φ) (θ'.map φ) where
  r_eq i := by simpa using congrArg φ (hρ.r_eq i)
  t_eq d := by simpa using congrArg φ (hρ.t_eq d)
  u_eq i := by simpa using congrArg φ (hρ.u_eq i)
  cross_mul_cross i j hij hadj := by simpa using congrArg φ (hρ.cross_mul_cross i j hij hadj)

/-- `IsCompatible.map` for parameters that are themselves a specialization `θ.map f`: the image of
`ρ` carries `θ.map (φ.comp f)` to `θ'.map φ`. The two forms of the parameters are equal by
definition; this form is the one that `KLRWCat.rescale` needs after
`KLRWCat.baseChange (φ.comp f) θ`. -/
lemma IsCompatible.map_comp {R : Type*} [CommRing R] {f : R →+* S} {θ : KLRWParams R Γ}
    {θ' : KLRWParams S Γ} (hρ : ρ.IsCompatible (θ.map f) θ') :
    (ρ.map φ).IsCompatible (θ.map (φ.comp f)) (θ'.map φ) :=
  hρ.map φ

/-- The images of inverse rescalings are inverse. -/
lemma IsInverse.map {ρ' : KLRWRescaling S Γ} (h : ρ.IsInverse ρ') :
    (ρ.map φ).IsInverse (ρ'.map φ) where
  dot_mul i := by simpa using congrArg φ (h.dot_mul i)
  cross_mul i j := by simpa using congrArg φ (h.cross_mul i j)
  red_mul i := by simpa using congrArg φ (h.red_mul i)

end Map

variable (ρ)

/-! ## The scalars of the generators -/

variable {numRed : ℕ} (P : KLRWStructure Γ numRed)

/-- The scalar of a crossing of the strands `a` (left) and `b` (right): `cross i j` for black
strands labeled `i` and `j`, `red i ^ ⟨αᵢ^∨, λₘ⟩` for the red strand `m` and a black strand
labeled `i`, `1` for a black strand and a red strand, and `0` for two red strands. -/
def crossScale : StrandData V numRed → StrandData V numRed → S
  | .black i, .black j => ρ.cross i j
  | .black _, .red _ => 1
  | .red m, .black i => ρ.red i ^ P.redStrands m i
  | .red _, .red _ => 0

/-- The scalar of a dot on the strand `a`: `dot i` on a black strand labeled `i`, and `1` on a
red strand. -/
def dotScale : StrandData V numRed → S
  | .black i => ρ.dot i
  | .red _ => 1

@[simp] lemma crossScale_black_black (i j : V) :
    ρ.crossScale P (.black i) (.black j) = ρ.cross i j := rfl

@[simp] lemma crossScale_black_red (i : V) (m : Fin numRed) :
    ρ.crossScale P (.black i) (.red m) = 1 := rfl

@[simp] lemma crossScale_red_black (m : Fin numRed) (i : V) :
    ρ.crossScale P (.red m) (.black i) = ρ.red i ^ P.redStrands m i := rfl

@[simp] lemma crossScale_red_red (m m' : Fin numRed) :
    ρ.crossScale P (.red m) (.red m') = 0 := rfl

@[simp] lemma dotScale_black (i : V) : ρ.dotScale (.black i : StrandData V numRed) = ρ.dot i :=
  rfl

@[simp] lemma dotScale_red (m : Fin numRed) : ρ.dotScale (.red m : StrandData V numRed) = 1 :=
  rfl

/-- A crossing of two strands of color red has scalar `0`. -/
lemma crossScale_of_color_eq_red {a b : StrandData V numRed} (ha : a.color = .red)
    (hb : b.color = .red) : ρ.crossScale P a b = 0 := by
  rw [a.eq_red_redIndex ha, b.eq_red_redIndex hb, crossScale_red_red]

/-- A dot on a strand of color red has scalar `1`. -/
lemma dotScale_of_color_eq_red {a : StrandData V numRed} (ha : a.color = .red) :
    ρ.dotScale a = 1 := by
  rw [a.eq_red_redIndex ha, dotScale_red]

variable [DecidableEq V] [Fintype V] {P}

/-- The scalar of the move `op` applied at the object `M`. -/
def opScale (M : KLRWObject P) : StrandGenOp P → S
  | .dot p => ρ.dotScale (M.strandSeq p)
  | .cross k => ρ.crossScale P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k))
  | .idem => 1

@[simp] lemma opScale_dot (M : KLRWObject P) (p : Fin P.numStrands) :
    ρ.opScale M (.dot p) = ρ.dotScale (M.strandSeq p) := rfl

@[simp] lemma opScale_cross (M : KLRWObject P) (k : Fin (P.numStrands - 1)) :
    ρ.opScale M (.cross k) =
      ρ.crossScale P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) := rfl

@[simp] lemma opScale_idem (M : KLRWObject P) : ρ.opScale M .idem = 1 := rfl

/-- The scalar of the word `strandGenSeq S M ops`: the product of the scalars of its moves, each
at the object where it is applied. -/
def seqScale (M : KLRWObject P) : List (StrandGenOp P) → S
  | [] => 1
  | op :: ops => ρ.opScale (strandGenSeqEnd M ops) op * seqScale M ops

@[simp] lemma seqScale_nil (M : KLRWObject P) : ρ.seqScale M [] = 1 := rfl

@[simp] lemma seqScale_cons (M : KLRWObject P) (op : StrandGenOp P)
    (ops : List (StrandGenOp P)) :
    ρ.seqScale M (op :: ops) = ρ.opScale (strandGenSeqEnd M ops) op * ρ.seqScale M ops := rfl

lemma seqScale_append (M : KLRWObject P) (ops₁ ops₂ : List (StrandGenOp P)) :
    ρ.seqScale M (ops₁ ++ ops₂) =
      ρ.seqScale (strandGenSeqEnd M ops₂) ops₁ * ρ.seqScale M ops₂ := by
  induction ops₁ with
  | nil => simp
  | cons op ops ih => rw [List.cons_append, seqScale_cons, seqScale_cons, ih,
      strandGenSeqEnd_append, mul_assoc]

@[simp] lemma seqScale_replicate_dot (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    ρ.seqScale M (List.replicate n (.dot p)) = ρ.dotScale (M.strandSeq p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, seqScale_cons, ih, strandGenSeqEnd_replicate_dot,
      opScale_dot, pow_succ']

/-! ## The scalars after a crossing -/

section AfterCross

variable (M : KLRWObject P)

/-- A crossing of two red strands has scalar `0`. -/
lemma crossScale_of_bothRed {k : Fin (P.numStrands - 1)} (h : M.BothRed k) :
    ρ.crossScale P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) = 0 :=
  ρ.crossScale_of_color_eq_red P h.1 h.2

/-- Crossing again at `k` crosses the same two strands, in the other order. -/
@[simp] lemma crossScale_afterCross_self (k : Fin (P.numStrands - 1)) :
    ρ.crossScale P ((M.afterCross k).strandSeq (adjLeft k))
        ((M.afterCross k).strandSeq (adjRight k)) =
      ρ.crossScale P (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) := by
  simp only [KLRWObject.afterCross_strandSeq_apply, adjSwap_adjLeft,
    adjSwap_adjRight]
  split_ifs with h
  · rw [ρ.crossScale_of_color_eq_red P h.1 h.2, ρ.crossScale_of_color_eq_red P h.2 h.1]
  · rfl

/-- A crossing does not change the strands of a distant crossing. -/
lemma crossScale_afterCross_of_far {k l : Fin (P.numStrands - 1)}
    (h : k.val + 1 < l.val ∨ l.val + 1 < k.val) :
    ρ.crossScale P ((M.afterCross k).strandSeq (adjLeft l))
        ((M.afterCross k).strandSeq (adjRight l)) =
      ρ.crossScale P (M.strandSeq (adjLeft l)) (M.strandSeq (adjRight l)) := by
  simp only [KLRWObject.afterCross_strandSeq_apply,
    adjSwap_adjLeft_of_far h.symm, adjSwap_adjRight_of_far h.symm, ite_self]

/-- A crossing does not change the strands away from it. -/
lemma dotScale_afterCross_of_ne {k : Fin (P.numStrands - 1)} {p : Fin P.numStrands}
    (h₁ : p ≠ adjLeft k) (h₂ : p ≠ adjRight k) :
    ρ.dotScale ((M.afterCross k).strandSeq p) = ρ.dotScale (M.strandSeq p) := by
  simp only [KLRWObject.afterCross_strandSeq_apply, adjSwap_apply_of_ne k h₁ h₂,
    ite_self]

/-- After a crossing, the left strand is the strand that was on the right (if the crossing moves
the strands; otherwise both are red and carry the scalar `1`). -/
@[simp] lemma dotScale_afterCross_adjLeft (k : Fin (P.numStrands - 1)) :
    ρ.dotScale ((M.afterCross k).strandSeq (adjLeft k)) =
      ρ.dotScale (M.strandSeq (adjRight k)) := by
  simp only [KLRWObject.afterCross_strandSeq_apply, adjSwap_adjLeft]
  split_ifs with h
  · rw [ρ.dotScale_of_color_eq_red h.1, ρ.dotScale_of_color_eq_red h.2]
  · rfl

/-- After a crossing, the right strand is the strand that was on the left. -/
@[simp] lemma dotScale_afterCross_adjRight (k : Fin (P.numStrands - 1)) :
    ρ.dotScale ((M.afterCross k).strandSeq (adjRight k)) =
      ρ.dotScale (M.strandSeq (adjLeft k)) := by
  simp only [KLRWObject.afterCross_strandSeq_apply, adjSwap_adjRight]
  split_ifs with h
  · rw [ρ.dotScale_of_color_eq_red h.1, ρ.dotScale_of_color_eq_red h.2]
  · rfl

/-- Crossing twice at `k` has the product of the scalars of the two crossings. -/
lemma seqScale_bigon (k : Fin (P.numStrands - 1)) :
    ρ.seqScale M [.cross k, .cross k] =
      ρ.crossScale P (M.strandSeq (adjRight k)) (M.strandSeq (adjLeft k)) *
        ρ.crossScale P (M.strandSeq (adjLeft k)) (M.strandSeq (adjRight k)) := by
  simp

/-- The two sides of a braid relation have the same scalar. If a crossing of two red strands
occurs, both are `0`. -/
lemma seqScale_braid (k : Fin (P.numStrands - 2)) :
    ρ.seqScale M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      ρ.seqScale M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
        .cross (braidCrossRight k)] := by
  simp only [seqScale_cons, seqScale_nil, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_cross, opScale_cross, KLRWObject.afterCross_strandSeq_apply,
    KLRWObject.BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, adjLeft_braidCrossRight,
    adjRight_braidCrossRight, adjSwap_braid_apply]
  rcases ha : M.strandSeq (braidLeft k) with i | m <;>
  rcases hb : M.strandSeq (braidMid k) with j | m' <;>
  rcases hc : M.strandSeq (braidRight k) with l | m'' <;>
  simp only [StrandData.color_black, StrandData.color_red, reduceCtorEq, and_self, and_true,
    and_false, ↓reduceIte, crossScale_black_black, crossScale_black_red, crossScale_red_black,
    crossScale_red_red, mul_one, one_mul, mul_zero, zero_mul] <;> ring

/-- The scalar of the word `[ψ_k, ψ_{k+1}, ψ_k]` of a braid whose outer strands are black: the
product of the scalars of its three crossings. -/
lemma seqScale_braid_of_black {k : Fin (P.numStrands - 2)} {i j : V} {d : StrandData V numRed}
    (h : M.AtBraid k (.black i) d (.black j)) :
    ρ.seqScale M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] =
      ρ.crossScale P d (.black j) * ρ.cross i j * ρ.crossScale P (.black i) d := by
  simp only [seqScale_cons, seqScale_nil, strandGenSeqEnd_cons, strandGenSeqEnd_nil,
    StrandGenOp.apply_cross, opScale_cross, KLRWObject.afterCross_strandSeq_apply,
    KLRWObject.BothRed, adjLeft_braidCrossLeft, adjRight_braidCrossLeft, adjLeft_braidCrossRight,
    adjRight_braidCrossRight, adjSwap_braid_apply, h.1, h.2.1, h.2.2, StrandData.color_black,
    reduceCtorEq, false_and, and_false, ite_false, crossScale_black_black, mul_one, mul_assoc]

/-- A dot after a crossing of two black strands labeled `i` has the scalar `dot i * cross i i`,
on either strand. -/
lemma seqScale_dot_cross_of_sameBlack (p : Fin P.numStrands) {k : Fin (P.numStrands - 1)}
    {i : V} (h : M.SameBlack k i) (hp : p = adjLeft k ∨ p = adjRight k) :
    ρ.seqScale M [.dot p, .cross k] = ρ.dot i * ρ.cross i i := by
  rcases hp with rfl | rfl <;> simp [M.afterCross_of_sameBlack h, h.1, h.2]

/-- A dot before a crossing of two black strands labeled `i` has the scalar `dot i * cross i i`,
on either strand. -/
lemma seqScale_cross_dot_of_sameBlack (p : Fin P.numStrands) {k : Fin (P.numStrands - 1)}
    {i : V} (h : M.SameBlack k i) (hp : p = adjLeft k ∨ p = adjRight k) :
    ρ.seqScale M [.cross k, .dot p] = ρ.dot i * ρ.cross i i := by
  rcases hp with rfl | rfl <;> simp [h.1, h.2, mul_comm]

end AfterCross

/-! ## The rescaling of the free algebra -/

/-- The rescaling of the free algebra: the algebra endomorphism that multiplies every generator by
its scalar. -/
noncomputable def freeMap : KLRWFreeAlg S P →ₐ[S] KLRWFreeAlg S P :=
  FreeAlgebra.lift S fun g => ρ.opScale g.domain g.op • ι S g

@[simp] lemma freeMap_ι (g : StrandGenerator P) :
    ρ.freeMap (ι S g) = ρ.opScale g.domain g.op • ι S g :=
  FreeAlgebra.lift_ι_apply _ _

/-- The rescaling multiplies a word by its scalar. -/
lemma freeMap_strandGenSeq (M : KLRWObject P) (ops : List (StrandGenOp P)) :
    ρ.freeMap (strandGenSeq S M ops) = ρ.seqScale M ops • strandGenSeq S M ops := by
  induction ops with
  | nil => simp [strandGenSeq]
  | cons op ops ih => rw [strandGenSeq_cons, map_mul, ih, freeMap_ι, smul_mul_smul_comm,
      seqScale_cons]

lemma freeMap_dotPow (M : KLRWObject P) (p : Fin P.numStrands) (n : ℕ) :
    ρ.freeMap (dotPow S M p n) = ρ.dotScale (M.strandSeq p) ^ n • dotPow S M p n := by
  rw [dotPow, freeMap_strandGenSeq, seqScale_replicate_dot]

lemma freeMap_dotMonomial (M : KLRWObject P) (p : Fin P.numStrands) (a : ℕ)
    (q : Fin P.numStrands) (b : ℕ) :
    ρ.freeMap (dotMonomial S M p a q b) =
      (ρ.dotScale (M.strandSeq p) ^ a * ρ.dotScale (M.strandSeq q) ^ b) •
        dotMonomial S M p a q b := by
  rw [dotMonomial, freeMap_strandGenSeq, seqScale_append, seqScale_replicate_dot,
    strandGenSeqEnd_replicate_dot, seqScale_replicate_dot]

/-- The scalars of the generators for the image of `ρ` are the images of those for `ρ`. -/
@[simp] lemma opScale_map {T : Type*} [CommRing T] (φ : S →+* T)
    (ρ : KLRWRescaling S Γ) (M : KLRWObject P) (op : StrandGenOp P) :
    (ρ.map φ).opScale M op = φ (ρ.opScale M op) := by
  cases op with
  | dot p => rcases h : M.strandSeq p with i | m <;> simp [h]
  | cross k =>
    rcases ha : M.strandSeq (adjLeft k) with i | m <;>
      rcases hb : M.strandSeq (adjRight k) with j | m' <;> simp [ha, hb]
  | idem => simp

/-- On the free algebra, base change after the rescaling by `ρ` is the rescaling by the image of
`ρ` after base change. -/
lemma map_freeMap {T : Type*} [CommRing T] (φ : S →+* T) (ρ : KLRWRescaling S Γ)
    (x : KLRWFreeAlg S P) :
    FreeAlgebra.map φ (ρ.freeMap x) = (ρ.map φ).freeMap (FreeAlgebra.map φ x) :=
  RingHom.congr_fun (f := (FreeAlgebra.map φ).comp ρ.freeMap.toRingHom)
    (g := (ρ.map φ).freeMap.toRingHom.comp (FreeAlgebra.map φ))
    (FreeAlgebra.ringHom_ext (fun c => by simp) fun g => by simp) x

/-! ## The relations -/

section Relations

variable {θ θ' : KLRWParams S Γ} {x y : KLRWFreeAlg S P}

/-- To relate two elements, it suffices to write them as the same multiple of related
elements. -/
lemma klrwRel_of_eq_smul {x' y' : KLRWFreeAlg S P} (c : S) (h : klrwRel θ P x y)
    (hx : x' = c • x) (hy : y' = c • y) : klrwRel θ P x' y' :=
  hx ▸ hy ▸ klrwRel_smul c h

/-- Two related words with the same scalar stay related after the rescaling. -/
lemma klrwRel_freeMap_strandGenSeq {M : KLRWObject P} {ops ops' : List (StrandGenOp P)}
    (hs : ρ.seqScale M ops = ρ.seqScale M ops')
    (h : klrwRel θ P (strandGenSeq S M ops) (strandGenSeq S M ops')) :
    klrwRel θ P (ρ.freeMap (strandGenSeq S M ops)) (ρ.freeMap (strandGenSeq S M ops')) :=
  klrwRel_of_eq_smul _ h (ρ.freeMap_strandGenSeq M ops)
    ((ρ.freeMap_strandGenSeq M ops').trans (by rw [hs]))

/-- A word related to `0` stays related to `0` after the rescaling. -/
lemma klrwRel_freeMap_strandGenSeq_zero {M : KLRWObject P} {ops : List (StrandGenOp P)}
    (h : klrwRel θ P (strandGenSeq S M ops) 0) :
    klrwRel θ P (ρ.freeMap (strandGenSeq S M ops)) (ρ.freeMap 0) :=
  klrwRel_of_eq_smul _ h (ρ.freeMap_strandGenSeq M ops) (by rw [map_zero, smul_zero])

/-- The rescaling sends the KLRW relations without parameters into the KLRW congruence, for every
choice of parameters. -/
lemma klrwRel_freeMap_of_implicit
    (hfar : ∀ i j, i ≠ j → ¬ Γ.Adj i j → ρ.cross i j * ρ.cross j i = 1)
    (h : KLRWImplicitConRel x y) :
    klrwRel θ P (ρ.freeMap x) (ρ.freeMap y) := by
  have h' : klrwRel θ P x y := klrwRel_of_implicit h
  cases h with
  | dot_on_red | cross_two_red => exact ρ.klrwRel_freeMap_strandGenSeq_zero h'
  | bad_comp f g =>
    exact klrwRel_of_eq_smul _ h' (by rw [map_mul, freeMap_ι, freeMap_ι, smul_mul_smul_comm])
      (by rw [map_zero, smul_zero])
  | idem_left M f =>
    exact klrwRel_of_eq_smul _ h'
      (by rw [map_mul, freeMap_ι, freeMap_ι, opScale_idem, one_smul, mul_smul_comm])
      (freeMap_ι ρ f)
  | idem_right M f =>
    exact klrwRel_of_eq_smul _ h'
      (by rw [map_mul, freeMap_ι, freeMap_ι, opScale_idem, one_smul, smul_mul_assoc])
      (freeMap_ι ρ f)
  | id_sum =>
    exact klrwRel_of_eq_smul 1 h' (by simp only [map_sum, freeMap_ι, opScale_idem, one_smul])
      (by rw [map_one, one_smul])
  | cross_cross_comm M k l hkl =>
    exact ρ.klrwRel_freeMap_strandGenSeq
      (by simp [crossScale_afterCross_of_far ρ M hkl,
        crossScale_afterCross_of_far ρ M hkl.symm, mul_comm]) h'
  | dot_dot_comm | dot_slide_left | dot_slide_right =>
    exact ρ.klrwRel_freeMap_strandGenSeq (by simp [mul_comm]) h'
  | cross_dot_far_comm M k p h₁ h₂ =>
    exact ρ.klrwRel_freeMap_strandGenSeq
      (by simp [dotScale_afterCross_of_ne ρ M h₁ h₂, mul_comm]) h'
  | bigon_far M k i j h hij hadj =>
    exact ρ.klrwRel_freeMap_strandGenSeq
      (by rw [seqScale_bigon, h.1, h.2, crossScale_black_black, crossScale_black_black,
        mul_comm, hfar i j hij hadj, seqScale_nil]) h'
  | braid M k => exact ρ.klrwRel_freeMap_strandGenSeq (ρ.seqScale_braid M k) h'

/-- If the dots on the strands `p` and `q` have the same scalar `b`, the rescaling multiplies the
sum `Σ_{a < n} y_p^a y_q^(n-1-a)` by `b ^ (n - 1)`. -/
lemma freeMap_sum_dotMonomial (M : KLRWObject P) {p q : Fin P.numStrands}
    (hpq : ρ.dotScale (M.strandSeq p) = ρ.dotScale (M.strandSeq q)) (n : ℕ) :
    ρ.freeMap (∑ a ∈ Finset.range n, dotMonomial S M p a q (n - 1 - a)) =
      ρ.dotScale (M.strandSeq p) ^ (n - 1) •
        ∑ a ∈ Finset.range n, dotMonomial S M p a q (n - 1 - a) := by
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [freeMap_dotMonomial, ← hpq, ← pow_add,
    Nat.add_sub_of_le (Nat.le_sub_one_of_lt (Finset.mem_range.1 ha))]

/-- The rescaling multiplies the difference of two words with the same scalar by this scalar. -/
lemma freeMap_strandGenSeq_sub {M : KLRWObject P} {ops ops' : List (StrandGenOp P)}
    (hs : ρ.seqScale M ops = ρ.seqScale M ops') :
    ρ.freeMap (strandGenSeq S M ops - strandGenSeq S M ops') =
      ρ.seqScale M ops • (strandGenSeq S M ops - strandGenSeq S M ops') := by
  rw [map_sub, freeMap_strandGenSeq, freeMap_strandGenSeq, hs, smul_sub]

/-- The rescaling multiplies the difference of two words with the same scalar `c` by `c`. -/
lemma freeMap_strandGenSeq_sub_of_eq {M : KLRWObject P} {ops ops' : List (StrandGenOp P)} {c : S}
    (hs : ρ.seqScale M ops = c) (hs' : ρ.seqScale M ops' = c) :
    ρ.freeMap (strandGenSeq S M ops - strandGenSeq S M ops') =
      c • (strandGenSeq S M ops - strandGenSeq S M ops') := by
  rw [freeMap_strandGenSeq_sub ρ (hs.trans hs'.symm), hs]

/-- The rescaling of the right-hand side `r_i e_M` of the relations of a dot and a crossing. -/
lemma freeMap_r_smul_idem (hρ : ρ.IsCompatible θ θ') (M : KLRWObject P) (i : V) :
    ρ.freeMap (θ.r i • strandGenSeq S M []) =
      (ρ.dot i * ρ.cross i i) • θ'.r i • strandGenSeq S M [] := by
  rw [map_smul, freeMap_strandGenSeq, seqScale_nil, one_smul, smul_smul, hρ.r_eq]

/-- The rescaling of the right-hand side `(u i)ⁿ yⁿ` of a bigon with a red strand. -/
lemma freeMap_u_pow_smul_dotPow (hρ : ρ.IsCompatible θ θ') {M : KLRWObject P}
    {p : Fin P.numStrands} {i : V} (hp : M.strandSeq p = .black i) (n : ℕ) :
    ρ.freeMap (θ.u i ^ n • dotPow S M p n) = ρ.red i ^ n • θ'.u i ^ n • dotPow S M p n := by
  rw [map_smul, freeMap_dotPow, hp, dotScale_black, smul_smul, smul_smul, ← mul_pow,
    ← mul_pow, mul_comm (θ.u i), hρ.u_eq]

/-- The rescaling of the right-hand side of the bigon of two strands with adjacent labels. -/
lemma freeMap_bigon_adjacent (hρ : ρ.IsCompatible θ θ') {M : KLRWObject P}
    {p q : Fin P.numStrands} {i j : V} (hij : Γ.Adj i j) (hp : M.strandSeq p = .black i)
    (hq : M.strandSeq q = .black j) :
    ρ.freeMap (θ.t ⟨(i, j), hij⟩ • strandGenSeq S M [.dot p] +
        θ.t ⟨(j, i), hij.symm⟩ • strandGenSeq S M [.dot q]) =
      (ρ.cross j i * ρ.cross i j) • (θ'.t ⟨(i, j), hij⟩ • strandGenSeq S M [.dot p] +
        θ'.t ⟨(j, i), hij.symm⟩ • strandGenSeq S M [.dot q]) := by
  simp only [map_add, map_smul, freeMap_strandGenSeq, seqScale_cons, seqScale_nil,
    strandGenSeqEnd_nil, opScale_dot, hp, hq, dotScale_black, mul_one, smul_add, smul_smul]
  congr 2
  · linear_combination hρ.t_eq ⟨(i, j), hij⟩
  · linear_combination hρ.t_eq ⟨(j, i), hij.symm⟩

/-- The rescaling of the defect `r_i t_{ij}` of the braid relation with adjacent labels. -/
lemma freeMap_braid_adjacent (hρ : ρ.IsCompatible θ θ') {M : KLRWObject P}
    {k : Fin (P.numStrands - 2)} {i j : V} (h : M.BraidAdjacent k i j) :
    ρ.freeMap ((θ.r i * θ.t ⟨(i, j), h.1⟩) • strandGenSeq S M []) =
      ρ.seqScale M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] • (θ'.r i * θ'.t ⟨(i, j), h.1⟩) • strandGenSeq S M [] := by
  rw [map_smul, freeMap_strandGenSeq, seqScale_nil, one_smul, smul_smul,
    seqScale_braid_of_black ρ M h.2, crossScale_black_black, crossScale_black_black]
  congr 1
  linear_combination θ.t ⟨(i, j), h.1⟩ * hρ.r_eq i + ρ.cross i i * θ'.r i * hρ.t_eq ⟨(i, j), h.1⟩

/-- The rescaling of the defect of the braid relation at a red strand. -/
lemma freeMap_braid_red (hρ : ρ.IsCompatible θ θ') {M : KLRWObject P}
    {k : Fin (P.numStrands - 2)} {m : Fin numRed} {i : V} (h : M.BraidRed k m i) :
    ρ.freeMap ((θ.r i * θ.u i ^ P.redStrands m i) • ∑ a ∈ Finset.range (P.redStrands m i),
        dotMonomial S M (braidLeft k) a (braidRight k) (P.redStrands m i - 1 - a)) =
      ρ.seqScale M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
        .cross (braidCrossLeft k)] • (θ'.r i * θ'.u i ^ P.redStrands m i) •
          ∑ a ∈ Finset.range (P.redStrands m i),
            dotMonomial S M (braidLeft k) a (braidRight k) (P.redStrands m i - 1 - a) := by
  rw [map_smul, ρ.freeMap_sum_dotMonomial M (by rw [h.1, h.2.2]), smul_smul, smul_smul,
    seqScale_braid_of_black ρ M h, h.1, dotScale_black, crossScale_red_black,
    crossScale_black_red, mul_one]
  rcases P.redStrands m i with _ | n
  · simp
  · have e : (ρ.dot i * θ.u i) ^ (n + 1) = (ρ.red i * θ'.u i) ^ (n + 1) := by rw [hρ.u_eq]
    rw [Nat.add_sub_cancel]
    rw [mul_pow, mul_pow] at e
    congr 1
    linear_combination θ.u i ^ (n + 1) * ρ.dot i ^ n * hρ.r_eq i + ρ.cross i i * θ'.r i * e

/-- If `ρ` is compatible with `θ` and `θ'`, the rescaling sends the KLRW relations with parameters
`θ` into the KLRW congruence with parameters `θ'`. -/
lemma klrwRel_freeMap_of_explicit (hρ : ρ.IsCompatible θ θ') (h : KLRWExplicitConRel θ x y) :
    klrwRel θ' P (ρ.freeMap x) (ρ.freeMap y) := by
  cases h with
  | bigon_same M k i h =>
    exact ρ.klrwRel_freeMap_strandGenSeq_zero (klrwRel_of_explicit (.bigon_same M k i h))
  | bigon_adjacent M k i j hij h =>
    exact klrwRel_of_eq_smul _ (klrwRel_of_explicit (.bigon_adjacent M k i j hij h))
      (by rw [freeMap_strandGenSeq, seqScale_bigon, h.1, h.2]; rfl)
      (ρ.freeMap_bigon_adjacent hρ hij h.1 h.2)
  | bigon_red_left M k m i h =>
    exact klrwRel_of_eq_smul _ (klrwRel_of_explicit (.bigon_red_left M k m i h))
      (by rw [freeMap_strandGenSeq, seqScale_bigon, h.1, h.2, crossScale_black_red, one_mul]; rfl)
      (ρ.freeMap_u_pow_smul_dotPow hρ h.2 _)
  | bigon_red_right M k m i h =>
    exact klrwRel_of_eq_smul _ (klrwRel_of_explicit (.bigon_red_right M k m i h))
      (by rw [freeMap_strandGenSeq, seqScale_bigon, h.1, h.2, crossScale_black_red, mul_one]; rfl)
      (ρ.freeMap_u_pow_smul_dotPow hρ h.1 _)
  | braid_adjacent M k i j h =>
    exact klrwRel_of_eq_smul _ (klrwRel_of_explicit (.braid_adjacent M k i j h))
      (ρ.freeMap_strandGenSeq_sub (ρ.seqScale_braid M k)) (ρ.freeMap_braid_adjacent hρ h)
  | braid_red M k m i h =>
    exact klrwRel_of_eq_smul _ (klrwRel_of_explicit (.braid_red M k m i h))
      (ρ.freeMap_strandGenSeq_sub (ρ.seqScale_braid M k)) (ρ.freeMap_braid_red hρ h)
  | dot_cross_left M k i h =>
    exact klrwRel_of_eq_smul _ (klrwRel_of_explicit (.dot_cross_left M k i h))
      (ρ.freeMap_strandGenSeq_sub_of_eq (ρ.seqScale_dot_cross_of_sameBlack M _ h (.inl rfl))
        (ρ.seqScale_cross_dot_of_sameBlack M _ h (.inr rfl))) (ρ.freeMap_r_smul_idem hρ M i)
  | dot_cross_right M k i h =>
    exact klrwRel_of_eq_smul _ (klrwRel_of_explicit (.dot_cross_right M k i h))
      (ρ.freeMap_strandGenSeq_sub_of_eq (ρ.seqScale_cross_dot_of_sameBlack M _ h (.inl rfl))
        (ρ.seqScale_dot_cross_of_sameBlack M _ h (.inr rfl))) (ρ.freeMap_r_smul_idem hρ M i)

/-- If `ρ` is compatible with `θ` and `θ'`, the rescaling carries the KLRW congruence with
parameters `θ` into the one with parameters `θ'`. -/
lemma klrwRel_le_comap_freeMap (hρ : ρ.IsCompatible θ θ') :
    klrwRel θ P ≤ (klrwRel θ' P).comap ρ.freeMap :=
  RingCon.ringConGen_le.2 fun _ _ h => h.elim (ρ.klrwRel_freeMap_of_implicit hρ.cross_mul_cross)
    (ρ.klrwRel_freeMap_of_explicit hρ)

/-- If `ρ` is compatible with `θ` and `θ'`, the rescaling maps elements related for `θ` to
elements related for `θ'`. -/
lemma klrwRel_freeMap (hρ : ρ.IsCompatible θ θ') (h : klrwRel θ P x y) :
    klrwRel θ' P (ρ.freeMap x) (ρ.freeMap y) :=
  ρ.klrwRel_le_comap_freeMap hρ h

end Relations

end KLRWRescaling

end KLRW
