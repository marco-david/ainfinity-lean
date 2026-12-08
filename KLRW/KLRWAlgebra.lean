/-
Copyright (c) 2026 Lillian Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lillian Liu, Marco David
-/

module
public import Mathlib
public import KLRW.KLRWGenerators

/-! # KLRW algebras
Need to do: Add summary of file here -/

@[expose] public section

namespace KLRW

open FreeAlgebra (ι)

variable {V : Type*}

/-! ## Parameters -/

/-- The parameters of the relations among black strands:
* `r i`: a dot passing a crossing of two black strands labeled `i`;
* `t d`: for adjacent vertices `d = (i, j)`, the coefficient of the dot on the strand labeled `i`
  in the bigon of black strands labeled `i` and `j`. -/
structure KLRParams (S : Type*) (Γ : SimpleGraph V) where
  /-- A dot passing a crossing of two black strands labeled `i`. -/
  r : V → S
  /-- The bigon of two black strands with adjacent labels. -/
  t : Γ.Dart → S

variable {Γ : SimpleGraph V} {numRed : ℕ}

/-- A red strand `m` and a vertex `i` with `⟨αᵢ^∨, λₘ⟩ ≠ 0`. -/
structure RedEdge (reds : Fin numRed → DominantWeight Γ) where
  /-- The red strand. -/
  red : Fin numRed
  /-- The label of the black strand. -/
  label : V
  /-- `⟨αᵢ^∨, λₘ⟩ ≠ 0`, for `m = red` and `i = label`. -/
  ne_zero : reds red label ≠ 0

/-- The parameters of the KLRW relations for `P`: those of `KLRParams`, and the coefficient `u e`
of the bigon of a black strand labeled `i` with red strand `m`, for `e = (m, i)`. -/
structure KLRWParams (S : Type*) (P : KLRWStructure Γ numRed) extends KLRParams S Γ where
  /-- The bigon of a black strand with a red strand. -/
  u : RedEdge P.redStrands → S

/-- Specializing the parameters along a ring homomorphism. -/
def KLRWParams.map {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S')
    {P : KLRWStructure Γ numRed} (θ : KLRWParams S P) : KLRWParams S' P where
  r i := f (θ.r i)
  t d := f (θ.t d)
  u e := f (θ.u e)

/-- The coefficient of the bigon of a black strand labeled `i` with red strand `m`: `u (m, i)`,
and `1` if `⟨αᵢ^∨, λₘ⟩ = 0`. -/
def KLRWParams.redCoeff {S : Type*} [CommRing S] {P : KLRWStructure Γ numRed}
    (θ : KLRWParams S P) (m : Fin numRed) (i : V) : S :=
  if h : P.redStrands m i = 0 then 1 else θ.u ⟨m, i, h⟩

variable [DecidableEq V] [Fintype V]

/-! ## Relations

The conditions on the strands at a crossing or a braid (`KLRWObject.AtCross`,
`KLRWObject.SameBlack`, ...) are in `KLRWGenerators.lean`. -/

section Relations

variable {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S]

/-- The KLRW relations without parameters: bookkeeping for idempotents, commutation of distant
generators, and the cases where strands pass through each other freely. -/
inductive KLRWImplicitConRel : KLRWFreeAlg S P → KLRWFreeAlg S P → Prop where
  /-- A dot on a red strand is zero. -/
  | dot_on_red : ∀ (M : KLRWObject P) (p : Fin P.numStrands),
      (M.strandSeq p).color = .red →
      KLRWImplicitConRel (strandGenSeq S M [.dot p]) 0
  /-- A crossing of two red strands is zero. -/
  | cross_two_red : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)),
      M.BothRed k →
      KLRWImplicitConRel (strandGenSeq S M [.cross k]) 0
  /-- A composition with mismatched objects is zero. -/
  | bad_comp : ∀ (f g : StrandGenerator P),
      f.codomain ≠ g.domain →
      KLRWImplicitConRel (ι S g * ι S f) 0
  /-- `e_M` is a left identity for generators ending at `M`. -/
  | idem_left : ∀ (M : KLRWObject P) (f : StrandGenerator P),
      f.codomain = M →
      KLRWImplicitConRel (ι S (StrandGenerator.mk M .idem) * ι S f) (ι S f)
  /-- `e_M` is a right identity for generators starting at `M`. -/
  | idem_right : ∀ (M : KLRWObject P) (f : StrandGenerator P),
      f.domain = M →
      KLRWImplicitConRel (ι S f * ι S (StrandGenerator.mk M .idem)) (ι S f)
  /-- The identity is the sum of the idempotents. -/
  | id_sum :
      KLRWImplicitConRel (∑ M : KLRWObject P, ι S (StrandGenerator.mk M .idem)) 1
  /-- Distant crossings commute. -/
  | cross_cross_comm : ∀ (M : KLRWObject P) (k l : Fin (P.numStrands - 1)),
      k.val + 1 < l.val ∨ l.val + 1 < k.val →
      KLRWImplicitConRel
        (strandGenSeq S M [.cross l, .cross k])
        (strandGenSeq S M [.cross k, .cross l])
  /-- Dots commute. -/
  | dot_dot_comm : ∀ (M : KLRWObject P) (p q : Fin P.numStrands),
      KLRWImplicitConRel
        (strandGenSeq S M [.dot q, .dot p])
        (strandGenSeq S M [.dot p, .dot q])
  /-- A dot commutes with a crossing of two other strands. -/
  | cross_dot_far_comm : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1))
      (p : Fin P.numStrands),
      p ≠ adjLeft k → p ≠ adjRight k →
      KLRWImplicitConRel
        (strandGenSeq S M [.dot p, .cross k])
        (strandGenSeq S M [.cross k, .dot p])
  /-- Unless the strands are black with the same label, a dot on the right strand slides through
  the crossing to the left strand: `y_k ψ_k = ψ_k y_{k+1}`. -/
  | dot_slide_left : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)),
      (∀ i, ¬ M.SameBlack k i) →
      KLRWImplicitConRel
        (strandGenSeq S M [.dot (adjLeft k), .cross k])
        (strandGenSeq S M [.cross k, .dot (adjRight k)])
  /-- Unless the strands are black with the same label, a dot on the left strand slides through
  the crossing to the right strand: `y_{k+1} ψ_k = ψ_k y_k`. -/
  | dot_slide_right : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)),
      (∀ i, ¬ M.SameBlack k i) →
      KLRWImplicitConRel
        (strandGenSeq S M [.dot (adjRight k), .cross k])
        (strandGenSeq S M [.cross k, .dot (adjLeft k)])
  /-- Black strands with distinct, non-adjacent labels crossing twice is the identity. -/
  | bigon_far : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (i j : V),
      M.AtCross k (.black i) (.black j) → i ≠ j → ¬ Γ.Adj i j →
      KLRWImplicitConRel (strandGenSeq S M [.cross k, .cross k]) (strandGenSeq S M [])
  /-- Without a correction term, the two sides of a braid are equal. -/
  | braid : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 2)),
      ¬ M.BraidHasCorrection k →
      KLRWImplicitConRel
        (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
          .cross (braidCrossLeft k)])
        (strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
          .cross (braidCrossRight k)])

/-- The KLRW relations with parameters. -/
inductive KLRWExplicitConRel (θ : KLRWParams S P) : KLRWFreeAlg S P → KLRWFreeAlg S P → Prop
    where
  /-- Two black strands with the same label crossing twice is zero. -/
  | bigon_same : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (i : V),
      M.SameBlack k i →
      KLRWExplicitConRel θ (strandGenSeq S M [.cross k, .cross k]) 0
  /-- Black strands with adjacent labels `i` (left) and `j` (right) crossing twice is
  `t_{ij} y_left + t_{ji} y_right`. -/
  | bigon_adjacent : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (i j : V)
      (h : Γ.Adj i j),
      M.AtCross k (.black i) (.black j) →
      KLRWExplicitConRel θ (strandGenSeq S M [.cross k, .cross k])
        (θ.t ⟨(i, j), h⟩ • strandGenSeq S M [.dot (adjLeft k)] +
          θ.t ⟨(j, i), h.symm⟩ • strandGenSeq S M [.dot (adjRight k)])
  /-- Red strand `m` (left) and black strand `i` (right) crossing twice is `u yⁿ` on the black
  strand, where `n = ⟨αᵢ^∨, λₘ⟩` (the identity if `n = 0`). -/
  | bigon_red_left : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (m : Fin numRed) (i : V),
      M.AtCross k (.red m) (.black i) →
      KLRWExplicitConRel θ (strandGenSeq S M [.cross k, .cross k])
        (θ.redCoeff m i • dotPow S M (adjRight k) (P.redStrands m i))
  /-- Black strand `i` (left) and red strand `m` (right) crossing twice is `u yⁿ` on the black
  strand, where `n = ⟨αᵢ^∨, λₘ⟩` (the identity if `n = 0`). -/
  | bigon_red_right : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (m : Fin numRed) (i : V),
      M.AtCross k (.black i) (.red m) →
      KLRWExplicitConRel θ (strandGenSeq S M [.cross k, .cross k])
        (θ.redCoeff m i • dotPow S M (adjLeft k) (P.redStrands m i))
  /-- Braid of black strands `i`, `j`, `i` with `j` adjacent to `i`: the defect is
  `r_i t_{ij}`. -/
  | braid_adjacent : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 2)) (i j : V)
      (h : M.BraidAdjacent k i j),
      KLRWExplicitConRel θ
        (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
            .cross (braidCrossLeft k)] -
          strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
            .cross (braidCrossRight k)])
        ((θ.r i * θ.t ⟨(i, j), h.1⟩) • strandGenSeq S M [])
  /-- Braid of black strands `i` around red strand `m`, with `n = ⟨αᵢ^∨, λₘ⟩`: the defect is
  `r_i u Σ_{a<n} y_left^a y_right^(n-1-a)` (zero if `n = 0`). -/
  | braid_red : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 2)) (m : Fin numRed) (i : V),
      M.BraidRed k m i →
      KLRWExplicitConRel θ
        (strandGenSeq S M [.cross (braidCrossLeft k), .cross (braidCrossRight k),
            .cross (braidCrossLeft k)] -
          strandGenSeq S M [.cross (braidCrossRight k), .cross (braidCrossLeft k),
            .cross (braidCrossRight k)])
        ((θ.r i * θ.redCoeff m i) •
          ∑ a ∈ Finset.range (P.redStrands m i),
            dotMonomial S M (braidLeft k) a (braidRight k) (P.redStrands m i - 1 - a))
  /-- A crossing of two black strands labeled `i`, then a dot on the left strand, minus a dot on
  the right strand, then the crossing, is `r_i`: `y_k ψ_k - ψ_k y_{k+1} = r_i e_M`. The dot moves
  to the left strand; these are the diagrams of `KLRWImplicitConRel.dot_slide_left`. -/
  | dot_cross_left : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (i : V),
      M.SameBlack k i →
      KLRWExplicitConRel θ
        (strandGenSeq S M [.dot (adjLeft k), .cross k] -
          strandGenSeq S M [.cross k, .dot (adjRight k)])
        (θ.r i • strandGenSeq S M [])
  /-- A dot on the left strand, then a crossing of two black strands labeled `i`, minus the
  crossing, then a dot on the right strand, is `r_i`: `ψ_k y_k - y_{k+1} ψ_k = r_i e_M`. The dot
  moves to the right strand; these are the diagrams of `KLRWImplicitConRel.dot_slide_right`. -/
  | dot_cross_right : ∀ (M : KLRWObject P) (k : Fin (P.numStrands - 1)) (i : V),
      M.SameBlack k i →
      KLRWExplicitConRel θ
        (strandGenSeq S M [.cross k, .dot (adjLeft k)] -
          strandGenSeq S M [.dot (adjRight k), .cross k])
        (θ.r i • strandGenSeq S M [])

end Relations

/-! ## The KLRW algebra -/

section Algebra

variable {P : KLRWStructure Γ numRed} {S : Type*} [CommRing S] (θ : KLRWParams S P)

/-- The ring congruence generated by the KLRW relations. -/
def klrwRel : RingCon (KLRWFreeAlg S P) :=
  ringConGen (fun x y => KLRWImplicitConRel x y ∨ KLRWExplicitConRel θ x y)

/-- The KLRW algebra with parameters `θ`. -/
abbrev KLRWAlg :=
  (klrwRel θ).Quotient

/-- The idempotent `e_X` of the object `X`. -/
def idemMorph (X : KLRWObject P) : KLRWAlg θ :=
  (klrwRel θ).mk' (ι S (StrandGenerator.mk X .idem))

/-- The morphisms from `X` to `Y`: the elements `e_Y * a * e_X`. -/
def klrwHom (X Y : KLRWObject P) : Submodule S (KLRWAlg θ) :=
  LinearMap.range ((LinearMap.mulLeft S (idemMorph θ Y)).comp
    (LinearMap.mulRight S (idemMorph θ X)))

end Algebra

/-! ### The universal KLRW algebra

Every choice of parameters should be a specialization (`KLRWParams.map`) of the universal one;
that is not proved here yet (see issue #75). -/

/-- The parameters, as variables of the universal coefficient ring. -/
inductive ParamIndex (P : KLRWStructure Γ numRed) where
  /-- The variable for `r i`. -/
  | r : V → ParamIndex P
  /-- The variable for `t d`. -/
  | t : Γ.Dart → ParamIndex P
  /-- The variable for `u e`. -/
  | u : RedEdge P.redStrands → ParamIndex P

/-- The universal parameters: each parameter is a variable of `R[ParamIndex P]`. -/
noncomputable def univParams (R : Type*) [CommRing R] (P : KLRWStructure Γ numRed) :
    KLRWParams (MvPolynomial (ParamIndex P) R) P where
  r i := MvPolynomial.X (.r i)
  t d := MvPolynomial.X (.t d)
  u e := MvPolynomial.X (.u e)

/-- The universal KLRW algebra over `R`. -/
abbrev KLRWAlgUniv (R : Type*) [CommRing R] (P : KLRWStructure Γ numRed) :=
  KLRWAlg (univParams R P)

end KLRW
