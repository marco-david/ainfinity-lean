/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/

module

public import KLRW.KLRWCategory

/-!
# Violated idempotents in the KLRW algebra

We work inside the KLRW algebra $A$ = `KLRWAlg θ P`, with coefficients in a commutative ring $S$
and parameters `θ : KLRWParams S Γ`. For an object $X$, write $e_X$ for the straight-line
idempotent `idemMorph θ X`. An object is *violated* if its leftmost or rightmost strand is black.
The element
$$f = \sum_{X \text{ violated}} e_X$$
(`violatedIdem`) is an idempotent. It is the first ingredient in the construction of the
module $L_λ = eA/eAfA$, where $e$ is another specific idempotent (compare Webster's Lemma 7.3
and the cup module $S_θ$ of LePage–Shende, Section 3).

## Main definitions

* `KLRW.IsLeftViolated`, `KLRW.IsRightViolated`: an object is left (resp. right) violated if its
  leftmost (resp. rightmost) strand is black.
* `KLRW.IsViolated`: an object is violated if it is left or right violated.
* `KLRW.violatedIdem`: the idempotent $f = \sum_{X \text{ violated}} e_X$.

## Main results

* `KLRW.isIdempotentElem_violatedIdem`: $f$ is an idempotent.
* `KLRW.violatedIdem_mul_of_mem`, `KLRW.mul_violatedIdem_of_mem`: for a morphism $a$ from $X$
  to $Y$, $f a$ is $a$ if $Y$ is violated and $0$ otherwise, and $a f$ is $a$ if $X$ is
  violated and $0$ otherwise.

## Implementation notes

This implementation is based on Ben Webster's *Knot invariants and higher representation theory*,
Definition 4.3. There are two main discrepancies.

Firstly, Webster defines violated to only concern what we call left violated. This is to define the
cyclotomic quotient $A/AgA$ with $g$ the sum of all idempotents of left violated objects
(Definition 4.6).
Following LePage–Shende, who work with modules over the full KLRW category, this project works
inside the full KLRW algebra $A$. For one black strand between two red strands, their cup module
$S_θ$ (Section 3, equation (13)) corresponds to our $L_λ$, up to exchanging left and right
modules.
For the constructions that later require quotienting by right violated diagrams inside the
cyclotomic quotient (e.g. $L_λ$), we instead quotient by all violated diagrams in $A$. This gives
the same module, since $AfA = AgA + Af_rA$ with $f_r$ the sum of the $e_X$ over right violated
$X$. This is not yet formalized. What remains open is how projective resolutions over $A$ relate
to those over $A/AgA$ (see TODO).

Secondly, Webster defines violated to be a property of diagrams, whereas we define
violated objects. A diagram $a$ is violated in Webster's sense iff it factors as
$a = b \, e_X \, c$ for some left violated object $X$. One can likewise define the notion of
right violated diagrams, and the diagrams that are left violated or right violated span the
two-sided ideal $AfA$.

## TODO

* Formalize the characterizations of violated diagrams above.
* Formalize the isomorphism with Webster's $L_λ$ described above.
* Relate projective resolutions over $A$ to those over $A/AgA$ (e.g. whether $AgA$ is a
  stratifying ideal).

## References

* B. Webster, *Knot invariants and higher representation theory*,
  [arXiv:1309.3796v3](https://arxiv.org/abs/1309.3796v3).
* E. LePage and V. Shende, *Aganagic's invariant is Khovanov homology*,
  [arXiv:2505.00327v1](https://arxiv.org/abs/2505.00327v1).

Numbering follows arXiv:1309.3796v3 (Webster) and arXiv:2505.00327v1 (LePage–Shende).
-/

@[expose] public section

/-! ### Orthogonal idempotents commute

The lemma below does not depend on anything KLRW-specific and could be upstreamed to Mathlib
(`Mathlib/RingTheory/Idempotents.lean`). Mathlib's `OrthogonalIdempotents.mul_sum_of_mem` and
`OrthogonalIdempotents.mul_sum_of_notMem` multiply a partial sum by one of the idempotents on the
left; with this lemma, the products on the right follow from them by commuting. -/

/-- The members of a family of orthogonal idempotents commute: for `i ≠ j` both products are
zero. -/
lemma OrthogonalIdempotents.commute {R I : Type*} [Semiring R] {e : I → R}
    (he : OrthogonalIdempotents e) (i j : I) : Commute (e i) (e j) := by
  obtain rfl | h := eq_or_ne i j
  · exact .refl _
  · exact (he.ortho h).trans (he.ortho h.symm).symm

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V] {Γ : SimpleGraph V} {numRed : ℕ}
variable {S : Type*} [CommRing S] {θ : KLRWParams S Γ}
variable {P : KLRWStructure Γ numRed}

/-- An object is *left violated* if its leftmost strand is black. `X` is left violated iff
`idemMorph θ X` is violated in the sense of Webster's Definition 4.3. -/
def IsLeftViolated (X : KLRWObject P) : Prop :=
  ∃ h : 0 < P.numStrands, (X.strandSeq ⟨0, h⟩).color = .black

/-- An object is *right violated* if its rightmost strand is black. This is the mirror image of
`IsLeftViolated`. Webster's Definition 4.3 only concerns the left end; right violated diagrams
enter in later constructions such as $L_λ$ (Webster's Lemma 7.3; see the implementation
notes). -/
def IsRightViolated (X : KLRWObject P) : Prop :=
  ∃ h : 0 < P.numStrands, (X.strandSeq ⟨P.numStrands - 1, by omega⟩).color = .black

/-- An object is *violated* if its rightmost or leftmost strand is black. Webster's notion of
violated (Definition 4.3) is one-sided; we use this two-sided version because we work in the
full KLRW algebra rather than in the cyclotomic quotient (see the implementation notes). -/
def IsViolated (X : KLRWObject P) : Prop :=
  IsRightViolated X ∨ IsLeftViolated X

instance : DecidablePred (IsLeftViolated (P := P)) := fun _ =>
  inferInstanceAs (Decidable (∃ _, _))

instance : DecidablePred (IsRightViolated (P := P)) := fun _ =>
  inferInstanceAs (Decidable (∃ _, _))

instance : DecidablePred (IsViolated (P := P)) := fun X =>
  inferInstanceAs (Decidable (IsRightViolated X ∨ IsLeftViolated X))

/-! ### Violated objects and crossings

A crossing at gap `i` swaps the strands at positions `i` and `i + 1`. It changes the leftmost
(rightmost) strand only when it sits at the left (right) end. At a crossing of two red strands
`afterCross` does nothing (`KLRWObject.afterCross_of_bothRed`), so each proof splits on
`X.BothRed i`. -/

section Crossings

variable (X : KLRWObject P) {i : Fin (P.numStrands - 1)}

/-- A crossing away from the left end does not change whether an object is left violated. -/
lemma isLeftViolated_afterCross_iff_of_ne_zero (hi : i.val ≠ 0) :
    IsLeftViolated (X.afterCross i) ↔ IsLeftViolated X := by
  by_cases hb : X.BothRed i
  · rw [X.afterCross_of_bothRed hb]
  · exact exists_congr fun h => by
      rw [X.afterCross_strandSeq hb, Function.comp_apply, adjSwap_apply_of_ne i (p := ⟨0, h⟩)
        (Fin.ne_of_val_ne hi.symm) (Fin.ne_of_val_ne (by simp))]

/-- A crossing away from the right end does not change whether an object is right violated. -/
lemma isRightViolated_afterCross_iff_of_add_two_ne (hi : i.val + 2 ≠ P.numStrands) :
    IsRightViolated (X.afterCross i) ↔ IsRightViolated X := by
  by_cases hb : X.BothRed i
  · rw [X.afterCross_of_bothRed hb]
  · exact exists_congr fun h => by
      rw [X.afterCross_strandSeq hb, Function.comp_apply, adjSwap_apply_of_ne i
        (p := ⟨_, Nat.sub_one_lt_of_lt h⟩) (Fin.ne_of_val_ne (Nat.ne_of_lt i.isLt).symm)
        (Fin.ne_of_val_ne (by simp only [val_adjRight]; omega))]

/-- After the crossing at the left end, an object is left violated iff the strand at position
`1` was black. -/
lemma isLeftViolated_afterCross_iff_of_eq_zero (hi : i.val = 0) :
    IsLeftViolated (X.afterCross i) ↔ (X.strandSeq (adjRight i)).color = .black := by
  have hpos : 0 < P.numStrands := i.pos.trans_le (Nat.sub_le _ _)
  have h0 : (⟨0, hpos⟩ : Fin P.numStrands) = adjLeft i := Fin.ext hi.symm
  by_cases hb : X.BothRed i
  · rw [X.afterCross_of_bothRed hb, IsLeftViolated, exists_prop_of_true hpos, h0, hb.1, hb.2]
  · rw [IsLeftViolated, exists_prop_of_true hpos, X.afterCross_strandSeq hb,
      Function.comp_apply, h0, adjSwap_adjLeft]

/-- After the crossing at the right end, an object is right violated iff the strand at position
`P.numStrands - 2` was black. -/
lemma isRightViolated_afterCross_iff_of_add_two_eq (hi : i.val + 2 = P.numStrands) :
    IsRightViolated (X.afterCross i) ↔ (X.strandSeq (adjLeft i)).color = .black := by
  have hpos : 0 < P.numStrands := by omega
  have hR : (⟨P.numStrands - 1, by omega⟩ : Fin P.numStrands) = adjRight i :=
    Fin.ext (by simp only [val_adjRight]; omega)
  by_cases hb : X.BothRed i
  · rw [X.afterCross_of_bothRed hb, IsRightViolated, exists_prop_of_true hpos, hR, hb.1, hb.2]
  · rw [IsRightViolated, exists_prop_of_true hpos, X.afterCross_strandSeq hb,
      Function.comp_apply, hR, adjSwap_adjRight]

end Crossings

/-! ### The violated idempotent -/

variable (θ P) in
/-- The idempotent $f = \sum_{X \text{ violated}} e_X$, where $e_X$ is the straight-line
idempotent `idemMorph θ X`. Webster's Definition 4.6 instead uses the sum $g$ over left
violated objects only, to form the cyclotomic quotient $A/AgA$ (see the implementation notes). -/
noncomputable def violatedIdem : KLRWAlg θ P :=
  ∑ X with IsViolated X, idemMorph θ X

/-- `violatedIdem` is idempotent, being a partial sum of orthogonal idempotents. -/
lemma isIdempotentElem_violatedIdem : IsIdempotentElem (violatedIdem θ P) :=
  completeOrthogonalIdempotents_idemMorph.isIdempotentElem_sum

/-- `violatedIdem` commutes with every straight-line idempotent $e_X$. -/
lemma commute_idemMorph_violatedIdem (X : KLRWObject P) :
    Commute (idemMorph θ X) (violatedIdem θ P) :=
  .sum_right _ _ _ fun Y _ => completeOrthogonalIdempotents_idemMorph.commute X Y

/-- $e_X f = e_X$ when $X$ is violated. -/
lemma idemMorph_mul_violatedIdem_of_isViolated {X : KLRWObject P}
    (hX : IsViolated X) : idemMorph θ X * violatedIdem θ P = idemMorph θ X :=
  completeOrthogonalIdempotents_idemMorph.mul_sum_of_mem (by simpa using hX)

/-- $e_X f = 0$ when $X$ is not violated. -/
lemma idemMorph_mul_violatedIdem_of_not_isViolated {X : KLRWObject P}
    (hX : ¬IsViolated X) : idemMorph θ X * violatedIdem θ P = 0 :=
  completeOrthogonalIdempotents_idemMorph.mul_sum_of_notMem (by simpa using hX)

/-- $f e_X = e_X$ when $X$ is violated. -/
lemma violatedIdem_mul_idemMorph_of_isViolated {X : KLRWObject P}
    (hX : IsViolated X) : violatedIdem θ P * idemMorph θ X = idemMorph θ X :=
  (commute_idemMorph_violatedIdem X).symm.eq.trans (idemMorph_mul_violatedIdem_of_isViolated hX)

/-- $f e_X = 0$ when $X$ is not violated. -/
lemma violatedIdem_mul_idemMorph_of_not_isViolated {X : KLRWObject P}
    (hX : ¬IsViolated X) : violatedIdem θ P * idemMorph θ X = 0 :=
  (commute_idemMorph_violatedIdem X).symm.eq.trans
    (idemMorph_mul_violatedIdem_of_not_isViolated hX)

/-- For a morphism $a$ from $X$ to $Y$: $f a = a$ if $Y$ is violated and $f a = 0$ otherwise. -/
lemma violatedIdem_mul_of_mem {X Y : KLRWObject P} {a : KLRWAlg θ P}
    (ha : a ∈ klrwHom θ X Y) : violatedIdem θ P * a = if IsViolated Y then a else 0 := by
  rw [← idemMorph_mul_of_mem a ha, ← mul_assoc]
  split_ifs with hY
  · rw [violatedIdem_mul_idemMorph_of_isViolated hY]
  · rw [violatedIdem_mul_idemMorph_of_not_isViolated hY, zero_mul]

/-- For a morphism $a$ from $X$ to $Y$: $a f = a$ if $X$ is violated and $a f = 0$ otherwise. -/
lemma mul_violatedIdem_of_mem {X Y : KLRWObject P} {a : KLRWAlg θ P}
    (ha : a ∈ klrwHom θ X Y) : a * violatedIdem θ P = if IsViolated X then a else 0 := by
  rw [← mul_idemMorph_of_mem a ha, mul_assoc]
  split_ifs with hX
  · rw [idemMorph_mul_violatedIdem_of_isViolated hX]
  · rw [idemMorph_mul_violatedIdem_of_not_isViolated hX, mul_zero]

end KLRW
