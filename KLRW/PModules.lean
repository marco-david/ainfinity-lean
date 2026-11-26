/-
Copyright (c) 2026 Hallvard Hareide. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hallvard Hareide
-/

module

public import KLRW.KLRWCategory

/-!
# Violated idempotents in the KLRW algebra

We work inside the KLRW algebra $A$ = `KLRWAlg u ℏ P`, with coefficients in a commutative ring $S$
and parameters $u, ℏ ∈ S$. For an object $X$, write $e_X$ for the straight-line idempotent
`idemMorph u ℏ X`. An object is *violated* if its leftmost or rightmost strand is black. The element
$$f = \sum_{X \text{ violated}} e_X$$
(`violatedIdem`) is an idempotent. It is the first ingredient in the construction of the
module $L_λ = eA/eAfA$, where $e$ is a specific idempotent.

## Main definitions

* `KLRW.IsLeftViolated`, `KLRW.IsRightViolated`: an object is left (resp. right) violated if its
  leftmost (resp. rightmost) strand is black.
* `KLRW.IsViolated`: an object is violated if it is left or right violated.
* `KLRW.violatedIdem`: the idempotent $f = \sum_{X \text{ violated}} e_X$.

## Implementation notes

This implementation is based on Ben Webster's *Knot invariants and higher representation theory*,
Definition 4.3. There are two main discrepancies.

Firstly, Webster defines violated to only concern what we call left violated. This is to define the
cyclotomic quotient $A/AgA$ with $g$ the sum of all idempotents of left violated objects
(Definition 4.6).
Following LePage–Shende (Section 2.1), who work with the KLRW category without passing to a
cyclotomic quotient, this project works inside the full KLRW algebra $A$.
For the constructions that later require quotienting by right violated diagrams inside the
cyclotomic quotient (e.g. $L_λ$), we instead quotient by all violated diagrams in $A$. We expect
that this results in an isomorphic module, but there are some nuances in this translation which are
yet to be spelled out (see TODO).

Secondly, Webster defines violated to be a property of diagrams, whereas we define
violated objects. A diagram $a$ is violated in Webster's sense iff it factors as
$a = b \, e_X \, c$ for some left violated object $X$. One can likewise define the notion of
right violated diagrams, and the diagrams that are left violated or right violated span the
two-sided ideal $AfA$.

## TODO

* Formalize the characterizations of violated diagrams above.
* Prove that our $L_λ$ is isomorphic to Webster's.
* Spell out nuances of transitioning from $A$-modules to $A/AgA$-modules. For example, the
  transition from projective $A$-resolutions to projective $A/AgA$ resolutions.

## References

* [B. Webster, *Knot invariants and higher representation theory*, Mem. Amer. Math. Soc. 250
  (2017), no. 1191](https://arxiv.org/abs/1309.3796)
* [E. LePage and V. Shende, *Aganagic's invariant is Khovanov homology*
  (2025)](https://arxiv.org/abs/2505.00327)
-/

@[expose] public section

namespace KLRW

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {P : KLRWStructure V}
variable {S : Type*} [CommRing S] {u ℏ : S}


/-- An object is *right violated* if its rightmost strand is black. -/
def IsRightViolated (X : KLRWObject P) : Prop :=
  ∃ h : 0 < P.numStrands, (X.strandSeq ⟨P.numStrands - 1, by omega⟩).color = .black

/-- An object is *left violated* if its leftmost strand is black. `X` is left violated iff
`idemMorph u ℏ X` is violated in the sense of Webster's Definition 4.3. -/
def IsLeftViolated (X : KLRWObject P) : Prop :=
  ∃ h : 0 < P.numStrands, (X.strandSeq ⟨0, h⟩).color = .black

/-- An object is *violated* if its rightmost or leftmost strand is black. -/
def IsViolated (X : KLRWObject P) : Prop :=
  IsRightViolated X ∨ IsLeftViolated X

instance : DecidablePred (IsRightViolated (P := P)) := fun _ => exists_prop_decidable _

instance : DecidablePred (IsLeftViolated (P := P)) := fun _ => exists_prop_decidable _

instance : DecidablePred (IsViolated (P := P)) := fun X =>
  inferInstanceAs (Decidable (IsRightViolated X ∨ IsLeftViolated X))

variable (u ℏ) in
/-- The idempotent $f = \sum_{X \text{ violated}} e_X$, where $e_X$ is the straight-line
idempotent `idemMorph u ℏ X`. -/
noncomputable def violatedIdem (P : KLRWStructure V) : KLRWAlg u ℏ P :=
  ∑ X ∈ Finset.univ.filter (IsViolated (P := P)), idemMorph u ℏ X

/-- `violatedIdem` is idempotent, being a partial sum of orthogonal idempotents. -/
lemma isIdempotentElem_violatedIdem : IsIdempotentElem (violatedIdem u ℏ P) :=
  completeOrthogonalIdempotents_idemMorph.isIdempotentElem_sum

/-- $f e_X = e_X$ if $X$ is violated and $0$ otherwise. -/
lemma violatedIdem_mul_idemMorph (X : KLRWObject P) :
    violatedIdem u ℏ P * idemMorph u ℏ X =
      if IsViolated X then idemMorph u ℏ X else 0 := by
  classical
  simp [violatedIdem, Finset.sum_mul, completeOrthogonalIdempotents_idemMorph.mul_eq]

/-- $f e_X = e_X$ when $X$ is violated. -/
lemma violatedIdem_mul_idemMorph_of_isViolated {X : KLRWObject P}
    (hX : IsViolated X) : violatedIdem u ℏ P * idemMorph u ℏ X = idemMorph u ℏ X := by
  rw [violatedIdem_mul_idemMorph, ite_eq_left hX]

/-- $f e_X = 0$ when $X$ is not violated. -/
lemma violatedIdem_mul_idemMorph_of_not_isViolated {X : KLRWObject P}
    (hX : ¬IsViolated X) : violatedIdem u ℏ P * idemMorph u ℏ X = 0 := by
  rw [violatedIdem_mul_idemMorph, ite_eq_right hX]

/-- $e_X f = e_X$ when $X$ is violated. -/
lemma idemMorph_mul_violatedIdem_of_isViolated {X : KLRWObject P}
    (hX : IsViolated X) : idemMorph u ℏ X * violatedIdem u ℏ P = idemMorph u ℏ X :=
  completeOrthogonalIdempotents_idemMorph.mul_sum_of_mem (by simpa using hX)

/-- $e_X f = 0$ when $X$ is not violated. -/
lemma idemMorph_mul_violatedIdem_of_not_isViolated {X : KLRWObject P}
    (hX : ¬IsViolated X) : idemMorph u ℏ X * violatedIdem u ℏ P = 0 :=
  completeOrthogonalIdempotents_idemMorph.mul_sum_of_notMem (by simpa using hX)

end KLRW
