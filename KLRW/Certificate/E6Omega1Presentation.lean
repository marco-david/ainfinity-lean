/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import KLRW.Certificate.PresentationCommand
public import KLRW.Certificate.TypeE
meta import KLRW.Certificate.PresentationCommand
meta import KLRW.Certificate.TypeA
meta import KLRW.Certificate.TypeE

/-! # A presentation of the cup module for `E₆`, `ω₁`

The KLRW algebra `A` over `ℤ` of type `E₆` with all parameters equal to `1`, with the black
strands `2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆` and two red strands labeled `ω₁` and `ω₆`. The
cup state `X` has 18 strands: the red strand `ω₁`, the 16 black strands
`1 3 4 2 5 4 3 1 6 5 4 2 3 4 5 6` along a maximal chain of the weights of the 27-dimensional
representation, and the red strand `ω₆`. Let `f` be the violated idempotent. This file proves a
presentation of the cup module `L = A e_X / A f A e_X`:

* `cokernelEquiv`: **the cokernel of `∂ : P_1 → P_0 = A e_X` is `L`.** Here `P_1` is the sum of
  22 projective modules `A e_Z`. The certificate has 22 morphisms from the states `Z` to `X`,
  words of crossings, one for each covering pair of the heap of the cup state: the crossing of
  two strands with adjacent labels (or of a red strand with the black strand next to it) that
  can be made neighbours by crossings of strands with commuting labels, after these crossings.
  The components of `∂` are right multiplications by their mirror images, as for every complex
  of left modules of a certificate (`KLRW/Exactness/LeftModule.lean`).
* `exists_sub_mem_span_violatedIdem`, `spanWitness_spanning_length`: `e_X A` is spanned over
  `ℤ`, modulo `A f A`, by 78 elements: the isomorphisms to `X` from the 78 states that are
  reached from `X` by crossings of strands with commuting labels. (By the symmetry of the
  algebra that reverses diagrams, `L` is then spanned over `ℤ` by 78 elements; this consequence
  is not stated here.)
* `mem_span_violatedIdem_of_forall_ne`: a morphism to `X` from any other state lies in `A f A`.

This is exactness of a resolution at `P_0` only. The algebra has about `4.6 * 10^11` states, too
many for a witness of exactness at every state; the argument here needs no list of states
(`KLRW/Certificate/CupSpan.lean`). Without data, and for all parameters that are units,
`KLRW/Minuscule/Presentation.lean` proves a presentation for minuscule states,
`KLRW/Minuscule/TypeE.lean` that `X` is minuscule and that `L` has rank 78, and
`KLRW/FreeStrand/Cases.lean` that `L` has an explicit projective resolution.

The three data files of `E6Omega1Presentation/` are written by
`python3 -I scripts/klrw_presentation.py E 6 1 --out KLRW/Certificate/E6Omega1Presentation`.
The script is not trusted: the theorems are about the data that Lean read and checked.

**The checks are compiled evaluations** (`native_decide`): `cert_summands_length`, `check_cert`,
`complex`, `checkDegreeZero_cert`, `spanWitness_spanning_length`, `checkSpanWitness_cert`,
`spanWitness_not_violated`, `cupObject_toList`, `cokernelEquiv`,
`exists_sub_mem_span_violatedIdem` and `mem_span_violatedIdem_of_forall_ne` depend on the axioms
that `native_decide` adds for these evaluations, that is, on the correctness of the Lean
compiler.

Lake does not track the data files. Their SHA-256 hashes are recorded here, so that this module
is rebuilt when the data is regenerated (`complex.json`, `factorizations.json`,
`presentation.json`):
`46fedc7580e70e88a01c88ee355af462e4b464ccbfd795fcb35df27eaea48a8b`
`c19b8f153136feb8db2118d9cd493a0397d38283c4fcf61d5858164c2b66e711`
`fbaf330531d74be5eaa8e33ddc54fa36f49a1ac626938be243640082e59c09cf`
-/

@[expose] public section

namespace KLRW.Certificate.E6Omega1Presentation

open KLRW

/-- The KLRW structure of type `E₆` with the black strands
`2α₁ + 2α₂ + 3α₃ + 4α₄ + 3α₅ + 2α₆` and two red strands labeled `ω₁` and `ω₆`. -/
def structureE6 : KLRWStructure (dynkinE 6) 2 where
  blackStrands := 2 • simpleRoot _ 0 + 2 • simpleRoot _ 1 + 3 • simpleRoot _ 2 +
    4 • simpleRoot _ 3 + 3 • simpleRoot _ 4 + 2 • simpleRoot _ 5
  redStrands := ![fundamentalWeight _ 0, fundamentalWeight _ 5]

klrw_certificate "E6Omega1Presentation/complex.json" for structureE6
  with KLRWParams.one ℤ (dynkinE 6)

/-- The cup state: the red strand `ω₁`, the black strands `1 3 4 2 5 4 3 1 6 5 4 2 3 4 5 6`,
and the red strand `ω₆`. -/
def cupState : List (StrandData (Fin 6) 2) :=
  [.red 0, .black 0, .black 2, .black 3, .black 1, .black 4, .black 3, .black 2, .black 0,
    .black 5, .black 4, .black 3, .black 1, .black 2, .black 3, .black 4, .black 5, .red 1]

klrw_presentation "E6Omega1Presentation" for check_cert at cupState

end KLRW.Certificate.E6Omega1Presentation
