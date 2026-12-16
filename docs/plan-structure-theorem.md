# Plan: from a checked complex to "a projective resolution of the cup"

Draft for discussion, 2026-12-16. It answers the question "should the structure theorem be
formalized?" that came up when reviewing `LEAN_BRIDGE.md` (repository
`ivan-danilenko/klrw_project`, branch `claude/youthful-ride-a6dudi`, folder
`experiments/cup_brane/proofs/`; "upstream" below). Item numbers refer to §3 of that file.

## 1. Summary

* Lean can now prove that an exported complex is a complex of projective modules. It cannot yet
  prove that the complex is exact, that is, that it resolves the cup module `L`.
* Upstream gets exactness from the literature: the *structure theorem* (item 16) says that the
  minimal resolution of `L` is linear, and the *certificate theorem* (item 12) then identifies it
  with the exported complex by counting. So in the upstream plan the exported differential is
  never checked for exactness; exactness is inherited.
* The structure theorem rests on results whose proofs use quantum groups, canonical bases and
  geometry (perverse sheaves on quiver varieties, Koszul duality). None of this is in Mathlib.
  Formalizing it is not a project of weeks or months. I do not recommend starting it now.
* There is a second route that needs no literature: check exactness directly, case by case, by a
  finite computation. Upstream already did this for `sl₄ ω₂` (all 180 states). I recommend
  building this route first. It gives unconditional theorems for the small cases. It does not
  scale to the large cases (`sl₇ ω₃`), which would stay conditional on the structure theorem.
* Both routes need the same foundations: the grading (done), left modules and the cup module
  (your team), the polynomial representation and the basis theorem.

The decision I need is in §7.

## 2. What the structure theorem says, and where it is used

Item 16, which is clauses 1–3 and 5 of upstream Theorem 40.1 (`40_main_theorem.md` §2.1). For a
simply-laced `g`, a minuscule weight `ω`, a field of characteristic 0 and non-zero parameters:

| part | statement | used for |
|---|---|---|
| (a) | The modules `P(T) = A g_T` are all the indecomposable graded projectives up to shift. They are self-dual and are indexed by Lusztig's canonical basis. | the counts (item 15); "the" minimal resolution |
| (b) | Between them there are no maps of negative degree, and in degree 0 only scalars on each one. | reduction to a non-negatively graded basic algebra (items 13, 14) |
| (c) | `L` is the simple quotient of `P(c)`. | the start of the resolution |
| (d) | The minimal resolution of `L` is linear, of length `2N`. | **exactness of the exported complex** |

The certificate theorem (item 12) says: a complex of the right shape, with degree 1 components,
`d² = 0`, a differential that is injective on generators, and the right number of summands, is
the minimal resolution. Its proof takes the linear resolution that exists by (d), shows it is a
Koszul complex (item 13), and matches it with the given complex. Without (d) the theorem says
nothing: (d) is where exactness comes from.

## 3. What it rests on

From upstream `40_main_theorem.md` §2.5, §2.6 and §5.1 (their own account; all refereeing there
is internal to that project).

| part | rests on | in Mathlib today |
|---|---|---|
| (a), indexing | Varagnolo–Vasserot Thm 4.5 (projectives of KLR algebras are the canonical basis; geometric); Webster, *Canonical bases and higher representation theory*, Cor. 8.10; Webster, *Knot invariants and higher representation theory* (KIHRT) §5 and Thm 4.38 (`K₀` of the cyclotomic quotient is the tensor product representation); Bao–Wang Thm 2.9; Lusztig's book | no quantum groups, no canonical bases, no categorification |
| (b) positivity | Webster's Cor. 8.10 again ("mixedness"), and Webster arXiv:1611.06541 (`cor:pos-grading`, stated over ℂ, geometric) | no perverse sheaves, no quiver varieties |
| (c) | KIHRT Lemma 7.3 (elementary once modules exist) | nothing specific, but only module theory is needed |
| (d) linearity | the Calabi–Yau property of `L` (KIHRT Prop. 6.21: the Serre functor is the full twist; Props 7.11, 8.3); a homological epimorphism `A → T⁺` (Webster 1611.06541; Brundan, *Graded triangular bases*); Koszulity of the cyclotomic quotients (Webster arXiv:1409.4461 Thm 5.5) | none of it |

Upstream also records gaps on its own side: Lusztig's book was read by nobody there, the
geometric input of Varagnolo–Vasserot was not checked, and one inclusion in KIHRT's
standard-filtration proposition is asserted in the source without argument.

## 4. Can the structure theorem be formalized?

Piece by piece:

* **(c)** Yes, once the cup module exists. Small.
* **The basis theorem** (item 2, the other literature input). Yes. Upstream has a self-contained
  proof (`01_foundations.md` Thm A.5: a faithful polynomial representation). It is the classical
  argument for KLR algebras. Needed on every route. Large but routine.
* **Items 12–15** (certificate theorem, Koszul complexes, graded Morita reduction, counts). Pure
  homological algebra of graded algebras. Feasible, large. Useless without (d).
* **(b)**, in general: no realistic route. Every known proof is geometric. *Per case* it is a
  finite check once the basis theorem is available (graded dimensions of the spaces `g_T A g_U`).
* **(a)**, in general: needs the categorification theorem and canonical bases. Out of reach for
  now. Per case, "these `P(T)` are all the indecomposable projectives" can be certified by
  explicit decompositions of the state idempotents, at a cost per state.
* **(d)**: out of reach for now. It needs the Serre functor of the cyclotomic quotient, graded
  triangular bases, and the Koszulity of the cyclotomic quotients, each a research paper of its
  own.

So "formalize item 16 as stated" means formalizing a good part of the theory of categorified
tensor products of quantum group representations. I would put it at many person-years for an
expert team, on top of infrastructure that Mathlib does not have. I am confident about the order
of magnitude, not about a number.

What is realistic is to make item 16 *unnecessary* for the statement you want downstream.

## 5. The route that needs no literature: exactness, checked per case

### 5.1 Target

For each imported case, a Lean theorem without hypotheses:

> The complex of left `A`-modules given by the checked certificate is exact in positive degrees,
> and its homology in degree 0 is the cup module `L`.

In Mathlib terms: a `CategoryTheory.ProjectiveResolution` of `L` in the category of left modules
over `KLRWAlg θ P`. First over ℚ with all parameters 1; over any field of characteristic 0 by
base change; at other non-zero parameters by rescaling (items 17, 18).

This is the property the braiding computations need (the complex represents `L` in the derived
category). Minimality and linearity are not part of it. Minimality can be added per case later
(every component acts by zero on `L`), if you need it.

### 5.2 The criterion (upstream `26_whole_states.md` §4, used there for `sl₄ ω₂`)

Fix a state `s`. Let `Λ` be the symmetric polynomials in the dots of each colour. `Λ` is a
polynomial ring, it is central in `A`, and by the basis theorem every `e(s) A e(t)` is a free
`Λ`-module of finite rank. So `C = e(s) X` is a bounded complex of finitely generated free graded
`Λ`-modules, and `X` is exact if and only if every `e(s) X` is.

1. *States where `L` vanishes.* If the finite-dimensional complex `C ⊗_Λ κ` is exact, then `C`
   is exact (graded Nakayama for complexes).
2. *States in the support of `L`.* Here `C ⊗_Λ κ` is not exact, and its dimension pattern alone
   does not suffice (upstream has a counterexample). Upstream's Lemma 26.R1 closes the gap with a
   degree-by-degree check up to a bound, proved with a spectral sequence. An alternative that
   avoids spectral sequences: give a chain map from a Koszul complex to `C` that becomes a
   quasi-isomorphism after `⊗_Λ κ`, and apply step 1 to its cone. Which of the two to formalize
   is an open design question.
3. *Finite linear algebra.* Exactness of a finite-dimensional complex with `d² = 0` follows from
   lower bounds on the ranks of its differentials. A lower bound on a rank over ℚ is certified by
   a non-zero minor, or by the rank modulo a prime (item 9).

For `sl₄ ω₂` this is 180 states, with complexes of total dimension 400 per state (2 permutations
times 2 from the coinvariants, times 100 summands). Small.

### 5.3 What each side does

*Proved once in Lean:* the basis theorem; the functor from the certificate's complex to left
modules; the two lemmas of commutative algebra (steps 1 and 2); the rank lemma (step 3).

*Checked per case in Lean:* for every state, the matrices of the differential on `C ⊗_Λ κ` and
the rank witnesses. Each matrix entry is an identity in the algebra, so the existing zero test
(straightening) certifies it; no verified normal form is needed, only the independence statement
of the basis theorem.

*Exported by the Python side (new):* per state, the bases, the matrices and the rank witnesses.
Upstream's scripts `26_exactK.py` and `R26_exact.py` already compute what is needed for
`sl₄ ω₂`; they would have to write it out.

### 5.4 Limits

The check runs over all states. `sl₄ ω₂` has 180 and `sl₅ ω₂` has 5040, which is fine with
compiled evaluation. `D₄ ω₁` should be within reach. `sl₇ ω₃` is not: it has far too many states.
For the large cases the result stays "a complex of projectives, which is the minimal resolution
if item 16 holds", unless someone finds a certificate of exactness that does not go state by
state. That is a question for Ivan (§7).

## 6. Work packages

Sizes are my estimates from the work so far (the certificate checker, about 5000 lines, took one
long session with subagents): S = a day, M = a few days, L = one to two weeks, XL = longer and
with real risk. They are not measured.

| id | package | needs | size | status / who |
|---|---|---|---|---|
| F1 | `q`-grading on `KLRWAlg` (issue #75); homogeneity of certificate components as a statement about the algebra | — | M | done on this branch (`KLRW/Grading/`, `KLRW/Certificate/Grading.lean`), with the coefficient ring in degree 0 |
| F2 | Diagram-flip anti-involution of `KLRWAlg`; the functor from the KLRW category to left modules (`X ↦ A e_X`); projectivity of `A e` and `A g`; the complex of modules of a checked certificate | — | M | not started |
| F3 | Polynomial representation (item 3) | F2 helps | L | not started |
| F4 | Basis theorem (items 1 and 2 as a statement about bases; `A` free over `Λ`) | F3 | L–XL | not started |
| F5 | Cup module `L` as a left module; `e(s) L` is one-dimensional at the support states and zero elsewhere | — | — | your team |
| A1 | Graded Nakayama for bounded complexes of free modules over a graded polynomial ring | — | M–L | not started |
| A2 | Closing lemma at the support states (§5.2, step 2) | A1 | L | design open |
| A3 | Rank certificates over ℚ; exactness of finite-dimensional complexes | — | S–M | not started |
| A4 | Exactness certificate format, importer, per-case check; `sl₄ ω₂` end to end | F2, F4, F5, A1–A3, Python export | L | not started |
| A5 | Rescaling of parameters (items 17, 18) | F1 | M | not started |
| B1 | Certificate theorem with item 16 as a hypothesis (items 12–15) | F1, F2, F5 | XL | not started; only needed for the large cases |
| C | Item 16 itself | everything, plus theory that is not in Mathlib | beyond planning | not recommended now |

Suggested order: F2 and F3 in parallel, then F4; A1 and A3 can start any time
(they do not touch KLRW); A2 and A4 once the Python export exists. B1 only if you want
conditional statements for the large cases in Lean.

## 7. Decisions and questions

1. **Route.** Do you agree to aim for unconditional exactness per case (§5) and to leave item 16
   unformalized? The alternative is B1 with item 16 as a named hypothesis, for all cases.
2. **Python export.** Route §5 needs new output from the Python side (§5.3). Is Ivan's session
   able to add it, starting with `sl₄ ω₂`?
3. **A scalable certificate of exactness.** Does Ivan see a certificate that does not go state by
   state, for example exactness checked only at one idempotent per type, with a per-case proof
   that the `P(T)` generate? Without it the large cases stay conditional.
4. **The cup module.** For A4 I need from your team's definition: `L` as a left module over
   `KLRWAlg θ P`, and the lemma that `e(s) L` is one-dimensional at the support states and zero
   at the other states.

## 8. Conventions that are settled

* **Modules are left modules** (Hallvard). The certificate stores a component from summand `a` to
  summand `b` as an element of `e_b A e_a` in Lean's product, and upstream lets it act by right
  multiplication on left modules of the algebra with the opposite product. To get left modules in
  Lean, F2 uses the diagram flip: `X ↦ A e_X`, and `f ∈ e_Y A e_X` acts as right multiplication by
  the flipped `f`, from `A e_X` to `A e_Y`. The cup module is characterized by the idempotents
  that act by zero on it, and the flip fixes every idempotent, so `L` corresponds to `L`.
* **Grading.** Dots have degree 2; a crossing of black strands `i`, `j` has degree `-a_ij`
  (Cartan matrix); a crossing of a black strand `i` with a red strand labeled `λ` has degree
  `⟨αᵢ^∨, λ⟩`. The coefficient ring is in degree 0.
* **Parameters.** The imported data is at `r = t = u = 1`, checked over ℤ and base-changed.
  The parameter monomials stored in the JSON files are dropped by the importer.
* **Red labels.** For `sl₅ ω₂` the two red strands are labeled `ω₂` and `ω₃` (the dual weight).
  The importer records and checks the labels.
