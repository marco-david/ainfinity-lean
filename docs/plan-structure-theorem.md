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
  (your team), the polynomial representation and the basis theorem (both done, §5.2).
* §5 is the shortest path I see to a command that produces a verified minimal linear resolution
  of `L_λ` for a minuscule `λ`. Its one large prerequisite was the basis theorem, which is now
  proved. What remains is listed in §6.

The decisions I need are in §7.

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

A command that takes a simply-laced `g` and a minuscule weight `λ`, obtains certificates from
untrusted code (Python), checks them, and adds to the environment

* the complex `P_•` of projective left modules over `A = KLRWAlg θ P`, with `P_0 = A e`;
* the augmentation `P_0 → L_λ`, where `L_λ = A e / A f A e` as in
  `KLRW/ViolatedIdempotents.lean` (`e` the idempotent of the object `θ = (λ, w, λ*)` for a
  complete minuscule word `w`, `f` the sum of the idempotents of the violated objects);
* a proof that this is a projective resolution (`CategoryTheory.ProjectiveResolution`), that it
  is *linear* (every component of the differential has degree 1, for the normalized grading
  shifts of the summands) and *minimal* (no component of the differential is invertible).

Linearity and minimality are read off the checked certificate. They are already available as
statements about the complex (`toIdempotentSumComplex_d_mem_grading`). The work is exactness.

### 5.2 Why exactness needs the basis theorem

A complex of projectives can only be shown exact if one knows when an element of `A` is zero.
The rewriting procedure of `KLRW/Straightening/` is sound (what it rewrites to zero is zero), but
soundness gives spanning sets only. The missing half, linear independence, is the *basis theorem*
(Khovanov–Lauda, Rouquier, Webster): for objects `X`, `Y` the space `e_Y A e_X` is a free left
module over the polynomial ring `Pol_Y` of the dots at `Y`, with one basis diagram for each
bijection that matches the strands of `X` with those of `Y` (red strands keep their order). Its
proof is the polynomial representation. This was the one large prerequisite, and nothing shorter
replaces it: every exactness argument I know of uses it, including the structure theorem.

*Status: proved*, for every commutative ring `S` and all parameters, with no axioms beyond the
standard three. `KLRW.normalBasis θ X Y` is a basis of `e_Y A e_X = klrwHom θ X Y` over `S`,
indexed by `normalIndexSet X Y`: an exponent vector `a` of dots at `Y` (zero on the red strands)
and a normal word `v` of crossings from `X` to `Y`, one normal word for each permutation
(`IsNormalWord`). The basis element is `y^a ψ_v` (`normalMorph`). Left multiplication by a dot
at `Y` maps basis elements to basis elements, which is the statement over `Pol_Y` in the form
that §5.3 uses. The files are `KLRW/PolynomialRep/` and `KLRW/Basis/`; the blueprint chapter is
"The basis theorem for the KLRW algebra".

### 5.3 The criterion, state by state

Fix an object ("state") `Y`. The differential of `P_•` is right multiplication, so it commutes
with left multiplication by the dots at `Y`. By the basis theorem, `e_Y P_•` is therefore a
bounded complex of finitely generated free graded `Pol_Y`-modules, with explicit matrices, and
`P_•` is exact where every `e_Y P_•` is.

1. *States where `L_λ` vanishes.* A bounded exact complex of free modules splits. So the
   certificate is a `Pol_Y`-linear contracting homotopy `h` with `d h + h d = 1`: finitely many
   matrices with polynomial entries. Lean checks the matrices of `d` with the existing zero test
   and the identity `d h + h d = 1` by polynomial arithmetic.
2. *The support states* (`Y = θ` and the objects obtained from it by commutation moves). Here
   the homology in degree 0 is `Pol_Y / (y_1, …, y_n)`, so the complex does not split. The
   certificate is a chain map `g` from the Koszul complex of `y_1, …, y_n` to `e_Y P_•`, and a
   contracting homotopy of the cone of `g`. Then `g` is a quasi-isomorphism, and the Koszul
   complex of the variables of a polynomial ring is exact in positive degrees.
3. *Degree 0.* Every component of `d_1` factors through violated objects, so the image of `d_1`
   lies in `A f A e`. The certificate gives the factorization and the zero test checks it. (In
   `sl₄ ω₂`, five of the six summands of `P_1` sit at violated objects. The sixth sits at
   `(λ, 1, 3, 2, 2, λ*)`, whose idempotent factors through a violated object because the strand
   `1` passes the red strand freely.) Conversely `A f A e` is the sum of the `A e_X A e` over the
   violated `X`, and step 1 at `X` gives `e_X A e ⊆ im d_1`. So `coker d_1 = L_λ`. Nothing about
   the dimension of `L_λ` is needed; step 2 even proves that `e_θ L_λ` has rank one.

The summands of the complex are `A g` for idempotents `g` that need not be of the form `e_X`
(divided powers). Right multiplication by `g` is a `Pol_Y`-linear idempotent `G` on the free
module `e_Y A e_X`, and the identity to check becomes `d h + h d = G` with `h = G h G`. So no
basis of `e_Y A g` is needed.

Objects that differ by a crossing of two strands that pass through each other freely
(`ψ² = 1`: black strands with non-adjacent labels, or a black strand `i` and a red strand `λ`
with `⟨αᵢ^∨, λ⟩ = 0`) are isomorphic in the KLRW category, so one state per class suffices.

Compared with the earlier draft of this section: no symmetric polynomials, no graded Nakayama
lemma, no rank certificates, no spectral sequence.

*The check, concretely.* With the basis in hand, no matrices are needed. Write the term in
degree `n` at the state `Y` as `⊕_s e_Y A e_{X_s}`, and let `D` be the differential of the
certificate. The homotopy certificate gives, for each summand `s` and each normal word `v` from
`X_s` to `Y`, an element `H_{s,v}` of the term in degree `n + 1` at `Y`, and an expansion
`ψ_v · D = Σ q · y^a ψ_{v'}` in the normal basis. Lean defines `h` on the basis by
`h (y^a ψ_v) = y^a H_{s,v}`, which is possible because the normal diagrams are linearly
independent, and checks two identities in the algebra with the existing zero test: the
expansion, and

`H_{s,v} · D + Σ q · y^a H_{s',v'} = ψ_v`.

Because the normal diagrams span, this gives `d h + h d = 1` on the whole term. For `sl₄ ω₂`
this is of the order of 180 states × 100 summands × a few words, some tens of thousands of zero
tests (an estimate, not measured), so probably `native_decide`.

### 5.4 What each side does

*Proved once in Lean:* left modules `A e_X` and the complex of modules of a checked certificate;
the basis theorem; soundness of the homotopy check; exactness of the Koszul complex of the
variables of a polynomial ring (not in Mathlib; cones and their homology sequence are).

*Checked per case in Lean:* per state, the matrices of `d` in the bases, and the homotopy
identities. With `decide +kernel` for small cases and `native_decide` for large ones.

*Exported by untrusted code (new):* per state, the homotopies. They are computed by linear
algebra over a polynomial ring, degree by degree. This can be added to Ivan's code or written
separately; nothing in it has to be trusted.

### 5.5 Limits

The check runs over the states up to isomorphism. `sl₄ ω₂` has 180 states before this
identification and `sl₅ ω₂` has 5040. `D₄ ω₁` should be within reach. `sl₇ ω₃` is not. For
the large cases the result stays "a linear complex of projectives", unless someone finds a
certificate of exactness that does not go state by state.

## 6. Work packages

Sizes are my estimates from the work so far (the certificate checker, about 5000 lines, took one
long session with subagents): S = a day, M = a few days, L = one to two weeks, XL = longer and
with real risk. They are not measured.

| id | package | needs | size | status / who |
|---|---|---|---|---|
| F1 | `q`-grading on `KLRWAlg` (issue #75); homogeneity of certificate components | — | M | done on this branch (`KLRW/Grading/`, `KLRW/Certificate/Grading.lean`); this is LePage–Shende's J-grading (§8) |
| F2 | Left modules `A e_X`, projectivity, the complex of modules of a checked certificate, the augmentation to `L_λ`, the reduction of exactness to states | F5 | M | the diagram flip is done (`KLRW/Flip.lean`); the rest is not started |
| F3 | Polynomial representation: operators on polynomial rings for the generators, all relations | — | L | done (`KLRW/PolynomialRep/`) |
| F4 | Basis theorem: `e_Y A e_X` is free on the normal diagrams. Independence from F3 (expansions over the field of fractions, Dedekind's lemma, specialization from the universal parameters). Spanning in general, by induction over words | F3 | L–XL | done (`KLRW/Basis/`), for every commutative ring and all parameters |
| F5 | `L_λ = A e / A f A e` as a left module | — | — | your team; a sketch is on the branch `L_lambda` (`KLRW/CupModule.lean`, `KLRW/CupFunctor.lean`), with `sorry` |
| A1 | Koszul complex of the variables of a polynomial ring; "contractible cone ⇒ quasi-isomorphism" | — | M | not started |
| A2 | Homotopy certificates per state: format, check, soundness (uses F4 as an interface) | F2 | M–L | not started |
| A3 | The command (reads or generates the certificate files, checks them, adds the declarations); export of the homotopies; `sl₂ ω₁`, `sl₃ ω₁`, `sl₄ ω₂` end to end | all | M | not started |
| A4 | Rescaling of parameters (items 17, 18) | F1 | M | not started |
| B1 | Certificate theorem with item 16 as a hypothesis (items 12–15) | F1, F2, F5 | XL | not started; only for cases too large for §5 |
| C | Item 16 itself | everything, plus theory that is not in Mathlib | beyond planning | not recommended now |

Order: F3 and F4 were the critical path and are done. Next are F2 (against the definitions of
the branch `L_lambda`: `projModule Y = A e_Y` and `cupModuleCat`), then A1 and A2, then the
command A3.

## 7. Decisions and questions

1. **Route.** Do you agree to aim for unconditional exactness per case (§5) and to leave item 16
   unformalized? The alternative is B1 with item 16 as a named hypothesis, for all cases.
2. **Export of the homotopies.** Route §5 needs new output from untrusted code (§5.4). Either
   Ivan's session adds it, or I write it here.
3. **A scalable certificate of exactness.** Does Ivan see a certificate that does not go state by
   state, for example exactness checked only at one idempotent per type, with a per-case proof
   that the `P(T)` generate? Without it the large cases stay conditional.
4. **The module `L_λ`.** For F2 I need from your team's definition only `L_λ = A e / A f A e`
   as a left module over `KLRWAlg θ P`. Its dimensions are not needed (§5.3, step 3). The
   sketch on the branch `L_lambda` has this form (`cupModule X` is the left ideal generated by
   the image of `e_X` in `A / A f A`), and its `projModule Y` is the module `A e_Y` that F2
   needs. F2 should start once that branch has landed, or on top of it.

## 8. Conventions that are settled

* **Modules are left modules** (Hallvard). The certificate stores a component from summand `a` to
  summand `b` as an element of `e_b A e_a` in Lean's product, and upstream lets it act by right
  multiplication on left modules of the algebra with the opposite product. To get left modules in
  Lean, F2 uses the diagram flip: `X ↦ A e_X`, and `f ∈ e_Y A e_X` acts as right multiplication by
  the flipped `f`, from `A e_X` to `A e_Y`. The cup module is characterized by the idempotents
  that act by zero on it, and the flip fixes every idempotent, so `L` corresponds to `L`.
* **Grading.** Dots have degree 2; a crossing of black strands `i`, `j` has degree `-a_ij`
  (Cartan matrix); a crossing of a black strand `i` with a red strand labeled `λ` has degree
  `⟨αᵢ^∨, λ⟩`. The coefficient ring is in degree 0. This is the *J-grading* of LePage–Shende
  (arXiv:2505.00327v1, §2, "Gradings"): of the gradings that rescale the dots and the crossings
  compatibly with the relations, the one that does not rescale the parameters. For `sl₂` they
  rescale the red–black crossing, the black–black crossing and the dot by `(1,0,0)`, `(0,1,0)`,
  `(0,0,1)`; then `u` has degree `(2,0,-1)`, `ℏ` has degree `(0,1,1)`, and J is `(1,-2,2)`.
  Their `u`- and `ℏ`-gradings, `(½,0,1)` and `(0,1,-1)`, give the parameters non-zero degree.
  These need a graded coefficient ring and are not formalized (issue #75, item 3).
* **Parameters.** The imported data is at `r = t = u = 1`, checked over ℤ and base-changed.
  The parameter monomials stored in the JSON files are dropped by the importer.
* **Red labels.** For `sl₅ ω₂` the two red strands are labeled `ω₂` and `ω₃` (the dual weight).
  The importer records and checks the labels.
