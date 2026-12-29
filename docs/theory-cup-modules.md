# General theory of the cup modules of minuscule weights

**Status (2026-12-29).** This note was written by an agent of the working session of 2026-12-29,
at the request "develop more general theory for these invariants and modules". It is a research
note: nothing in it is used by the Lean library, and nothing in it is in Lean unless it is marked
**[Lean]**. The marks on the statements are the agent's. Afterwards the following was checked a
second time, by the lead of the session:

* **1.1** (the groups `Ext^n(L, L)`): the argument was read; it uses only the two Lean inputs it
  names. The program `minus.py` was run again with the same output: one far class in all 28
  cases, and 78 and 13110 maximal chains for E₆ and E₇, which are the ranks in
  `KLRW/Minuscule/TypeE.lean`.
  Since then 1.1 is a theorem of the library, for two red strands and weight zero
  (`KLRW.KLRWObject.IsMinuscule.cupExtBasis`; `docs/plan-type-e.md`, §11.25). The product of
  `Ext` is in Lean for `sl_{N+1}` with `ω₁` only (2.1); its internal grading is not in Lean.
* **1.3** (formality): read; it is the usual argument by degrees. It needs the cone to be
  homogeneous, which is in Lean only for the cases given by certificates.
* **2.1** (`sl_{N+1}`, `ω₁`): the description of the complex agrees with the docstring of
  `KLRW.SlOmega1.cupComplex`, and that `x` commutes with the differential was checked by hand.
  Since then 2.1 is a theorem of the library, for all unit parameters
  (`KLRW.SlOmega1.extAlgEquiv`; `docs/plan-type-e.md`, §11.28).
* **2.3**: `xpower.py` was run again on sl₄ ω₂, sl₅ ω₂ and D₄ ω₁, with the same values 2, 5, 2.
  Its input complexes come from the program of another agent and are not checked by Lean.
  `extring.py` and `ringiso.py` were not run again.
* **4.1**: the two statements cited from 1611.06541 were read in the source and say what is
  claimed. Whether the algebra of this repository is among the algebras they cover was not
  checked (the agent says the same).
* **6.2**: checked by hand (`b (b - 2) = 0`).

* **7.1**: since then a theorem of the library, under the hypotheses that the complex is
  graded and that no summand of degree 1 or 2 has the shift of the summand of degree 0
  (`KLRW.isRigid_dMatrix`, `KLRW.isUnobstructed_dMatrix`; `docs/plan-structure-theorem.md`,
  "The cones around unit parameters"). 7.2 and 7.3 are not in Lean.

Not checked a second time: 2.5 to 2.8, 3, 4.2, 4.3, 5, 7.2 and 7.3, with one exception: the counts
cited from the agent `pieces` in 5.1 were run again afterwards (the eight complete cases and
`E₆ ω₁`); see `docs/plan-type-e.md`, §11.24, which also says what was not run again.

The programs named `tests/…` and the data they read are in the scratch folder of that session
and are **not in this repository**, except where a later commit says so. `agents/pieces`,
`agents/hbar` and `gendesign` are other agents of the same session; `docs/plan-type-e.md`
(sections 11.21 to 11.24) and `docs/plan-structure-theorem.md` record what was verified of their
work.

Marks. **[proof]**: argument complete here from the named inputs. **[Lean]**: in the repository.
**[known]**: read in the source of the paper; the arXiv number and the LaTeX label are given,
because statement *numbers* were not compiled. **[computed]**: checked by a named program on named
cases. **[sketch]**, **[conjecture]**, **[guess]**: as said. "Reference project" is the read-only
clone `klrw_project/experiments/cup_brane`. Its notes are internal and were read only in part;
nothing here is marked [known] on their authority.

## 0. Notation

* `g` simply laced of finite type; `λ` a minuscule fundamental weight; `λ*` its dual; `W_λ` the set
  of weights of `V(λ)`.
* `d(μ)` for `μ ∈ W_λ`: number of simple roots subtracted from `μ` to reach the lowest weight. `N =
  d(λ) = dim_C G/P_λ`. `Q(s) = Σ_μ s^{d(μ)}`, the Poincaré polynomial of `G/P_λ` (`s` in
  cohomological degree 2).
* `A`: the KLRW algebra (Webster's `T~^{(λ,λ*)}`, strands may be left of the first red strand) in
  weight zero: two red strands and `N` black ones. `S` a commutative ring; the parameters `r, t, u`
  are units unless said otherwise. Then `A` is graded, a dot has degree 2.
* A **far class** is a set of states joined by exchanging distant neighbouring strands. `X` is the
  cup state: `R1`, a reduced word from `λ` to the lowest weight, `R2`. `f` is the sum of the
  idempotents outside the far class of `X`. `L = A e_X / A f A e_X`.
* `Δ_μ`: the standard module of `R1·block1·R2·block2`, where `block1` leads from `λ` down to `μ` and
  `block2` has `d(μ)` strands. `C_μ`: its resolution by the cube of `2^N` vertices. The vertex `T`
  replaces each block `R·b_1…b_m` by `rev(T)·R·(the rest)`; it has homological degree `|T|`.
* `P•`: the iterated cone of the `C_μ`, `C_μ` placed from degree `d(μ)` on. It is a projective
  resolution of `L` of length `2N` **[Lean]** `IsMinuscule.exists_projectiveResolution_cupModule`.
* `E = Ext_A^*(L, L)` with the Yoneda product, and its internal grading.
* **(P)** positivity: `A` is graded Morita equivalent to an algebra concentrated in degrees `≥ 0`
  with semisimple degree 0. **(L)** linearity: in the minimal graded resolution of `L`, the term of
  homological degree `h` is generated in internal degree `h`.

## 1. The groups `Ext(L, L)` (thread A)

**1.1 [proof; inputs in Lean].** *For every commutative ring `S`, `Ext^n_A(L,L)` is free over `S`,
zero for odd `n`, and of rank `#{μ : d(μ) = j}` for `n = 2j`. It sits in internal degree `n` (the
shift that makes `P•` homogeneous).* Proof. `Hom_A(A e_Y, L) = e_Y L`, which is zero unless `Y` is
in the far class of `X`, and is `S` for each such `Y`. All black strands of a vertex `T` of `C_μ`
lie between the red strands iff `T ∩ block1 = ∅` and `T ⊇ block2`; so there is exactly one such
vertex, `T = block2`. Its state is `R1·block1·rev(block2)·R2`, a path from `λ` through `μ` to the
lowest weight, so it is a minuscule state, hence in the far class of `X` (**[Lean]**
`IsMinuscule.isFarReachable`). Its degree is `d(μ)+|block2| = 2d(μ)`. So `Hom(P•,L)` lives in even
degrees, its differential is zero, and it is free with one generator per weight. ∎ [computed,
`tests/minus.py`] One commutation class for all weights in A1–A7 (all nodes up to duality), D4–D8
(ω1 and spin), E6 ω1, E7 ω7.

**1.2 [proof].** *`E` commutes with base change: `E_S = E_Z ⊗ S` as rings, when the parameters are
1.* `P•` over `S` is `P•` over `Z` tensored with `S`, and `Hom(P•,L)` has zero differential and free
terms, so classes, lifts and products base change. ∎

**1.3 [proof] Formality.** *Over a field, `RHom_A(L,L)` is formal, by degrees alone: in the minimal
A∞-model with the internal grading, `m_n` has homological degree `2−n` and internal degree 0, while
`E` is concentrated on the diagonal, so `m_n = 0` for `n ≠ 2`.* ∎ So the thick subcategory generated
by `L` is `perf(E)`: the graded ring `E` is a complete invariant of it. The same argument works over
`S`, since `E` is free. This is the natural meeting point of the `AInfinity/` and `KLRW/` libraries.

## 2. The ring `E`

**2.1 [Lean] Type A, `λ = ω1`.** *For `g = sl_{N+1}` and every commutative
ring `S`: `E ≅ S[x]/(x^{N+1})`, `x` of degree 2; that is, `H*(P^N; S)`.* Proof. The resolution
`SlOmega1.cupComplex` has summands `(R, j)`, `|R|+j ≤ N`, in degree `|R|+2j`; the object depends
only on `R`; the differential removes an edge from `R`, or adds an edge and lowers `j` by one. Let
`x : (R,j) → (R,j−1)` be the identity, and 0 on `j=0`. It lowers the degree by 2. It commutes with
the differential: the scalars do not depend on `j`; the bound `|R|+j ≤ N` is preserved by every map;
and for `j ≤ 1` both composites through "add an edge" vanish. `Ext^{2j}` is spanned by the
projection of `(∅,j)` followed by `P_0 → L` (**[Lean]** `Ext.lean`), and that is `x^j`. ∎

**2.2 [proof] Under (P) and (L) the ring is linear algebra over the ground field.** *Let `P•` be the
minimal resolution over a field, with summands `P_b<h>`. Then `Ext^n(L,L)` is the space of families
of **scalar** matrices, one block for each pair (kind `b`, degree `h`) from the multiplicity space
in degree `h` to that in degree `h−n`, that commute with the differential.* Proof. A chain map `P• →
P•[−n]<−n>` has components `P_b<h> → P_c<h−n>` of internal degree 0 after the shift, so scalars for
`b=c` and zero otherwise. A homotopy would have components of degree −1, so it is zero. ∎ So `E`
acts on `M_b = ⊕_h k^{m_b(h)} = Ext^*(L, L_b)` for every kind `b`, and `M_c` for the cover `P_c` of
`L` is `E` itself.

**2.3 [computed].** `tests/extring.py` solves 2.2 modulo `p = 2^61−1` on the minimal complexes of
the folder `gendesign/data`.

| case | `G/P` | dimensions | commutative | `x^N` / generator of the top degree | integral comparison (`ringiso.py`) |
|---|---|---|---|---|---|
| sl4 ω2 | Gr(2,4) | 1 1 2 1 1 | yes | 2 | `x, y` satisfy the relations of `H*(Gr(2,4);Z)` and generate |
| sl5 ω2 | Gr(2,5) | 1 1 2 2 2 1 1 | yes | 5 | same for Gr(2,5) |
| sl6 ω2 | Gr(2,6) | 1 1 2 2 3 2 2 1 1 | yes | 14 | same for Gr(2,6) |
| D4 ω1 | Q^6 | 1 1 1 2 1 1 1 | yes | 2 | `x^3 = e+e'`, `e² = 0`, `ee' = pt` |
| D5 ω1 | Q^8 | 1 1 1 1 2 1 1 1 1 | yes | 2 | `x^4 = e+e'`, `e² = pt`, `ee' = 0` |
| sl6 ω3 | Gr(3,6) | cover: 1 1 2 3 3 3 3 2 1 1 | not tested | 42 | not tested |
| D5 ω5 | OG(5,10) | cover: 1 1 1 2 2 2 2 2 1 1 1 | not tested | 12 | not tested |

The last two rows are from `tests/xpower.py`, which lifts only `x`, row by row; every row had
exactly one solution, as 2.2 predicts. The values 42 and 12 had been written down as predictions
before these runs. Signs are up to the choice of generators. In the first five cases all Poincaré
pairings have determinant ±1. The numbers 2, 5, 14, 2, 2, 42, 12 are the degrees of these varieties
in their minimal embedding. "Integral" means: with the small integers recognized modulo `p`; it is
evidence over `Z`, not a proof.

**2.4 [conjecture].** *`E_Z ≅ H*(G/P_λ; Z)` as graded rings, for all minuscule `λ` of simply-laced
type.* It holds for sl_n ω1 (2.1, over every ring). For sl6 ω3 and D5 ω5 only `x^N` was tested.
Next: E6, where `x^16 = 78` is expected. In KIHRT (1309.3796, section on functoriality, after
`Frob-conj`) commutativity of this algebra is stated as not known, and the question "is it the
cohomology of a space?" is asked, with the orbit closure in the affine Grassmannian as "one natural
guess". **[known: that it was open in 2015]** I did not search later literature systematically.

**2.5 Geometric reason. (a) [proof]** *Let `Z` be smooth projective over `C`, `i : Z → T*Z` the zero
section. Then `Ext^*(i_*O, i_*O) ≅ ⊕_{p,q} H^p(Z, Ω^q)` as rings, in degree `p+q`; for `Z = G/P`
this is `H*(Z;C)`.* Let `C^×` scale the fibres. The local algebra `RHom(i_*O,i_*O)` has cohomology
sheaves `Λ^q(normal bundle) = Ω^q`, with weight `q` in degree `q`. In each weight only one
cohomology sheaf occurs, so truncation weight by weight gives a chain of quasi-isomorphisms of
sheaves of dg algebras with `⊕Ω^q[−q]`. Take global sections. For `G/P`, `H^{p,q} = 0` for `p ≠ q`
and the ring is `⊕H^{p,p} = H*(G/P)`. ∎ Any line bundle on `Z` gives the same ring. For the groups
this is Lemma `lem:updown` with Cor. `cor:circle` of Cautis–Kamnitzer 0710.3216, for
projective-space fibres **[known]**. **(b) [sketch]** By Webster 2211.02099 (Theorem
`thm:D-equivalence`, char 0) the cylindrical version of `A` is the endomorphism ring of a tilting
generator on the resolved slice, here `T*(G^∨/P_λ)`; its Theorem `th:knot-invariant` says that the
planar and cylindrical link invariants agree **[known]**. Aganagic 2207.14104 (section `s:Gras`)
takes the structure sheaf of `G/P` as the cup **[known, stated at the level of physics]**. Missing
for a proof of 2.4 over `C`: that the cylindrical cup module corresponds to a line bundle on the
zero section. This one identification would settle 2.4 over `C`.

**2.6 [proof] A central class of degree 2 from a deformation.** Over a field `k`, let the double
crossing of the first (last) red strand with a black strand of its colour be `y − z_1` (`y − z_2`)
and put `z_1 − z_2 = ε`, `ε² = 0`. *The class `x ∈ Ext^2(L,L)` of this first-order deformation is
not zero and is central in `E`. As `Ext^2(L,L)` has rank 1, it spans it.* Proof. The deformation is
flat by the basis theorem, so it is a class in `HH^2(A)`; its image in `Ext^2(L,L)` is the
obstruction to lifting `L`, and the image of `HH^*(A)` is graded central. Suppose a flat lift `M`
exists. It is cyclic by Nakayama, and `fM = 0` because `fM` is a flat lift of `fL = 0`. On `e_X M`:
the first black strand is next to `R1`, and crossing it leaves the far class, so its dot is `z_1`.
For each covering pair of the heap the crossing leaves the far class, so the two dots are equal. The
last strand gives dot `= z_2`. The heap is connected, so `ε = z_1 − z_2` kills `e_X M`, a free
`k[ε]`-module of rank 1. Contradiction. ∎ For sl_n ω1 the curvature is explicit: `d² = (Σ_e c_e
p_e)·x` with `x` as in 2.1 and `p_e` the edge polynomials. **[proof]**: this is the identity
(lower)(raise)+(raise)(lower) = Σ c_e p_e behind `cupDiff`. *To check before Lean:* whether
`KLRWParams` admits these constants.

**2.7 [proof, conditional].** *If `x^N ≠ 0` over the field `k`, then `E` is commutative for `(D_n,
ω1)`.* The dimensions are 1 except 2 in the middle, so `E` is generated by the central `x` and one
further element. ∎ The condition holds modulo `2^61−1`, hence in characteristic 0, for D4 and D5
[computed].

**2.8 [conjecture, with sketch] Chevalley formula.** *In the basis `σ_μ` of 1.1, up to signs `x·σ_μ
= Σ σ_ν` over the weights `ν = μ+α_i`; hence `x^N = deg(G/P_λ) = rank L`.* The number of maximal
chains of `W_λ` is the number of reduced words, i.e. the rank of `L`: 78 for E6, 13110 for E7
[computed, `minus.py`; agrees with Lean `Rank.lean`]. Sketch: in the cone over `k[ε]` each cube
still squares to zero, and `d² = ε·x` lives on neighbouring cubes, where the gluing map `Δ_μ → Δ_ν`
does not deform. Missing: the coefficient at the two cup vertices is a unit, and the signs are
coherent around squares. Consequence: over a field of characteristic dividing `deg(G/P_λ)` one has
`x^N = 0`.

**2.9 Parameters.** Unit parameters can be rescaled to 1 on a tree (**[Lean]**), so they give no
equivariant or quantum version of `E`. The parameter that matters is the difference `z_1 − z_2`, and
it obstructs `L` (2.6) instead of deforming it.

## 3. The cone of cubes (thread B)

**3.1 [known]** KIHRT 1309.3796: `lem:Lco-simple` (`L` is the simple quotient of the first standard
module), `pro-res` (cube resolution of a standard module, over the cyclotomic quotient `T^λ`),
`sta-res` (resolution of `L` by objects filtered by standard modules), and the corollary `LM` that
`Ext^i(L, −)` into the last standard module is concentrated in `i = 2ρ^∨(λ)`. **What the repository
adds**: the algebra with free strands, every commutative ring, one standard module per weight in an
explicit complex (`standardComplex_exact`), and an explicit cone. `sta-res` does not say this; it
only locates the terms.

**3.2 [proof from 3.1 and Lean].** *In the graded Grothendieck group `[L] = Σ_μ (−q)^{d(μ)} [Δ_μ]`:
the invariant vector of `V(λ)⊗V(λ*)`.* So the standard complex is the BGG resolution of the trivial
representation, categorified: one term per weight in place of one per Weyl group element, because
`λ` is minuscule. This is uniform in `g`; no case enters.

**3.3** Uniform and in Lean: rank of `L`, uniqueness of the far class, exactness of the standard
complex, the cone over every ring with unit parameters. Case by case: only splitting the cone into
its minimal summand.

## 4. Positivity, duality, linearity (thread C)

**4.1 [known] (P) over `C`, all simply-laced `g`.** Webster 1611.06541, Cor. `cor:pos-grading` (`K =
C`: the Steinberg algebra is graded Morita equivalent to a non-negatively graded one with semisimple
degree 0) with Theorem `thm:wKLR` (isomorphism with weighted KLR algebras). Also Webster 1209.0051,
Prop. `wKLR` and Theorem `tensor` (field of char 0, symmetric Cartan matrix, all `λ_i` dominant):
indecomposable projectives of the tensor product categorification give the canonical basis. I did
not check the dictionary between their diagram conventions and the Lean ones.

**4.2 [proof, two inputs to verify] Duality without geometry.** *`RHom_A(L, A) ≅ L^flip [−2N]`, with
internal shift `2N`, where `flip` is the module over the mirrored algebra.*
1. `Hom_A(−,A)` sends `A e_Y` to `e_Y A`. The vertex `T` of `C_μ` has state `rev(T_1) R1 (rest)
   rev(T_2) R2 (rest)`. In the dual cube its degree is `N−|T|`. This is the vertex `T^c` of the cube
   of the **mirrored** standard module `rev(block1) R1 rev(block2) R2`, whose strands move right
   across their red strand. So `RHom(Δ_μ, A) = Δ'_μ[−N]`. [The equality of states: computed on 200
   random vertices for each case of `minus.py`; it is also immediate.]
2. Dualizing the standard complex puts `Δ'_μ` in cohomological degree `N + d(μ)`. In the mirrored
   standard complex it has homological degree `|block1| = N − d(μ)`. These agree after the shift by
   `2N`, and the mirrored complex resolves the mirrored cup module.
3. The maps agree up to units if (i) `Hom(Δ_μ,Δ_ν)` in the relevant degree is free of rank 1 on the
   map used, for neighbours, and (ii) the composites around the squares of `W_λ` are not zero
   divisors. Then the units form a cocycle on the cube complex of a finite distributive lattice,
   which is contractible, so they are removed by rescaling. **Inputs to verify: (i), (ii), and that
   in step 1 the dual cube maps are the mirrored cube maps up to such units.** Until then this is a
   [sketch].

**4.3 [proof].** *Over a field, (P) and 4.2 imply (L), `pd L = 2N`, and `m_b(h) = m_b'(2N−h)` with
`b'` the mirrored kind.* In the minimal resolution let `P_b<j>` occur in degree `h`. The
differential has entries in the radical, so by (P) in degrees `≥ 1`; hence `j ≥ h` by induction on
`h`. By 4.2 the dual of the minimal resolution is, after the shift `2N`, the minimal resolution of
the mirrored module, so `2N − j ≥ 2N − h`. So `j = h`. ∎ **So (L) for E6 and E7 in characteristic 0
needs only 4.1 and 4.2, and no computation.** This is the cheapest rigorous route I found. The
reference project claims the same result (its Theorem 40.1) through Serre functors; I did not
referee it.

**4.4 [known, a different statement]** `T^λ` (the *cyclotomic quotient*) is Koszul for minuscule
weights: Webster 1409.4461, corollary of Theorem `maltese-koszul`; for sl_n, `sln-Koszul` in
1309.3796. **Koszulity of `A` itself is open here**; (L) says only that `L` has a linear resolution.

## 5. How many summands (thread D)

**5.1 [proof from (P),(L), 4.1].** `Σ_h m_b(h)(−q)^h` is the coefficient of the canonical basis
element `b` in `Σ_μ (−q)^{d(μ)}[C_μ]`. By (L) a term of degree `h` has shift `h`, so nothing cancels
and the coefficient determines all `m_b(h)`. **[computed, `agents/pieces`]** no wrong signs in ten
cases, totals 12, 100, 554, 692, 2854, 4273, 12366, 20108 (the first eight in its list), D6 ω6 1 666
274, **E6 ω1 2 744 870** (symmetric about degree 16). The cover of `L` occurs with multiplicities
`Q(s)`, as 2.2 and 1.1 require (E6: 1 1 1 1 2 2 2 2 3 2 2 2 2 1 1 1 1).

**5.2 [computed] / [conjecture].** Between two kinds the space of degree-1 maps has rank ≤ 1 in all
ten cases (E6: 564 039 pairs). I have no proof. As these ranks are the `μ`-coefficients of a
canonical basis, I expect failure for large cases; the first to test are sl8 ω4 and E7. If the rank
is 1, the complex is a quiver representation with scalar entries, which is what makes 2.2 small.

## 6. The prime 2 for E6 (thread E)

**6.1 [Lean/repository notes, plan 11.21].** In E6 the cup idempotent has degree-0 endomorphism ring
`Z ⊕ Zb`, `b² = 2b`. It splits exactly when 2 is invertible. **6.2 [proof from 6.1].** *Over a field
of characteristic 2 the module `A e_X` of E6 is indecomposable as a graded module and is the
projective cover of `L`; over a field of another characteristic it is the sum of two
indecomposables.* A graded summand is a degree-0 idempotent; the ring `k[b]/(b²−2b)` is local iff `2
= 0` in `k`. ∎ So the indecomposable projectives over `F_2` are **not** the reductions of the
canonical-basis ones, and the counts of 5.1 cannot be used over `F_2`. The resolution and 1.1 hold
over `Z` regardless. More generally, if `b = a a'` factors through another state with `a' a = m`,
then `b² = m b`, and exactly the primes dividing `m` are bad for this summand. **6.3 [guess].** `m =
2` is the local intersection form of a `P^1`-like fibre, a case of the torsion that makes
`p`-canonical and canonical bases differ. The same should happen for D6 ω6 and sl8 ω4. A prime is
bad iff it divides the determinant of a degree-0 pairing `Hom(P_b, A e_Y) × Hom(A e_Y, P_b) → k`. I
have no formula for the set of bad primes. Do not confuse them with the primes dividing `deg(G/P_λ)`
(2.8), at which `x^N` vanishes; for sl4 ω2 the prime 2 is of the second kind and not of the first.

## 7. Deforming the cones (thread F)

**7.1 [proof].** With unit parameters, `H^n(End P•)` in internal degree 0 is `S` for `n=0` and zero
for `n≠0`: this is 1.1, since `Ext^n` has internal degree `n`. So the cone is rigid and unobstructed
for homogeneous deformations. This agrees with `agents/hbar` (End of the cone: 1, 0, 0 in degrees 0,
1, 2). **7.2 [sketch].** When the parameters go to zero the gluing maps `Δ_μ → Δ_ν` may be scaled to
zero and the cone degenerates to the direct sum of the cubes. There each neighbouring pair gives a
class in `H^1`, and composites give `H^2`; gluing back in is a Maurer–Cartan problem over the poset
`W_λ`. At each step the choice is unique up to a unit, because the relevant `Hom` has rank 1
[computed, sl3–sl5 ω1, sl4 ω2]. **7.3** The only obstructed direction found is `z_1 − z_2` (2.6),
with obstruction the hyperplane class.

## 8. The uniform theorem

For `g` simply laced, `λ` minuscule, unit parameters:

| clause | status | smallest refuting computation |
|---|---|---|
| (a) `L` is free of rank `deg(G/P_λ)`, with a resolution of length `2N` over every `S` | [Lean] | – |
| (b) `Ext(L,L)` free, ranks of `H*(G/P_λ)`, on the diagonal | [proof] 1.1 | – |
| (c) `RHom(L,L)` formal | [proof] 1.3 | – |
| (d) `E_Z ≅ H*(G/P_λ;Z)` | [Lean] sl_n ω1; [computed] 5 cases modulo a large prime, `x^N` in 2 more; else [conjecture] | full ring of sl6 ω3; E6: `x^16 ≠ ±78` |
| (e) `x` central and nonzero | [proof] 2.6 | – |
| (f) (P) over `C` | [known] 4.1 | – |
| (g) duality, (L), `pd = 2N`, char 0 | [sketch] 4.2, then [proof] 4.3 | a kind with `m_b(h) ≠ m_b'(2N−h)`; none in ten cases |
| (h) number of summands | [proof] from (f),(g); [computed] | a wrong sign; none in ten cases |
| (i) `A` Koszul | open | the simples of sl3 ω1 |

## 9. What to do next

**(i) Lean, with the library as it is.**
1. 1.1 for all minuscule `λ`: `leftChainComplex_d_comp_eq_zero`, `extMk_bijective_of_isMinuscule`
   and the count of vertices. Replaces every case-by-case Ext computation.
2. 2.1: `E ≅ S[x]/(x^{N+1})`. Done on 2026-12-29 (`KLRW/SlOmega1/ExtRing.lean`).
3. Inputs (i), (ii) of 4.2, then duality; it gives `pd L = 2N` over every nonzero ring.
4. 1.3, once `AInfinity/` has minimal models (I found none there by a text search).

**(ii) Small computations.**
1. The full ring for sl6 ω3 and D5 ω5 (products of all classes), by lifting row by row as in
   `xpower.py`.
2. E6: `x^16 = ±78`, with `xpower.py DUMP` on any correct minimal complex (kinds, degrees, scalars
   of the components); the program needs a version with less memory for 2.7 million summands. It is
   a strong end-to-end check of the E6 generator, together with the 27 multiplicities of the cover.
3. The coefficient in 2.8 at the cup vertices for sl4 ω2, with `z_1 ≠ z_2`.
4. Rank of degree-1 maps and wholeness of the cup state for sl8 ω4.
5. A linear resolution of all simples for sl3 ω1 (Koszulity of `A`).

**(iii) Open questions.** The identification missing in 2.5(b). A proof of commutativity of `E`
inside the algebra. A formula for the bad primes. Whether rank ≤ 1 in 5.2 has a reason. The rings
`End_E(M_b)` and whether the `M_b` are intersection cohomologies of subvarieties of `G/P_λ` as
modules over `H*(G/P_λ)`.

## 10. Tests run

All in `tests/`, through `light.sh`. `minus.py` (log `minus.log`): 1.1, 2.8 (chains), 4.2 step 1.
`extring.py DUMMY DUMP [max degree]` (logs `sl4, d4, sl5w2, d5w1, sl6w2, sl6w3`): 2.3; it ran out of
memory for D5 ω5. `ringiso.py`: integral comparison. `xpower.py DUMP` (logs `xp_*.log`): `x^N`.
`quadlib.py` is a copy of the reader in `gendesign/quad.py`. The input complexes come from that
agent's program and were not recomputed here. Not tested: 2.6 (the class `x` of the tests is the
generator of `Ext^2`, not computed from the deformation), 4.2 (i), (ii).
