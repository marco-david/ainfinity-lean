"""The complex of a certificate at a state, and witnesses of its exactness: contracting homotopies
and comparisons with the Koszul complex of the dots.  Used by `scripts/klrw_homotopy.py`, whose
docstring has the method and the conventions.  Standard library only."""
import itertools
import os
import random
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_certificate_to_lean as c2l  # noqa: E402
import klrw_reference_check as ref  # noqa: E402
from klrw_linalg import (  # noqa: E402
    IntSolver, RatSolver, annihilator, exact, torsion_primes)
from klrw_words import (  # noqa: E402
    FastWords, conormal_word, cross_state, mono_add, monomials, state_str, unit)


# ---------------------------------------------------------------------------------------------
# Elements and the conormal basis
# ---------------------------------------------------------------------------------------------

def conormal_elt(y, w, e=()):
    """The Python (time-order) element `y^e psi_w` from `y`."""
    return {(y, conormal_word(w, e)): Fraction(1)}


def normal_terms(nf, n, rational=False):
    """Split a normalized Python element into terms `(monomial, crossing word, coeff)`: the
    coefficients are ints, and over Q (`rational`) Fractions where they are not integers."""
    out = []
    for (_, ops), c in nf.items():
        if not rational and c.denominator != 1:
            raise ValueError('non-integer coefficient %s' % c)
        e = [0] * n
        j = 0
        while j < len(ops) and ops[j][0] == 'd':
            e[ops[j][1]] += 1
            j += 1
        assert all(op[0] == 'c' for op in ops[j:]), 'not a normal form'
        out.append((tuple(e), tuple(op[1] for op in ops[j:]), exact(c) if rational else int(c)))
    return out


def leading_term(terms, length):
    """The crossing word of the leading term (the most crossings) of a normal form given as
    `terms`: there must be one such term, without dots, with coefficient 1, and with `length`
    crossings."""
    top = max(len(u) for _, u, _ in terms)
    lead = [t for t in terms if len(t[1]) == top]
    assert len(lead) == 1 and top == length, ('leading term', length, lead)
    e, u, c = lead[0]
    assert c == 1 and not any(e), ('leading term', length, lead)
    return u


def eliminate(terms, table):
    """Triangular elimination: the combination `[(entry, monomial, coeff)]` that is equal to the
    element `terms` (as from `normal_terms`), of the elements of `table`, which maps the leading
    word (`leading_term`) of the normal form of an element to `(entry, normal form)`.  The other
    terms of a normal form have fewer crossings, so the terms are treated by the number of
    crossings, and every pair (entry, monomial) occurs once.  A word that is not in `table` is a
    `KeyError`."""
    levels = defaultdict(lambda: defaultdict(int))
    for e, u, c in terms:
        levels[len(u)][(e, u)] += c
    out = []
    while levels:
        top = max(levels)
        for (e, u), c in levels.pop(top).items():
            if not c:
                continue
            entry, nf = table[u]
            out.append((entry, e, c))
            for e2, u2, c2 in nf:
                if len(u2) < top:
                    levels[len(u2)][(mono_add(e, e2), u2)] -= c * c2
    return out


class Conormal:
    """Normalization into the conormal basis for morphisms from a fixed state `y`."""

    def __init__(self, alg, words, y, rational=False):
        self.A, self.words, self.y, self.n = alg, words, y, len(y)
        self.rational = rational
        self.tables = {}

    def table(self, x):
        """For the target state `x`: leading normal-form word -> (conormal word, its normal
        form as terms)."""
        if x not in self.tables:
            tab = {}
            for v in self.words.basis(x, self.y):
                terms = normal_terms(self.A.normalize(conormal_elt(self.y, v)), self.n,
                                     self.rational)
                u0 = leading_term(terms, len(v))
                assert u0 not in tab, 'two conormal words with the same leading term'
                tab[u0] = (v, terms)
            self.tables[x] = tab
        return self.tables[x]

    def convert(self, x, nf):
        """Expansion `{(word, monomial): coeff}` in the conormal basis of the normalized Python
        element `nf` from `y` to `x`."""
        terms = normal_terms(nf, self.n, self.rational)
        return {(v, e): c for v, e, c in eliminate(terms, self.table(x))}

    def element(self, x, expansion):
        """The Python element of a conormal expansion (for validation)."""
        out = defaultdict(Fraction)
        for (v, e), c in expansion.items():
            for k, c2 in conormal_elt(self.y, v, e).items():
                out[k] += c * c2
        return dict(out)


# ---------------------------------------------------------------------------------------------
# The certificate
# ---------------------------------------------------------------------------------------------

class Degrees:
    """The `q`-degrees of the generators, for a class with the reference algebra `A`."""

    def cross_degree(self, st, k):
        """The `q`-degree of the crossing of the strands `k`, `k + 1` of the state `st`."""
        a, b = st[k], st[k + 1]
        if a[0] == 'b' and b[0] == 'b':
            return -2 if a == b else (1 if self.A.is_adj(a[1], b[1]) else 0)
        if a[0] == 'r' and b[0] == 'r':
            return 0
        red, black = (a, b) if a[0] == 'r' else (b, a)
        return self.A.red[red[1]].get(black[1], 0)

    def word_degree(self, y, w):
        """`q`-degree of the crossings `w` read in time order from `y`."""
        deg, st = 0, y
        for k in w:
            deg += self.cross_degree(st, k)
            st = cross_state(st, k)
        return deg

    def ops_degree(self, st, ops):
        """`q`-degree of a time-order word `ops` from the state `st`."""
        deg = 0
        for kind, k in ops:
            if kind == 'd':
                deg += 2
            else:
                deg += self.cross_degree(st, k)
                st = cross_state(st, k)
        return deg


class Certificate(Degrees):
    """Summands (in the order of the JSON = Lean `cert.summands`) and components.  `rational`
    (all linear algebra over Q instead of Z, `RatSolver` instead of `IntSolver`): None to decide
    from the data, rational iff some coefficient of the differential or of the idempotents is
    not an integer."""

    def __init__(self, path, rational=None):
        data = ref.read_json(path)
        self.A, summ, comp = ref.load(path, params_one=True)
        if rational is None:
            elts = [r['g'] for r in summ.values()] + list(comp.values())
            rational = any(Fraction(c).denominator != 1 for x in elts for c in x.values())
        self.rational = rational
        self.Solver = RatSolver if rational else IntSolver
        index = {s['id']: i for i, s in enumerate(data['summands'])}
        self.states, self.hdeg, self.offset, self.idem = [], [], [], []
        for s in data['summands']:
            r = summ[s['id']]
            self.states.append(r['state'])
            self.hdeg.append(r['h'])
            self.offset.append(c2l.summand_offset(s, list(r['state'])))
            self.idem.append(r['g'])
        self.out = defaultdict(list)
        for (a, b), x in comp.items():
            self.out[index[a]].append((index[b], x))
        self.size = len(self.states)
        self.num_vertices = len(self.A.r)       # of the Dynkin diagram
        self.check_terms()
        self.words = FastWords(len(self.states[0]))

    def check_terms(self):
        """Stop if a term of the data does not go from the state of its source to the state of
        its target: products leave out such terms without a message."""
        for a in range(self.size):
            for b, x in [(a, self.idem[a])] + self.out.get(a, []):
                if any(src != self.states[a] or self.A.end(src, ops) != self.states[b]
                       for src, ops in x):
                    raise SystemExit('a term of the component %d -> %d does not go from [%s] to '
                                     '[%s]' % (a, b, state_str(self.states[a]),
                                               state_str(self.states[b])))


# ---------------------------------------------------------------------------------------------
# The complex at a state
# ---------------------------------------------------------------------------------------------

def add_into(acc, x, c=1, shift=None, tag=None):
    """acc += c * x, where keys of x are (word, monomial) (with `tag` the summand) or
    (summand, word, monomial); monomials shifted by `shift`."""
    for k, v in x.items():
        if tag is not None:
            k = (tag,) + k
        if shift is not None:
            k = (k[0], k[1], mono_add(k[2], shift))
        nv = acc.get(k, 0) + c * v
        if nv:
            acc[k] = nv
        else:
            acc.pop(k, None)
    return acc


class DotComplex:
    """A complex of graded free modules over the polynomial ring R of the dots at a state, with
    an idempotent endomorphism `G`: the basis elements `(a, v)` (`basis`), the R-linear maps
    `D` and `G` given by their values on the basis, families `{(a, v, monomial): coefficient}`,
    and the homological and internal degrees `hd(b)` and `deg0(b)` of the basis elements.
    `D` and `G` preserve the internal degree, in which a dot has degree 2."""

    by_degree = None
    dotless = None
    Solver = IntSolver

    def apply(self, M, x):
        """Apply the map with values `M` on the basis (D or G, or h), commuting with dots."""
        acc = {}
        for (a, v, e), c in x.items():
            add_into(acc, M[(a, v)], c, shift=e)
        return acc

    def dot_free(self, M):
        """The part without dots of a map given on the basis."""
        zero = (0,) * self.n
        return {k: {t: c for t, c in x.items() if t[2] == zero} for k, x in M.items()}

    def groups(self):
        """The basis elements by homological and internal degree (cached)."""
        if self.by_degree is None:
            self.by_degree = defaultdict(list)
            for b in self.basis:
                self.by_degree[(self.hd(b), self.deg0(b))].append(b)
        return self.by_degree

    def slice0(self, hd, deg):
        """Unknowns and solver for the part `D0` of `D` without dots, on the basis elements of
        homological degree `hd` and internal degree `deg`."""
        key = (hd, deg)
        if key not in self.slices0:
            zero = (0,) * self.n
            unk = [b + (zero,) for b in self.groups().get(key, [])]
            self.slices0[key] = (unk, self.Solver([self.D0[(a, v)] for a, v, _ in unk]))
        return self.slices0[key]

    def contraction0(self):
        """The complex modulo the dots, contracted onto its homology (cached).

        Modulo the dots, the complex is a complex of free abelian groups of finite rank, with
        the part `D0` of `D` without dots.  Returns `(h0, gens, p0, None)`: cycles `gens`
        (triples of hdeg, internal degree and the cycle) whose classes are a basis of the
        homology of the image of `G0`, and on the basis the maps `p0` (to combinations
        `{index of a generator: coefficient}`) and `h0` with

            D0 h0 + h0 D0 + g0 p0 = G0,        p0 D0 = 0,

        where `g0` sends the generators to their cycles.  By induction on hdeg: for a basis
        element `b`, the element `G0 b - h0 D0 b` is a cycle, and these cycles span the homology
        of the image of `G0`.  The systems have no dots: their unknowns are the basis elements
        of one homological and one internal degree.  If the homology has torsion, returns
        `(h0, gens, p0, failure dict)`."""
        if self.dotless is not None:
            return self.dotless
        self.D0, self.G0, self.slices0 = self.dot_free(self.D), self.dot_free(self.G), {}
        h0, p0, gens, fail = {}, {}, [], None
        by = self.groups()
        for hd, deg in sorted(by):
            elts = by[(hd, deg)]
            unk, solver = self.slice0(hd + 1, deg)
            rhs = [add_into(dict(self.G0[b]), self.apply(h0, self.D0[b]), -1) for b in elts]
            sols = [solver.solve(r) for r in rhs]
            for b in elts:
                p0[b] = {}
            if any(sol is None for sol in sols):
                first = len(gens)
                cycles, coords = self._split_homology(elts, [self.D0[u[:2]] for u in unk], rhs)
                gens += [(hd, deg, cyc) for cyc in cycles]
                for i, b in enumerate(elts):
                    for k, c in coords[i].items():
                        p0[b][first + k] = c
                        add_into(rhs[i], cycles[k], -c)
                    sols[i] = solver.solve(rhs[i])
                    if sols[i] is None and fail is None:
                        fail = dict(system='homology modulo dots (torsion)', hdeg=hd,
                                    degree=deg, summand=b[0], word=list(b[1]))
                if fail is not None:
                    break
            for b, sol in zip(elts, sols):
                h0[b] = self.apply(self.G0, {unk[j]: c for j, c in sol.items()})
        self.dotless = (h0, gens, p0, fail)
        return self.dotless

    def _split_homology(self, elts, bounds, rhs):
        """The cycles `rhs` on the basis elements `elts` modulo the span of the boundaries
        `bounds`: `(cycles, coords)` with cycles whose classes are a basis of the span of the
        classes of `rhs` modulo torsion, and for each element of `rhs` its coordinates
        `{index in cycles: coefficient}`."""
        zero = (0,) * self.n
        funcs = annihilator(bounds, [b + (zero,) for b in elts], self.Solver)

        def quot(x):
            vals = [sum(c * x.get(r, 0) for r, c in f.items()) for f in funcs]
            return {i: c for i, c in enumerate(vals) if c}

        classes = [quot(r) for r in rhs]
        lattice = self.Solver(classes)
        cycles, index = [], {}
        for _, j in lattice.pivots:
            index[j], cyc = len(cycles), {}
            for i, u in lattice.U[j].items():
                add_into(cyc, rhs[i], u)
            cycles.append(cyc)
        coords = [lattice.coords(x) for x in classes]
        return cycles, [{index[j]: y[j] for j in index if y.get(j)} for y in coords]

    def perturb(self, h0, gens, p0):
        """The perturbation lemma, from the complex modulo the dots to the complex itself, if
        `G` is the identity (as for `ImageComplex`).

        Extend the data `(g0, p0, h0)` of `contraction0` R-linearly, so that
        `D0 h0 + h0 D0 + g0 p0 = 1`, `D0 g0 = 0` and `p0 D0 = 0`, and write `D = D0 + delta`.
        With `A = sum_k (-delta h0)^k delta` (a finite sum on every element, since `delta h0`
        preserves the internal degree and raises the number of dots) put

            h = h0 - h0 A h0,    g = g0 - h0 A g0,    p = p0 - p0 A h0,    d = p0 A g0.

        Then `d d = 0`, `D g = g d`, `p D = d p` and `D h + h D + g p = 1`; no side conditions
        on `(g0, p0, h0)` are needed for this.  Returns `(h, g, p, d)`: `h` and `p` on the
        basis, `g` and `d` on the generators, where combinations of generators with dots are
        dicts `{(index, monomial): coefficient}`."""
        zero = (0,) * self.n
        delta = {b: {t: c for t, c in x.items() if any(t[2])} for b, x in self.D.items()}

        def series(x):
            t, acc, steps = self.apply(delta, x), {}, 0
            while t:
                add_into(acc, t)
                t = {k: -c for k, c in self.apply(delta, self.apply(h0, t)).items()}
                steps += 1
                assert steps < 1000, 'the perturbation series does not stop'
            return acc

        def proj(x, acc):
            for (a, v, e), c in x.items():
                for i, ci in p0[(a, v)].items():
                    nv = acc.get((i, e), 0) + c * ci
                    if nv:
                        acc[(i, e)] = nv
                    else:
                        acc.pop((i, e), None)
            return acc

        h, p, g, d = {}, {}, [], []
        for b in self.basis:
            y = {k: -c for k, c in series(h0[b]).items()}
            h[b] = add_into(dict(h0[b]), self.apply(h0, y))
            p[b] = proj(y, {(i, zero): c for i, c in p0[b].items()})
        for _, _, cyc in gens:
            y = series(cyc)
            g.append(add_into(dict(cyc), self.apply(h0, y), -1))
            d.append(proj(y, {}))
        return h, g, p, d


class ImageComplex(DotComplex):
    """The image of the idempotent `G` of a complex `sc`, with a basis.

    The image of `G` is a graded direct summand, so it is free, and by Nakayama's lemma a basis
    of it is given by lifts of a basis of the image modulo the dots.  That one is a lattice in a
    free abelian group of finite rank, spanned by the vectors `G0 b`.  The basis elements are
    `(i, ())`; `lift` gives them as elements of `sc`, `coords` the coordinates of an element of
    the image, and `D` is the differential in this basis.  Here `G` is the identity."""

    def __init__(self, sc):
        self.sc, self.n, self.Solver = sc, sc.n, sc.Solver
        zero = (0,) * sc.n
        G0 = sc.dot_free(sc.G)
        self.lift, self.degrees, self.lattices = {}, [], {}
        for key, elts in sorted(sc.groups().items()):
            lattice = self.Solver([G0[b] for b in elts])
            index = {}
            for _, j in lattice.pivots:
                index[j] = len(self.degrees)
                x = {elts[k] + (zero,): u for k, u in lattice.U[j].items()}
                self.lift[(index[j], ())] = sc.apply(sc.G, x)
                self.degrees.append(key)
            self.lattices[key] = (lattice, index)
        self.basis = sorted(self.lift)
        self.D = {b: self.coords(sc.apply(sc.D, self.lift[b])) for b in self.basis}
        self.G = {b: {b + (zero,): 1} for b in self.basis}

    def hd(self, b):
        return self.degrees[b[0]][0]

    def deg0(self, b):
        return self.degrees[b[0]][1]

    def coords(self, z):
        """The coordinates of an element `z` of the image of `G`: the terms of `z` with the
        fewest dots are combinations of the basis modulo the dots; subtract the lifts and go
        on with more dots."""
        zero = (0,) * self.n
        z, out = dict(z), {}
        while z:
            k = min(sum(e) for _, _, e in z)
            parts = defaultdict(dict)
            for (a, v, e), c in z.items():
                if sum(e) == k:
                    parts[(self.sc.hd((a, v)), self.sc.deg0((a, v)), e)][(a, v, zero)] = c
            for (hd, deg, e), vec in sorted(parts.items()):
                lattice, index = self.lattices[(hd, deg)]
                y = lattice.coords(vec)
                assert y is not None, 'not in the image of the idempotents'
                for j, t in y.items():
                    out[(index[j], (), e)] = t
                    add_into(z, self.lift[(index[j], ())], -t, shift=e)
        return out

    def embed(self, x):
        """An element given by its coordinates, as an element of `sc`."""
        return self.sc.apply(self.lift, x)


class StateComplex(DotComplex):
    """The complex of morphisms from the state `y` into the certificate, in the conormal basis."""

    def __init__(self, cert, y):
        self.cert, self.y, self.n, self.Solver = cert, y, len(y), cert.Solver
        self.black = [p for p, d in enumerate(y) if d[0] == 'b']
        self.conv = Conormal(cert.A, cert.words, y, cert.rational)
        self.basis = [(a, v) for a in range(cert.size)
                      for v in cert.words.basis(cert.states[a], y)]
        self.D, self.G = {}, {}
        for a, v in self.basis:
            self.D[(a, v)] = self._compose(a, v, cert.out[a])
            self.G[(a, v)] = self._compose(a, v, [(a, cert.idem[a])])
        self.slices = {}

    def hd(self, b):
        return self.cert.hdeg[b[0]]

    def deg0(self, b):
        return self.degree(b[0], b[1], (0,) * self.n)

    def _compose(self, a, v, targets):
        """The family `psi_v ; x` over the targets `(b, x)`, in the conormal basis."""
        acc = {}
        src = conormal_elt(self.y, v)
        for b, x in targets:
            prod = self.cert.A.mul(src, x)
            exp = self.conv.convert(self.cert.states[b], self.cert.A.normalize(prod))
            add_into(acc, exp, tag=b)
        return acc

    def degree(self, a, v, e):
        """Internal degree `qdeg + offset + hdeg`."""
        return (2 * sum(e) + self.cert.word_degree(self.y, v) + self.cert.offset[a]
                + self.cert.hdeg[a])

    def unknowns(self, hd, deg):
        """The basis of the slice of homological degree `hd` and internal degree `deg`."""
        out = []
        for a, v in self.basis:
            if self.cert.hdeg[a] != hd:
                continue
            k = deg - self.degree(a, v, (0,) * self.n)
            if k >= 0 and k % 2 == 0:
                out += [(a, v, e) for e in monomials(self.black, self.n, k // 2)]
        return out

    def slice(self, hd, deg):
        """Unknowns and solver for `D` on the slice (hd, deg)."""
        key = (hd, deg)
        if key not in self.slices:
            unk = self.unknowns(hd, deg)
            cols = [self.apply(self.D, {u: 1}) for u in unk]
            self.slices[key] = (unk, self.Solver(cols), cols)
        return self.slices[key]

    def check_degrees(self):
        """`D` and `G` preserve the internal degree (every solve relies on it)."""
        for name, M in (('D', self.D), ('G', self.G)):
            for (a, v), x in M.items():
                d = self.degree(a, v, (0,) * self.n)
                if any(self.degree(b, w, e) != d for b, w, e in x):
                    raise SystemExit('%s does not preserve the internal degree, at the summand '
                                     '%d and the word %s' % (name, a, list(v)))

    def homotopy(self, defect=None):
        """Build h by induction on hdeg, with `D h + h D + defect = G` on the basis (`defect`
        maps a dotless basis element to a family; None for a contracting homotopy).  Returns
        (h, None) or (partial h, failure dict)."""
        h = {}
        zero = (0,) * self.n
        for hd in sorted(set(self.cert.hdeg)):
            for a, v in self.basis:
                if self.cert.hdeg[a] != hd:
                    continue
                rhs = add_into(self.apply(self.G, {(a, v, zero): 1}),
                               self.apply(h, self.D[(a, v)]), -1)
                if defect is not None:
                    add_into(rhs, defect(a, v), -1)
                unk, solver, _ = self.slice(hd + 1, self.degree(a, v, zero))
                sol = solver.solve(rhs)
                if sol is None:
                    return h, dict(system='homotopy', hdeg=hd, summand=a, word=list(v),
                                   rational=solver.only_rational(rhs))
                x = {unk[j]: c for j, c in sol.items()}
                h[(a, v)] = self.apply(self.G, x)
        return h, None

    def homotopy_series(self):
        """A contracting homotopy by perturbation from the complex modulo the dots.

        The complex is free over the polynomial ring R of the dots at `y`, and `D`, `G` are
        R-linear and preserve the internal degree.  If the complex is contractible, so is the
        complex modulo the dots, and a contraction `h0` of that one is found by small integer
        solves (`contraction0`).  Extend `h0` R-linearly and put `H = G h0 G`.  Then
        `D H + H D = G + N` with `N = G N G` divisible by dots, and `N` commutes with `D`.  As
        `N` preserves the internal degree and raises the number of dots, `psi = sum_k (-N)^k G`
        is a finite sum, and `h = H psi` satisfies
        `D h + h D = (D H + H D) psi = (G + N) psi = G`.

        Returns (h, None), or (None, failure dict) if the complex modulo the dots is not
        contractible."""
        h0, gens, _, fail = self.contraction0()
        if fail is None and gens:
            fail = dict(system='homotopy modulo dots', hdeg=gens[0][0], degree=gens[0][1],
                        homology_rank=len(gens))
        if fail is not None:
            return None, fail
        H = {b: self.apply(self.G, self.apply(h0, self.G[b])) for b in self.basis}
        N = {}
        for b in self.basis:
            x = add_into(self.apply(self.D, H[b]), self.apply(H, self.D[b]))
            N[b] = add_into(x, self.G[b], -1)
            assert all(any(e) for _, _, e in N[b]), 'N is not divisible by dots'
        h = {}
        for b in self.basis:
            t, psi, steps = dict(self.G[b]), {}, 0
            while t:
                add_into(psi, t)
                t = {k: -c for k, c in self.apply(N, t).items()}
                steps += 1
                assert steps < 1000, 'the perturbation series does not stop'
            h[b] = self.apply(H, psi)
        return h, None

    def verify_homotopy(self, h):
        """`D h + h D = G` on the basis."""
        for b in self.basis:
            lhs = add_into(self.apply(self.D, h[b]), self.apply(h, self.D[b]))
            assert lhs == self.G[b], ('homotopy', b)

    def homology_ranks(self, hd, degs):
        """For each internal degree with nonzero homology in `hdeg = hd`: (rank over Z of the
        homology of the complex `G C`, the primes at which it has torsion), on the slices
        `degs`.  The homology is `(ker D ∩ im G) / im D`, of rank
        `rank G - rank D_out - rank D_in` (as `D = D G = G D`)."""
        out = {}
        for d in degs:
            unk = self.unknowns(hd, d)
            if not unk:
                continue
            rank_g = self.Solver([self.apply(self.G, {u: 1}) for u in unk]).rank
            _, s_out, _ = self.slice(hd, d)
            _, s_in, cols_in = self.slice(hd + 1, d)
            rank = rank_g - s_out.rank - s_in.rank
            tors = torsion_primes(s_in, cols_in)
            if rank or tors:
                out[d] = (rank, tors)
        return out


# ---------------------------------------------------------------------------------------------
# Comparison with the Koszul complex of the dots (KLRW/Certificate/Koszul.lean)
# ---------------------------------------------------------------------------------------------

def koszul_sign(i, rest):
    """`koszulSign i rest`: -1 to the number of elements of `rest` below `i`."""
    return -1 if sum(1 for j in rest if j < i) % 2 else 1


def koszul_add(acc, x, c=1, shift=None):
    """acc += c * x for Koszul elements `{(J, monomial): coeff}`, monomials shifted by
    `shift`."""
    for (J, m), v in x.items():
        k = (J, mono_add(m, shift) if shift is not None else m)
        nv = acc.get(k, 0) + c * v
        if nv:
            acc[k] = nv
        else:
            acc.pop(k, None)
    return acc


def koszul_d(x, n):
    """`RawKoszulVec.applyD`: d(f e_J) = sum_{i in J} sign(i, J - i) y_i f e_{J - i}."""
    acc = {}
    for (J, m), c in x.items():
        for i in J:
            rest = tuple(j for j in J if j != i)
            koszul_add(acc, {(rest, m): koszul_sign(i, rest) * c}, shift=unit(n, i))
    return acc


class KoszulComparison:
    """The maps g : K -> Q (`lift`), p : Q -> K (`proj`) and h : Q -> Q with D h + h D + g p = G,
    at a state whose complex has homology Z in hdeg 0 and internal degree 0."""

    def __init__(self, sc):
        self.sc, self.n, self.B = sc, sc.n, sc.black
        self.zero = (0,) * sc.n
        self.subsets = [J for k in range(len(self.B) + 1)
                        for J in itertools.combinations(self.B, k)]
        self.kslices = {}

    def lift_rhs(self, g, J):
        """sum_{i in J} sign(i, J - i) y_i . g(e_{J - i})."""
        acc = {}
        for i in J:
            rest = tuple(j for j in J if j != i)
            add_into(acc, g[rest], koszul_sign(i, rest), shift=unit(self.n, i))
        return acc

    def apply_lift(self, g, x):
        acc = {}
        for (J, m), c in x.items():
            add_into(acc, g[J], c, shift=m)
        return acc

    def apply_proj(self, p, x):
        acc = {}
        for (b, w, e), c in x.items():
            koszul_add(acc, p[(b, w)], c, shift=e)
        return acc

    def generator(self):
        """A generator x0 of the homology in hdeg 0, internal degree 0, inside G Q, with the
        solver for `G b = c x0 + D u`; or (None, failure)."""
        sc = self.sc
        unk, _, _ = sc.slice(0, 0)
        _, s_in, cols_in = sc.slice(1, 0)
        for u in unk:
            x0 = sc.apply(sc.G, {u: 1})
            if not x0 or s_in.solve(x0, rational=True) is not None:
                continue
            aug = sc.Solver([x0] + cols_in)
            if all(aug.solve(sc.apply(sc.G, {w: 1})) is not None for w in unk):
                return x0, aug
        return None, dict(system='generator', hdeg=0, degree=0)

    def build_lift(self, x0):
        """`(g, None)` with the chain map `g` that sends the unit to `x0`, by solves on the
        slices of `D`; or `(partial g, failure)`."""
        sc = self.sc
        g = {(): x0}
        for J in self.subsets[1:]:
            k = len(J)
            rhs = self.lift_rhs(g, J)
            unk, solver, _ = sc.slice(k, 2 * k)
            sol = solver.solve(rhs)
            if sol is None:
                return g, dict(system='lift', J=list(J),
                               rational=solver.only_rational(rhs))
            g[J] = sc.apply(sc.G, {unk[j]: c for j, c in sol.items()})
        return g, None

    def kslice(self, k, deg):
        """Unknowns `(J, monomial)` of K in homological degree k, internal degree deg, and the
        solver for the Koszul differential on them."""
        key = (k, deg)
        if key not in self.kslices:
            unk = []
            if deg - 2 * k >= 0 and (deg - 2 * k) % 2 == 0:
                unk = [(J, m) for J in self.subsets if len(J) == k
                       for m in monomials(self.B, self.n, (deg - 2 * k) // 2)]
            self.kslices[key] = (unk, self.sc.Solver([koszul_d({u: 1}, self.n) for u in unk]))
        return self.kslices[key]

    def build_proj(self, x0, aug):
        """`(p, None)` with the chain map `p` for the generator `x0` and the solver `aug` of
        `generator`, by solves on the slices of K; or `(partial p, failure)`."""
        sc = self.sc
        p = {}
        for hd in sorted(set(sc.cert.hdeg)):
            for a, v in sc.basis:
                if sc.cert.hdeg[a] != hd:
                    continue
                d = sc.degree(a, v, self.zero)
                if hd == 0:
                    p[(a, v)] = {}
                    if d == 0:
                        sol = aug.solve(sc.apply(sc.G, {(a, v, self.zero): 1}))
                        if sol is None:
                            return p, dict(system='proj', hdeg=0, summand=a, word=list(v))
                        if sol.get(0):
                            p[(a, v)] = {((), self.zero): sol[0]}
                    continue
                rhs = self.apply_proj(p, sc.D[(a, v)])
                unk, solver = self.kslice(hd, d)
                sol = solver.solve(rhs)
                if sol is None:
                    return p, dict(system='proj', hdeg=hd, summand=a, word=list(v),
                                   rational=solver.only_rational(rhs))
                p[(a, v)] = {unk[j]: c for j, c in sol.items()}
        return p, None

    def build_series(self):
        """(g, p, h, None) or (.., failure), by perturbation from the complex modulo the dots.

        Pass to the image of `G` with a basis (`ImageComplex`).  Modulo the dots the Koszul
        complex has no differential, so the homology of the image modulo the dots must be free
        of rank `binom(n, k)` in hdeg `k` and internal degree `2 k`.  The perturbation lemma
        (`DotComplex.perturb`) then gives maps `g1`, `p1`, `h1` between the image and the free
        module `L` on generators of that homology, with a differential `d1` on `L` that is
        linear in the dots.  A chain map `phi` from the Koszul complex to `(L, d1)` is found
        degree by degree, by integer solves in `binom(n, k)` unknowns; it has to be invertible.
        With the inclusion `i` of the image and the coordinates `c` of `G x`, the result is
        `g = i g1 phi`, `p = phi^{-1} p1 c` and `h = i h1 c`."""
        sc = self.sc
        img = ImageComplex(sc)
        h0, gens, p0, fail = img.contraction0()
        if fail is not None:
            return None, None, None, fail
        nb = len(self.B)
        byk = defaultdict(list)
        for i, (hd, deg, _) in enumerate(gens):
            if deg != 2 * hd or hd > nb:
                return None, None, None, dict(system='homology modulo dots', hdeg=hd, degree=deg)
            byk[hd].append(i)
        ranks = [len(byk[k]) for k in range(nb + 1)]
        subsets = [[J for J in self.subsets if len(J) == k] for k in range(nb + 1)]
        if ranks != [len(Js) for Js in subsets]:
            return None, None, None, dict(system='homology modulo dots', ranks=ranks)
        h1, g1, p1, d1 = img.perturb(h0, gens, p0)
        phi, inv, fail = self.koszul_basis_change(d1, byk, subsets)
        if fail is not None:
            return None, None, None, fail
        return self.assemble(img, h1, g1, p1, phi, inv) + (None,)

    def koszul_basis_change(self, d1, byk, subsets):
        """The chain map `phi` from the Koszul complex to `(L, d1)` and its inverse, for the
        generators `byk[k]` of `L` and the subsets `subsets[k]` in hdeg `k`: `(phi, inv, None)`,
        or `(None, None, failure)`."""
        phi = {(): {byk[0][0]: 1}}
        inv = {byk[0][0]: {(): 1}}
        for k in range(1, len(subsets)):
            solver = self.sc.Solver([d1[j] for j in byk[k]])
            for J in subsets[k]:
                rhs = defaultdict(int)
                for i in J:
                    rest = tuple(j for j in J if j != i)
                    for j, c in phi[rest].items():
                        rhs[(j, unit(self.n, i))] += koszul_sign(i, rest) * c
                sol = solver.solve(rhs)
                if sol is None:
                    return None, None, dict(system='chain map from the Koszul complex',
                                            J=list(J))
                phi[J] = {byk[k][t]: c for t, c in sol.items()}
            inverse = self.sc.Solver([phi[J] for J in subsets[k]])
            for j in byk[k]:
                sol = inverse.solve({j: 1})
                if sol is None:
                    return None, None, dict(system='chain map from the Koszul complex',
                                            hdeg=k, invertible=False)
                inv[j] = {subsets[k][t]: c for t, c in sol.items()}
        return phi, inv, None

    def assemble(self, img, h1, g1, p1, phi, inv):
        """The maps `(g, p, h)` of `build_series` from its parts."""
        sc = self.sc
        g, p, h = {}, {}, {}
        for J in self.subsets:
            x = {}
            for j, c in phi[J].items():
                add_into(x, g1[j], c)
            g[J] = img.embed(x)
        for b in sc.basis:
            x = img.coords(sc.G[b])
            h[b] = img.embed(img.apply(h1, x))
            p[b] = {}
            for (i, _, e), c in x.items():
                for (j, m), c2 in p1[(i, ())].items():
                    koszul_add(p[b], {(J, m): c3 for J, c3 in inv[j].items()}, c * c2, shift=e)
        return g, p, h

    def build(self, echelon=False):
        """(g, p, h, None) or (.., failure): by perturbation (`build_series`), or with `echelon`
        by echelon forms of the slices of `D`."""
        if not echelon:
            return self.build_series()
        x0, aug = self.generator()
        if x0 is None:
            return None, None, None, aug
        g, fail = self.build_lift(x0)
        if fail:
            return g, None, None, fail
        p, fail = self.build_proj(x0, aug)
        if fail:
            return g, p, None, fail
        h, fail = self.sc.homotopy(lambda a, v: self.apply_lift(g, p[(a, v)]))
        return g, p, h, fail

    def verify(self, g, p, h):
        """Recompute both sides of (1) g chain map, (2) p chain map in the right degrees,
        (3) D h + h D + g p = G, on the basis."""
        sc = self.sc
        for J in self.subsets:
            assert sc.apply(sc.D, g[J]) == self.lift_rhs(g, J), ('lift', J)
        for a, v in sc.basis:
            x = p[(a, v)]
            assert all(len(J) == sc.cert.hdeg[a] for J, _ in x), ('proj degree', a, v)
            assert koszul_d(x, self.n) == self.apply_proj(p, sc.D[(a, v)]), ('proj', a, v)
            lhs = add_into(add_into(sc.apply(sc.D, h[(a, v)]), sc.apply(h, sc.D[(a, v)])),
                           self.apply_lift(g, x))
            assert lhs == sc.G[(a, v)], ('homotopy', a, v)


def validate_conversion(sc, samples=20, seed=0):
    """Check on random elements that the conormal expansion has the same normal form, and that
    dots at `y` commute with conversion."""
    rnd = random.Random(seed)
    A = sc.cert.A
    for _ in range(samples):
        a, v = rnd.choice(sc.basis)
        b, x = rnd.choice(sc.cert.out[a] or [(a, sc.cert.idem[a])])
        e = tuple(rnd.randint(0, 2) if p in sc.black else 0 for p in range(sc.n))
        elt = A.mul(conormal_elt(sc.y, v, e), x)
        nf = A.normalize(elt)
        exp = sc.conv.convert(sc.cert.states[b], nf)
        back = A.normalize(sc.conv.element(sc.cert.states[b], exp))
        assert not ref.sub(back, nf), 'conversion does not round-trip'
        plain = sc.conv.convert(sc.cert.states[b], A.normalize(A.mul(conormal_elt(sc.y, v), x)))
        shifted = {(w, mono_add(f, e)): c for (w, f), c in plain.items()}
        assert shifted == exp, 'dots do not commute with the conversion'
