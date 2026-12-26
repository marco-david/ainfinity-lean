#!/usr/bin/env python3
"""The solver for a witness of exactness of a whole family of states (used by
`scripts/klrw_families.py`; a module without a command line).

Families.  A family is a composition of the positions into blocks with fixed contents
(multisets of strands; red strands included).  Its states are the states whose blocks have
these contents.  The parabolic subalgebra `B` (the diagrams that only cross strands inside a
block, with dots) acts on `M_X`, the sum of `e_Y A e_X` over the states `Y` of the family, by
composition at `Y` (an element of `e_Y A e_X` is a diagram from `Y` to `X`), and this commutes
with the differential, which composes at `X`.

Mackey basis.  Every bijection `pi : Y -> X` that preserves the labels and crosses no two red
strands factors uniquely as `u` (inside the blocks, `Y -> Y_S`) followed by a shuffle
`s_S : Y_S -> X`.  Here `S = (S_1, ..., S_r)`, the images of the blocks, is an ordered set
partition of the positions of `X` with the right contents, `Y_S` lists the strands of `S_j` in
their order in `X`, and `s_S` keeps the order inside each `S_j`.  Lengths add.  With the
reduced word `word(u) + word(s_S)` for every `pi`, the elements `y^e psi_u psi_s` (dots at `Y`,
the side of `B`) form a basis of `e_Y A e_X`, and the `y^e psi_u` one of `e_Y B e_(Y_S)`.  So
`M_X` is free over `B` with basis the `psi_(s_S)`: the generators, one row of a witness each.
The script does not assume this: `Family.table` checks for every pair of states that it uses
that the normal form of `psi_u psi_s` has one term of full length, with coefficient 1 and no
dots, and that these leading words are distinct.

Homotopy.  `h` is `B`-linear and determined by its values on the generators.  They are found by
induction on the homological degree: `D x = G g - h(D g)` in `e_(Y_S) P_(n+1)`, an integer
solve on one slice of the complex at the state `Y_S`, and `h(g) = G x`; here `h(D g)` comes
from the `B`-coordinates of `D g = sum beta_k g_k`, as `sum beta_k ; h(g_k)`.  The solve works
in the Mackey basis throughout (`FamilySolver.solve`): an element at a state is a combination
of `y^e psi_u ; g` with `g` a generator, the maps `D`, `G` and `h` are given by their values on
the generators, and applying them needs products of diagrams inside the blocks only
(`block_product`).  The normalizer of the whole algebra is used for the values of `D` and `G`
on the generators, once each.

The equation `D x = z` is solved by the number of dots (`FamilySolver.solve_by_dots`): the
complex at a state is free over the polynomial ring of the dots there, so it is enough to
solve modulo the dots, one number of dots after the other.  With `full_slices` it is solved
with all monomials in the dots among the unknowns instead, as a cross-check.

Validation.  `FamilySolver.validate` extends `h` to the basis of the complex at a state `Y` of
the family and checks `D H + H D = G` with `StateComplex` of `scripts/klrw_homotopy.py`, whose
`D` and `G` do not use the families.
"""
import itertools
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_homotopy as hm  # noqa: E402
import klrw_reference_check as ref  # noqa: E402


def bubble_word(targets):
    """A reduced time-order word of crossings that moves the strand at position p to
    targets[p] (bubble sort: every crossing removes one inversion)."""
    t, w = list(targets), []
    changed = True
    while changed:
        changed = False
        for k in range(len(t) - 1):
            if t[k] > t[k + 1]:
                t[k], t[k + 1] = t[k + 1], t[k]
                w.append(k)
                changed = True
    return tuple(w)


def inversions(t):
    """The number of inversions of a list of numbers."""
    return sum(1 for i in range(len(t)) for j in range(i + 1, len(t)) if t[i] > t[j])


def cross_ops(w):
    """The crossings of the word `w` as operations of the normalizer, in time order."""
    return tuple(('c', k) for k in w)


def dot_ops(e):
    """The dots of the monomial `e` as operations of the normalizer."""
    return tuple(('d', p) for p in hm.mono_dots(e)) if e else ()


def lab(d):
    """The name of a strand: `W` and the index of a red strand (from 0), or `V` and the colour of
    a black strand (from 1, as in the export)."""
    return ('W%d' % d[1]) if d[0] == 'r' else ('V%d' % d[1])


def state_name(y):
    """The names of the strands of a state (`lab`)."""
    return ' '.join(lab(d) for d in y)


def leading_table(labelled):
    """`{leading word: (label, terms)}` for triples `(label, length, terms)` of a label and the
    terms of the normal form of an element.  Asserts that each normal form has one term of full
    length, which is `length`, with coefficient 1 and no dots, and that these leading words
    differ."""
    tab = {}
    for label, length, terms in labelled:
        top = max(len(t[1]) for t in terms)
        lead = [t for t in terms if len(t[1]) == top]
        assert len(lead) == 1 and top == length, ('leading term', label, lead)
        e0, w0, c0 = lead[0]
        assert c0 == 1 and not any(e0), ('leading term', label, lead)
        assert w0 not in tab, 'two words with the same leading term'
        tab[w0] = (label, terms)
    return tab


def triangular_coords(tab, nf, n, rational):
    """Coordinates `{(label, e): c}` of the normalized element `nf` in the basis of the table
    `tab` (`leading_table`): it is the sum of `c * y^e` times the elements of the labels."""
    work = defaultdict(int)
    for e, w, c in hm.normal_terms(nf, n, rational):
        work[(e, w)] += c
    res = defaultdict(int)
    while True:
        live = [k for k, c in work.items() if c]
        if not live:
            break
        e, w = max(live, key=lambda k: len(k[1]))
        c = work[(e, w)]
        assert w in tab, 'the element is not a combination of the basis of the table'
        label, terms = tab[w]
        res[(label, e)] += c
        for e2, w2, c2 in terms:
            work[(hm.mono_add(e, e2), w2)] -= c * c2
    return {k: c for k, c in res.items() if c}


class Family:
    """Blocks of consecutive positions with fixed contents."""

    def __init__(self, cert, blocks):
        self.cert = cert
        self.blocks = [tuple(b) for b in blocks]
        self.sizes = [len(b) for b in blocks]
        self.contents = [tuple(sorted(b)) for b in blocks]
        self.starts = [sum(self.sizes[:j]) for j in range(len(blocks))]
        self.n = sum(self.sizes)
        self.gen_cache = {}
        self.tables = {}
        self.pair_cache = {}
        # words and monomials of the two caches, each stored once: the caches hold an entry
        # for every pair of a state of the family and a state of a summand, and they were
        # half of the memory of a solve (gigabytes at 10 strands)
        self.word_pool = {}
        self.block_tables = {}
        self.identity = tuple(tuple(range(s, s + m)) for s, m in zip(self.starts, self.sizes))

    def name(self):
        """The contents of the blocks, for messages."""
        return ' | '.join(' '.join(lab(d) for d in c) for c in self.contents)

    def block_of(self):
        """The number of the block of every position."""
        return [j for j, s in enumerate(self.sizes) for _ in range(s)]

    def member(self, y):
        """Whether the state `y` is in the family."""
        return all(tuple(sorted(y[s:s + m])) == c
                   for s, m, c in zip(self.starts, self.sizes, self.contents))

    def states(self, all_states):
        """The states of the family among `all_states`, in their order."""
        return [y for y in all_states if self.member(y)]

    def generators(self, x):
        """Ordered set partitions S of the positions of x with the contents of the blocks:
        list of (S, Y_S, shuffle word)."""
        if x in self.gen_cache:
            return self.gen_cache[x]
        out = []

        def rec(j, remaining, acc):
            if j == len(self.sizes):
                out.append(tuple(acc))
                return
            for chosen in itertools.combinations(remaining, self.sizes[j]):
                if tuple(sorted(x[p] for p in chosen)) == self.contents[j]:
                    rest = [p for p in remaining if p not in chosen]
                    rec(j + 1, rest, acc + [chosen])

        rec(0, list(range(len(x))), [])
        res = []
        for S in out:
            flat = [p for blk in S for p in blk]
            ys = tuple(x[p] for p in flat)
            # the normal word of the shuffle, as Lean's check expects it (`KLRW.normalWord`):
            # read from left to right it goes from Y_S to x
            w = hm.word_of_permutation(flat)[1]
            assert len(w) == inversions(flat), 'the normal word is reduced'
            if not self._crossable_time(ys, w):
                continue  # two reds would cross
            res.append((S, ys, w))
        self.gen_cache[x] = res
        return res

    @staticmethod
    def _crossable_time(src, w):
        st = src
        for k in w:
            if st[k][0] == 'r' and st[k + 1][0] == 'r':
                return False
            st = hm.cross_state(st, k)
        return True

    def pairs(self, y, x):
        """For Y in the family and a state X: the pairs `(S, u)` of a generator `S` of X and a
        word `u` inside the blocks from Y to the source of `S`.  The elements `psi_u psi_(s_S)`
        are the block basis of the morphisms from Y to X, without the dots."""
        key = (y, x)
        if key in self.pair_cache:
            return self.pair_cache[key]
        n = self.n
        gens = {S: (S, ys, w) for S, ys, w in self.generators(x)}
        blk = self.block_of()
        choices = [[q for q in range(n) if x[q] == y[p]] for p in range(n)]
        out = []
        for pi in itertools.product(*choices):
            if len(set(pi)) != n:
                continue
            S = tuple(tuple(sorted(pi[p] for p in range(n) if blk[p] == j))
                      for j in range(len(self.sizes)))
            if S not in gens:
                continue  # crossing reds
            S, ys, sw = gens[S]     # the stored `S`: the entries of the cache share it
            flat = [p for b in S for p in b]
            pos = {q: i for i, q in enumerate(flat)}
            tu = [pos[pi[p]] for p in range(n)]
            u = bubble_word(tu)
            u = self.word_pool.setdefault(u, u)
            assert all(blk[k] == blk[k + 1] for k in u), 'u leaves the blocks'
            assert len(u) + len(sw) == inversions(list(pi)), 'u s not reduced'
            assert self._crossable_time(y, u + sw)
            out.append((S, u, ys, sw))
        self.pair_cache[key] = out
        return out

    def table(self, y, x):
        """For Y in the family and a state X: `leading_table` of the elements `psi_u psi_(s_S)`
        from Y to X, with the labels `(S, u)`."""
        key = (y, x)
        if key not in self.tables:
            A, pool = self.cert.A, self.word_pool.setdefault

            def elements():
                for S, u, ys, sw in self.pairs(y, x):
                    ops = cross_ops(u) + cross_ops(sw)
                    assert A.end(y, ops) == x and A.end(y, cross_ops(u)) == ys
                    # the tables share their words and monomials
                    yield (S, u), len(u) + len(sw), [
                        (pool(e, e), pool(w, w), c) for e, w, c in self.normal_terms(y, ops)]

            self.tables[key] = leading_table(elements())
        return self.tables[key]

    def block_table(self, y, z):
        """For states Y and Z of the family: `leading_table` of the elements `psi_u` for the
        words `u` inside the blocks from Y to Z, with the labels `u`."""
        key = (y, z)
        if key not in self.block_tables:
            self.block_tables[key] = leading_table(
                (u, len(u), self.normal_terms(y, cross_ops(u)))
                for S, u, _, _ in self.pairs(y, z) if S == self.identity)
        return self.block_tables[key]

    def normal_terms(self, y, ops):
        """The terms of the normal form of the diagram `ops` from Y."""
        return hm.normal_terms(self.cert.A.normalize({(y, ops): Fraction(1)}), self.n,
                               self.cert.rational)

    def block_coords(self, y, z, nf):
        """Coordinates `{(u, e): c}` of a normalized element from Y to Z that is a combination
        of diagrams inside the blocks: the element is `sum c * y^e psi_u`."""
        return triangular_coords(self.block_table(y, z), nf, self.n, self.cert.rational)

    def coords(self, y, x, nf):
        """B-coordinates {(S, u, e): c} of a normalized element from Y to X: the element is
        sum c * y^e psi_u psi_{s_S}."""
        found = triangular_coords(self.table(y, x), nf, self.n, self.cert.rational)
        return {(S, u, e): c for ((S, u), e), c in found.items()}


def family_header(fam):
    """The sizes of the blocks of a family and one of its states (the red strands in their
    order inside each block), as a witness of the family names it."""
    y0 = [d for blk in fam.blocks for d in blk]
    for s0, m in zip(fam.starts, fam.sizes):
        reds = [p for p in range(s0, s0 + m) if y0[p][0] == 'r']
        for p, d in zip(reds, sorted(y0[p] for p in reds)):
            y0[p] = d
    assert [d for d in y0 if d[0] == 'r'] == sorted(d for d in y0 if d[0] == 'r')
    return fam.sizes, hm.strands_json(y0)


def from_strands(st):
    """A state of a stored witness (`-k - 1` for the red strand `k`, `k` for the black
    colour `k + 1`) as a state of the solver."""
    return tuple(('r', -x - 1) if x < 0 else ('b', x + 1) for x in st)


def stored_family(cert, w):
    """The family of a stored witness `w`, from its header (`family_header`)."""
    y0, blocks = from_strands(w['strands']), []
    for size in w['blocks']:
        blocks.append(y0[:size])
        y0 = y0[size:]
    return Family(cert, blocks)


class FamilySolver:
    """The `B`-linear homotopy of a family: `solve` fills `h` (generator -> value, in the
    basis of the complex at the state of the generator) and `boundary` (generator ->
    `B`-coordinates of its image under the differential)."""

    def __init__(self, cert, family, full_slices=False, progress=0):
        """With `full_slices` every equation `D x = rhs` is solved on a slice with all monomials
        in the dots among the unknowns (`block_slice`), not by `solve_by_dots`.  With `progress`
        a solve prints a line to stderr every `progress` generators."""
        # a copy of the family: its caches (gigabytes at 10 strands) go away with the solver
        family = Family(cert, family.blocks)
        self.cert, self.fam = cert, family
        self.full_slices, self.progress = full_slices, progress
        self.n = len(cert.states[0])
        self.h = {}
        self.boundary = {}          # gen -> B-coords of D g: {(b, S', u, e): c}
        self.prod_cache = {}
        self.gens = []
        for a in range(cert.size):
            for S, ys, w in family.generators(cert.states[a]):
                self.gens.append((a, S, ys, w))
        self.gen_info = {(a, S): (ys, w) for a, S, ys, w in self.gens}
        self.by_hdeg = defaultdict(list)
        for a in range(cert.size):
            self.by_hdeg[cert.hdeg[a]].append(a)
        self.hB = {}                # gen -> h(gen) in block coordinates at its state
        self.Gg = {}                # gen -> G gen in block coordinates at its state
        self.bprod = {}
        self.block_slices = {}
        self.dot_slices = {}
        self.max_slice = 0          # the largest number of unknowns of a system
        self.degrees = {}
        self.convs = {}

    def conv(self, y):
        """The conversion to the conormal basis at `y` (cached)."""
        if y not in self.convs:
            self.convs[y] = hm.Conormal(self.cert.A, self.cert.words, y, self.cert.rational)
        return self.convs[y]

    def product(self, y, e, u, gen):
        """y^e psi_u ; h(gen), in the conormal basis at y: {(b, v, e'): c}."""
        key = (y, e, u, gen)
        if key in self.prod_cache:
            return self.prod_cache[key]
        A, cert = self.cert.A, self.cert
        pre = dot_ops(e) + cross_ops(u)
        by_b = defaultdict(lambda: defaultdict(Fraction))
        for (b, v, e2), c in self.h[gen].items():
            by_b[b][(y, pre + dot_ops(e2) + cross_ops(v))] += c
        acc = {}
        for b, elt in by_b.items():
            exp = self.conv(y).convert(cert.states[b], A.normalize(dict(elt)))
            hm.add_into(acc, exp, tag=b)
        self.prod_cache[key] = acc
        return acc

    def apply_B(self, y, coords):
        """sum c * y^e psi_u ; h(b, S) for B-coordinates {(b, S, u, e): c}."""
        acc = {}
        for (b, S, u, e), c in coords.items():
            hm.add_into(acc, self.product(y, e, u, (b, S)), c)
        return acc

    # ---- the solve in block coordinates -----------------------------------------------------
    # An element at a state `y` of the family is `{(b, S, u, e): c}`: the sum of
    # `c * y^e psi_u ; g`, with `g = (b, S)` a generator and `u` a word inside the blocks from
    # `y` to the state of `g` (`Family.pairs`).  A `B`-linear map is given by its values on
    # the generators, and applying it needs products of diagrams inside the blocks only.

    def boundary_of(self, a, S):
        """The block coordinates of `D g` for the generator `g = (a, S)`, at its state."""
        key = (a, S)
        if key not in self.boundary:
            cert, A = self.cert, self.cert.A
            ys, sw = self.gen_info[key]
            psi = {(ys, cross_ops(sw)): Fraction(1)}
            bnd = defaultdict(int)
            for b, x in cert.out[a]:
                nf = A.normalize(A.mul(psi, x))
                for (S2, u, e), c in self.fam.coords(ys, cert.states[b], nf).items():
                    bnd[(b, S2, u, e)] += c
            self.boundary[key] = {k: c for k, c in bnd.items() if c}
        return self.boundary[key]

    def idem_of(self, a, S):
        """The block coordinates of `G g = g ; e_a` for the generator `g = (a, S)`."""
        key = (a, S)
        if key not in self.Gg:
            cert, A = self.cert, self.cert.A
            ys, sw = self.gen_info[key]
            nf = A.normalize(A.mul({(ys, cross_ops(sw)): Fraction(1)}, cert.idem[a]))
            self.Gg[key] = {(a, S2, u, e): c
                            for (S2, u, e), c in self.fam.coords(ys, cert.states[a], nf).items()}
        return self.Gg[key]

    def block_product(self, y, u, e2, u2):
        """`psi_u ; z^e2 psi_u2` for words inside the blocks, `u` from `y` to `z`, in the basis
        of the diagrams inside the blocks from `y`: `{(word, monomial): c}`."""
        if not u:
            return {(u2, e2): 1}
        if not u2 and not any(e2):
            return {(u, e2): 1}
        key = (y, u, e2, u2)
        if key not in self.bprod:
            A = self.cert.A
            ops = cross_ops(u) + dot_ops(e2) + cross_ops(u2)
            nf = A.normalize({(y, ops): Fraction(1)})
            self.bprod[key] = self.fam.block_coords(y, A.end(y, ops), nf)
        return self.bprod[key]

    def apply_gens(self, y, x, M):
        """The image of the element `x` at `y` under the `B`-linear map with the values
        `M(b, S)` on the generators."""
        acc = {}
        for (b, S, u, e), c in x.items():
            for (b2, S2, u2, e2), c2 in M(b, S).items():
                for (w, e3), c3 in self.block_product(y, u, e2, u2).items():
                    k = (b2, S2, w, hm.mono_add(e, e3))
                    nv = acc.get(k, 0) + c * c2 * c3
                    if nv:
                        acc[k] = nv
                    else:
                        acc.pop(k, None)
        return acc

    def block_basis(self, y, b):
        """The block basis of the morphisms from `y` to the summand `b`, without dots, with the
        internal degrees: `[(S, u, degree)]`."""
        cert = self.cert
        key = (y, cert.states[b])
        pairs = self.fam.pairs(y, cert.states[b])
        if key not in self.degrees:
            self.degrees[key] = [cert.word_degree(y, u + sw) for _, u, _, sw in pairs]
        shift = cert.offset[b] + cert.hdeg[b]
        return [(S, u, d + shift) for (S, u, _, _), d in zip(pairs, self.degrees[key])]

    def block_slice(self, y, hd, deg):
        """Unknowns and solver for `D` on the elements at `y` of homological degree `hd` and
        internal degree `deg`, in block coordinates."""
        key = (y, hd, deg)
        if key not in self.block_slices:
            black = [p for p, d in enumerate(y) if d[0] == 'b']
            unk = []
            for b in self.by_hdeg[hd]:
                for S, u, d in self.block_basis(y, b):
                    if deg >= d and (deg - d) % 2 == 0:
                        unk += [(b, S, u, e) for e in hm.monomials(black, self.n, (deg - d) // 2)]
            if len(unk) > 2000:
                print('slice: state %s hdeg %d degree %d unknowns %d' % (
                    state_name(y), hd, deg, len(unk)), file=sys.stderr, flush=True)
            # the echelon form prefers the first columns as pivots: with the unknowns of
            # many dots and short words first, the solutions have the fewest terms (tried on
            # a family of `sl_5`, `omega_2`: 1231 terms, against 1641 unsorted and 7318 with
            # the long words first)
            unk.sort(key=lambda t: (-sum(t[3]), len(t[2]), t))
            cols = [self.apply_gens(y, {t: 1}, self.boundary_of) for t in unk]
            self.block_slices[key] = (unk, self.cert.Solver(cols))
            self.max_slice = max(self.max_slice, len(unk))
        return self.block_slices[key]

    def dot_slice(self, y, hd, d):
        """`D` modulo the dots at `y`, on the elements of homological degree `hd` and internal
        degree `d`: the block basis elements without dots `(b, S, u)`, their images under `D`
        in block coordinates, and a solver for the parts without dots of these images."""
        key = (y, hd, d)
        if key not in self.dot_slices:
            zero = (0,) * self.n
            unk = [(b, S, u) for b in self.by_hdeg[hd]
                   for S, u, dd in self.block_basis(y, b) if dd == d]
            unk.sort(key=lambda t: (len(t[2]), t))      # short words first, as in `block_slice`
            images = [self.apply_gens(y, {(b, S, u, zero): 1}, self.boundary_of)
                      for b, S, u in unk]
            cols = [{k[:3]: c for k, c in im.items() if not any(k[3])} for im in images]
            self.dot_slices[key] = (unk, images, self.cert.Solver(cols))
            self.max_slice = max(self.max_slice, len(unk))
        return self.dot_slices[key]

    def solve_by_dots(self, y, hd, deg, rhs):
        """A solution `x` of `D x = rhs` at `y` in block coordinates, for a cycle `rhs` of
        internal degree `deg`, with `x` of homological degree `hd`; None if a step has no
        solution.

        The complex at `y` is free over the polynomial ring of the dots at `y`, and `D` is
        linear over it.  So the equation is solved by the number of dots: the terms of `rhs`
        with the fewest dots are `y^e zeta_e` with `zeta_e` without dots and a cycle modulo
        the dots; `D xi_e = zeta_e` modulo the dots is a small system (`dot_slice`); and
        `rhs - D(y^e xi_e)` is a cycle whose terms have more dots.  The number of dots of an
        element of a given degree is bounded, so this ends, with `x` the sum of the
        `y^e xi_e`.  The systems are those of the elements without dots, where `block_slice`
        has all monomials in the dots among its unknowns."""
        z, x, add = dict(rhs), {}, hm.mono_add
        while z:
            j = min(sum(k[3]) for k in z)
            lead = defaultdict(dict)
            for (b, S, u, e), c in z.items():
                if sum(e) == j:
                    lead[e][(b, S, u)] = c
            unk, images, solver = self.dot_slice(y, hd, deg - 2 * j)
            for e, zeta in lead.items():
                sol = solver.solve(zeta)
                if sol is None:
                    return None
                for i, c in sol.items():
                    x[unk[i] + (e,)] = c
                    for (b2, S2, w, e3), c3 in images[i].items():
                        k = (b2, S2, w, add(e, e3))
                        nv = z.get(k, 0) - c * c3
                        if nv:
                            z[k] = nv
                        else:
                            z.pop(k, None)
        return x

    def conormal(self, y, x):
        """An element at `y` in block coordinates, in the conormal basis at `y`:
        `{(b, v, e): c}`."""
        cert, A = self.cert, self.cert.A
        by_b = defaultdict(lambda: defaultdict(Fraction))
        for (b, S, u, e), c in x.items():
            sw = self.gen_info[(b, S)][1]
            by_b[b][(y, dot_ops(e) + cross_ops(u) + cross_ops(sw))] += c
        acc = {}
        for b, elt in by_b.items():
            hm.add_into(acc, self.conv(y).convert(cert.states[b], A.normalize(dict(elt))), tag=b)
        return acc

    def solve_at(self, y, hd, deg, rhs):
        """A solution `x` of `D x = rhs` at `y` in block coordinates, with `x` of homological
        degree `hd`, or None; and, if there is none, what a solve on the full slice knows."""
        if self.full_slices:
            unk, solver = self.block_slice(y, hd, deg)
            sol = solver.solve(rhs)
            if sol is None:
                rat = solver.solve(rhs, rational=True) is not None
                return None, dict(rational=rat, slice=len(unk))
            return {unk[j]: c for j, c in sol.items()}, {}
        x = self.solve_by_dots(y, hd, deg, rhs)
        if x is None:
            # a contracting homotopy of the family gives one of the complex at `y` modulo the
            # dots, and then every system of `solve_by_dots` has a solution
            print('no solution modulo the dots at the state %s, hdeg %d, degree %d; '
                  '--full-slices solves with all monomials in the dots' % (
                      state_name(y), hd, deg), file=sys.stderr, flush=True)
        return x, {}

    def solve(self):
        """The homotopy on the generators, by induction on the homological degree: for a
        generator `g` at the state `y`, solve `D x = G g - h(D g)` on a slice of the complex at
        `y` and put `h(g) = G x`.  Everything is computed in block coordinates, where `D`, `G`
        and `h` are given by their values on the generators; only these values need the
        normalizer of the whole algebra.  Returns `{'seconds': s}`, or `{'failure': ...}` if
        there is no homotopy."""
        cert = self.cert
        t0 = time.time()
        order = sorted(self.gens, key=lambda g: (cert.hdeg[g[0]], g[2], g[0]))
        cur = None
        for count, (a, S, ys, sw) in enumerate(order):
            if self.progress and count % self.progress == 0:
                print('progress: %d of %d generators, level %d, %.0f s' % (
                    count, len(order), cert.hdeg[a], time.time() - t0),
                    file=sys.stderr, flush=True)
            if (cert.hdeg[a], ys) != cur:
                self.block_slices.clear()   # the generators are sorted by level and state
                self.dot_slices.clear()
                cur = (cert.hdeg[a], ys)
            hDg = self.apply_gens(ys, self.boundary_of(a, S), lambda b, T: self.hB[(b, T)])
            rhs = hm.add_into(dict(self.idem_of(a, S)), hDg, -1)
            deg = cert.word_degree(ys, sw) + cert.offset[a] + cert.hdeg[a]
            x, why = self.solve_at(ys, cert.hdeg[a] + 1, deg, rhs)
            if x is None:
                return dict(failure=dict(summand=a, S=[list(s) for s in S],
                                         state=state_name(ys), hdeg=cert.hdeg[a], **why))
            self.hB[(a, S)] = self.apply_gens(ys, x, self.idem_of)
            self.h[(a, S)] = self.conormal(ys, self.hB[(a, S)])
        return dict(seconds=round(time.time() - t0, 2))

    # ---- validation -----------------------------------------------------------------------
    def validate(self, y):
        """Extend h B-linearly to the conormal basis at y and check D H + H D = G with the
        solver's StateComplex.  Returns a dict."""
        cert, A = self.cert, self.cert.A
        t0 = time.time()
        sc = hm.StateComplex(cert, y)          # independent D and G
        H, bad_round = {}, 0
        for a, v in sc.basis:
            elt = {(y, cross_ops(v)): Fraction(1)}
            nf = A.normalize(elt)
            co = self.fam.coords(y, cert.states[a], nf)
            # round trip: sum c y^e psi_u psi_s == psi_v
            back = defaultdict(Fraction)
            for (S, u, e), c in co.items():
                _, sw = self.gen_info[(a, S)]
                back[(y, dot_ops(e) + cross_ops(u) + cross_ops(sw))] += c
            if ref.sub(A.normalize(dict(back)), nf):
                bad_round += 1
            H[(a, v)] = self.apply_B(y, {(a, S, u, e): c for (S, u, e), c in co.items()})
        bad = 0
        for b in sc.basis:
            lhs = hm.add_into(sc.apply(sc.D, H[b]), sc.apply(H, sc.D[b]))
            if lhs != sc.G[b]:
                bad += 1
        return dict(state=state_name(y), basis=len(sc.basis), failures=bad,
                    round_trip_failures=bad_round, seconds=round(time.time() - t0, 2))

    # ---- the witness for Lean ------------------------------------------------------------
    def witness_json(self):
        """The witness in the format of `KLRW.Certificate.RawFamilyWitness.ofJson?`: the sizes
        of the blocks, one state of the family, and one entry `[src, word, image, boundary]`
        for each generator.  `word` is the normal word of the shuffle; the terms of the image
        are `[tgt, coeff, dots, word]` in the basis at the state of the generator; a term of
        the boundary is `[tgt, coeff, dots, block, shuffle]`: dots, then a word inside the
        blocks, then the generator with the normal word `shuffle` at the summand `tgt`."""
        fam = self.fam
        ents = []
        for a, S, ys, sw in self.gens:
            bnd = sorted([b, hm.mono_dots(e), list(u), list(self.gen_info[(b, S2)][1]), c]
                         for (b, S2, u, e), c in self.boundary[(a, S)].items())
            ents.append([a, list(sw), hm.terms(self.h[(a, S)]),
                         [[b, hm.coeff_json(c), d, u, s] for b, d, u, s, c in bnd]])
        sizes, strands = family_header(fam)
        return dict(kind='family', blocks=sizes, strands=strands, entries=ents)
