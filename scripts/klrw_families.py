#!/usr/bin/env python3
"""Witnesses of exactness for families of states: one contracting homotopy for many states.

`scripts/klrw_homotopy.py` finds a witness of exactness for one state at a time.  This script
finds one witness for a whole family of states (`docs/plan-ten-strands.md`, section 6.2), in
the form that `KLRW.Certificate.checkFamilyWitness` checks, and writes the data folder of a
case from such witnesses (`--json-dir`).  It began as an experiment, and it still has the
tools that measured what a family witness costs (rows, terms, time of the solve, work of a
check) against the witnesses of the other script.  It is not trusted: Lean checks what it
writes.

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
on the generators, once each.  (`solve_conormal`, the first version, composes every basis
element of a slice with the differential in the whole algebra; that took 83% of its time.)

The solve by the number of dots.  A slice of the complex at a state has every monomial in the
dots among its unknowns: up to 2219 unknowns at 8 strands and 25 715 at 10, where the
eliminations took 83% of the time of a family and did not end.  But the complex at a state
`Y` is free over the polynomial ring of the dots at `Y`, and `D` is linear over it.  So
`D x = z` is solved by the number of dots (`FamilySolver.solve_by_dots`): the terms of the
cycle `z` with the fewest dots are `y^e zeta_e` with `zeta_e` a cycle modulo the dots, the
system `D xi_e = zeta_e` modulo the dots has the elements without dots as its unknowns only,
and `z - D(y^e xi_e)` is a cycle with more dots.  On the cases compared (`sl_4`, `sl_5` with
`omega_2`) the witnesses are the same, byte for byte, as with the full slices, which remain
as the fallback and as a cross-check (`--full-slices`); the families of `sl_5`, `omega_2`
take 2 minutes in place of 20.

Covering.  `leaves` computes the families `(P | a | rest)` and `(rest | a | S)` of the plan:
walk from both ends of the states of the cup class; at a pair (content of a beginning, content
of an ending) choose the cheaper side; a strand that continues a state of the cup class gives
the next pair, and one that does not gives a family.

Validation.  `FamilySolver.validate` extends `h` to the basis of the complex at a state `Y` of
the family and checks `D H + H D = G` with `StateComplex` of the solver, whose `D` and `G` do
not use the families.  `check_family_rows` and `check_state_rows` re-check a family witness and
a present witness row by row with normal forms alone, as Lean would, and count the rule
applications of the normalizer.

Certificates.  A file `families_NNN.json` (and the file of `--certificate FILE.json`, which
holds all families that were solved) is `{"source": ..., "families": [...]}`.  A
family is `{"kind": "family", "blocks": [sizes], "strands": [reference state], "entries":
[...]}`: the states of the family are the states with the strands of the reference state in
each block.  An entry `[a, word, image, boundary]` is one generator: the summand `a`, Lean's
normal word of the shuffle into the state of `a` (the source of the word is a state of the
family), the value of the homotopy on it as terms `[b, coefficient, dots, word]`, and the
`B`-coordinates of its boundary as terms `[b, coefficient, dots, block word, shuffle word]`.

Usage (`COMPLEX.json` is an export of a complex, e.g. the output of `scripts/klrw_complex.py`):

    python3 scripts/klrw_families.py COMPLEX.json --json-dir DIR [--jobs N] [--chunk K]
        [--family-time-limit SECONDS] [--keep-families FOLDER] [--states-only]
        [--lean-prefix MODULE [--lean-cert MODULE] [--lean-title T] [--modules-only]
         [--lean-namespace NAME] [--lean-check NAME] [--lean-state NAME]]
    python3 scripts/klrw_families.py COMPLEX.json --list
    python3 scripts/klrw_families.py COMPLEX.json [--start I] [--stop J] [--validate K]
        [--present K --stored GLOB] [--out FILE.jsonl] [--certificate FILE.json]
    python3 scripts/klrw_families.py --summary FILE.jsonl [--stored GLOB]

The data folder of a case.  `--json-dir DIR` writes the files that the Lean command
`klrw_resolve` reads: `families_NNN.json` with the witnesses of the families of the covering
(`K` families in a file, 4 by default), `states_NNN.json` with a witness at every state that
no family covers and that is not reduced (the first state of the complex, and the states of a
family whose solve failed), computed as in `scripts/klrw_homotopy.py`, `factorizations.json`,
and `reductions.json`.  The other states of the cup class are reduced to the first state: one
is reached from the next by a double crossing of two strands that is the identity, which is
a factorization of its identity through a state that is done (`cup_reductions`).  So the cup
class costs one comparison with the Koszul complex, which is expensive at 10 strands, and
not one for each of its states.  The families are solved in `N` processes, each family in
a process of its own, so that its memory is returned when it is done (gigabytes at 10
strands); `--family-time-limit SECONDS` gives up a family that takes longer.  With
`--keep-families FOLDER` the witness of each solved family stays in a file of `FOLDER`, and a
family whose file is there is not solved again: a run that was interrupted goes on from
where it was.  `--states-only` keeps the
files `families_NNN.json` of the folder and writes the rest for them, after a run that was
interrupted when the families were done.  With `--lean-prefix MODULE` (the Lean module that the
folder `DIR` belongs to: `DIR` is `KLRW/Certificate/Name` for `KLRW.Certificate.Name`) it also
writes one Lean module for each data file and `Resolution.lean`, as `scripts/klrw_homotopy.py`
does, so that Lake checks the files in parallel.  The certificate `cert` and `check_cert` are
those of the module `MODULE`, or of the module given with `--lean-cert`.  With
`--modules-only` it writes these modules for the data that the folder holds and computes
nothing.  The Lean command `klrw_resolve ... as modules` calls the script in this way, with
the names of its file: `--lean-namespace` (the namespace of the generated declarations, if it
is not the name of the module), `--lean-check` (the proof of the check of the certificate, if
it is not `check_cert`) and `--lean-state` (a definition of the first state that
`Resolution.lean` uses; without it that module defines `cupState`).

The other forms are the experiment.  Without `--list` and `--json-dir` the script solves the
families number `I` to `J - 1` of the covering (all of them by default), validates each at
`K` of its states (2 by default, all for `K = -1`) and prints one line of JSON for each.
`--present K` also computes the witnesses of the other script at `K` base states, taken from
the files `states_*.json` of a stored case that match `GLOB`.  `--summary` prints tables from
such lines, and the totals of the stored witnesses.

Measured on 2026-12-17 (`docs/plan-ten-strands.md`, section 6.2), with `solve_conormal`:
`sl_4` with `omega_2` in two minutes, validated at all 178 states outside the cup class; `sl_5`
with `omega_2` takes about two hours for 19 of its 20 families, and the last one did not finish
in 25 minutes.  With `solve` (2026-12-18) a family of `sl_5`, `omega_2` that took 94 s takes
27 s, and `--json-dir` solves all 20 families in 20 minutes on two processes (36 minutes of
CPU time for the families, 23 to 498 s each); the folder is 23 MB.
"""
import argparse
import glob
import itertools
import json
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, prod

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
    return sum(1 for i in range(len(t)) for j in range(i + 1, len(t)) if t[i] > t[j])


def cross_ops(w):
    return tuple(('c', k) for k in w)


def dot_ops(e):
    return tuple(('d', p) for p in hm.mono_dots(e)) if e else ()


def lab(d):
    return ('W%d' % d[1]) if d[0] == 'r' else ('V%d' % d[1])


def state_name(y):
    return ' '.join(lab(d) for d in y)


class LazyStateComplex(hm.StateComplex):
    """`StateComplex` at a state, with D and G computed on demand (only the slices that the
    family solve needs)."""

    def __init__(self, cert, y):
        self.cert, self.y, self.n, self.Solver = cert, y, len(y), cert.Solver
        self.black = [p for p, d in enumerate(y) if d[0] == 'b']
        self.conv = hm.Conormal(cert.A, cert.words, y, cert.rational)
        self.basis = [(a, v) for a in range(cert.size)
                      for v in cert.words.basis(cert.states[a], y)]
        sc = self

        class Lazy(dict):
            def __init__(self, which):
                super().__init__()
                self.which = which

            def __missing__(self, key):
                a, v = key
                tg = cert.out[a] if self.which == 'D' else [(a, cert.idem[a])]
                val = sc._compose(a, v, tg)
                self[key] = val
                return val

        self.D, self.G = Lazy('D'), Lazy('G')
        self.slices = {}

    def unknowns(self, hd, deg):
        out = []
        for a, v in self.basis:
            if self.cert.hdeg[a] != hd:
                continue
            k = deg - self.degree(a, v, (0,) * self.n)
            if k >= 0 and k % 2 == 0:
                out += [(a, v, e) for e in hm.monomials(self.black, self.n, k // 2)]
        return out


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
        return ' | '.join(' '.join(lab(d) for d in c) for c in self.contents)

    def block_of(self):
        return [j for j, s in enumerate(self.sizes) for _ in range(s)]

    def member(self, y):
        return all(tuple(sorted(y[s:s + m])) == c
                   for s, m, c in zip(self.starts, self.sizes, self.contents))

    def states(self, all_states):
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
            for comb in itertools.combinations(remaining, self.sizes[j]):
                if tuple(sorted(x[p] for p in comb)) == self.contents[j]:
                    rest = [p for p in remaining if p not in comb]
                    rec(j + 1, rest, acc + [comb])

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
        """For Y in the family and a state X: leading normal-form word -> (S, u, terms of the
        normal form of psi_{u s_S} from Y)."""
        key = (y, x)
        if key in self.tables:
            return self.tables[key]
        A, n = self.cert.A, self.n
        tab = {}
        for S, u, ys, sw in self.pairs(y, x):
            ops = cross_ops(u) + cross_ops(sw)
            assert A.end(y, ops) == x and A.end(y, cross_ops(u)) == ys
            pool = self.word_pool.setdefault      # the tables share their words and monomials
            terms = [(pool(e, e), pool(w, w), c) for e, w, c in hm.normal_terms(
                A.normalize({(y, ops): Fraction(1)}), n, self.cert.rational)]
            top = max(len(t[1]) for t in terms)
            lead = [t for t in terms if len(t[1]) == top]
            assert len(lead) == 1 and top == len(u) + len(sw), ('leading term', y, x, S, u, lead)
            e0, u0, c0 = lead[0]
            assert c0 == 1 and not any(e0), ('leading term', lead)
            assert u0 not in tab, 'two words with the same leading term'
            tab[u0] = (S, u, terms)
        self.tables[key] = tab
        return tab

    def block_table(self, y, z):
        """For states Y and Z of the family: leading normal-form word -> (u, terms of the
        normal form of psi_u), for the words `u` inside the blocks from Y to Z."""
        key = (y, z)
        if key not in self.block_tables:
            tab = {}
            for S, u, _, _ in self.pairs(y, z):
                if S != self.identity:
                    continue
                terms = hm.normal_terms(self.cert.A.normalize({(y, cross_ops(u)): Fraction(1)}),
                                        self.n, self.cert.rational)
                lead = [t for t in terms if len(t[1]) == len(u)]
                assert len(lead) == 1 and lead[0][2] == 1 and not any(lead[0][0]), lead
                assert max(len(t[1]) for t in terms) == len(u) and lead[0][1] not in tab
                tab[lead[0][1]] = (u, terms)
            self.block_tables[key] = tab
        return self.block_tables[key]

    def block_coords(self, y, z, nf):
        """Coordinates `{(u, e): c}` of a normalized element from Y to Z that is a combination
        of diagrams inside the blocks: the element is `sum c * y^e psi_u`."""
        tab = self.block_table(y, z)
        work = defaultdict(int)
        for e, w, c in hm.normal_terms(nf, self.n, self.cert.rational):
            work[(e, w)] += c
        res = defaultdict(int)
        while True:
            live = [k for k, c in work.items() if c]
            if not live:
                break
            e, w = max(live, key=lambda k: len(k[1]))
            c = work[(e, w)]
            assert w in tab, 'a product of diagrams inside the blocks leaves the blocks'
            u, terms = tab[w]
            res[(u, e)] += c
            for e2, w2, c2 in terms:
                work[(hm.mono_add(e, e2), w2)] -= c * c2
        return {k: c for k, c in res.items() if c}

    def coords(self, y, x, nf):
        """B-coordinates {(S, u, e): c} of a normalized element from Y to X: the element is
        sum c * y^e psi_u psi_{s_S}."""
        tab = self.table(y, x)
        work = defaultdict(int)
        for e, w, c in hm.normal_terms(nf, self.n, self.cert.rational):
            work[(e, w)] += c
        res = defaultdict(int)
        while True:
            live = [k for k, c in work.items() if c]
            if not live:
                break
            e, w = max(live, key=lambda k: len(k[1]))
            c = work[(e, w)]
            S, u, terms = tab[w]
            res[(S, u, e)] += c
            for e2, w2, c2 in terms:
                work[(hm.mono_add(e, e2), w2)] -= c * c2
        return {k: c for k, c in res.items() if c}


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


class FamilySolver:
    """The `B`-linear homotopy of a family: `solve` fills `h` (generator -> value, in the
    basis of the complex at the state of the generator) and `boundary` (generator ->
    `B`-coordinates of its image under the differential)."""

    # True: solve every equation `D x = rhs` on a slice with all monomials in the dots among
    # the unknowns (`block_slice`), as this script did at first; otherwise that is the
    # fallback of `solve_by_dots` (`--full-slices`)
    full_slices = False
    # print a line to stderr every `progress` generators of a solve (0: never; `--progress`)
    progress = 0

    def __init__(self, cert, family, log=None):
        self.cert, self.fam = cert, family
        self.n = len(cert.states[0])
        self.scs = {}
        self.h = {}
        self.boundary = {}          # gen -> B-coords of D g: {(b, S', u, e): c}
        self.prod_cache = {}
        self.log = log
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

    def sc(self, y):
        if y not in self.scs:
            self.scs[y] = LazyStateComplex(self.cert, y)
        return self.scs[y]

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
        sc = self.sc(y)
        for b, elt in by_b.items():
            exp = sc.conv.convert(cert.states[b], A.normalize(dict(elt)))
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
        if y not in self.convs:
            self.convs[y] = hm.Conormal(A, cert.words, y, cert.rational)
        by_b = defaultdict(lambda: defaultdict(Fraction))
        for (b, S, u, e), c in x.items():
            sw = self.gen_info[(b, S)][1]
            by_b[b][(y, dot_ops(e) + cross_ops(u) + cross_ops(sw))] += c
        acc = {}
        for b, elt in by_b.items():
            hm.add_into(acc, self.convs[y].convert(cert.states[b], A.normalize(dict(elt))), tag=b)
        return acc

    def solve(self):
        """The homotopy on the generators, by induction on the homological degree: for a
        generator `g` at the state `y`, solve `D x = G g - h(D g)` on a slice of the complex at
        `y` and put `h(g) = G x`.  Everything is computed in block coordinates, where `D`, `G`
        and `h` are given by their values on the generators; only these values need the
        normalizer of the whole algebra."""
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
            rhs = dict(self.idem_of(a, S))
            hDg = self.apply_gens(ys, self.boundary_of(a, S), lambda b, T: self.hB[(b, T)])
            for k, c in hDg.items():
                nv = rhs.get(k, 0) - c
                if nv:
                    rhs[k] = nv
                else:
                    rhs.pop(k, None)
            deg = cert.word_degree(ys, sw) + cert.offset[a] + cert.hdeg[a]
            x = None if self.full_slices else self.solve_by_dots(ys, cert.hdeg[a] + 1, deg, rhs)
            if x is None:
                unk, solver = self.block_slice(ys, cert.hdeg[a] + 1, deg)
                sol = solver.solve(rhs)
                if sol is None:
                    rat = solver.solve(rhs, rational=True) is not None
                    return dict(failure=dict(summand=a, S=[list(s) for s in S],
                                             state=state_name(ys), hdeg=cert.hdeg[a],
                                             rational=rat, slice=len(unk)))
                x = {unk[j]: c for j, c in sol.items()}
            self.hB[(a, S)] = self.apply_gens(ys, x, self.idem_of)
            self.h[(a, S)] = self.conormal(ys, self.hB[(a, S)])
        return dict(seconds=round(time.time() - t0, 2))

    def solve_conormal(self):
        """The same solve in the conormal basis of the complex at each state, as the first
        version of this script did it: slower (the differential of every basis element of a
        slice is composed in the whole algebra), kept as a cross-check (`--conormal`)."""
        cert, A = self.cert, self.cert.A
        t0 = time.time()
        order = sorted(self.gens, key=lambda g: (cert.hdeg[g[0]], g[2], g[0]))
        level = None
        for a, S, ys, sw in order:
            if cert.hdeg[a] != level:
                # slices of hdeg level + 1 (and the D on that level) are no longer needed
                if level is not None:
                    for sc0 in self.scs.values():
                        for k in [k for k in sc0.slices if k[0] == level + 1]:
                            del sc0.slices[k]
                        for k in [k for k in sc0.D if cert.hdeg[k[0]] == level + 1]:
                            del sc0.D[k]
                level = cert.hdeg[a]
            if ys != getattr(self, '_cur', None):
                # generators are sorted by state inside a level: free the previous state's
                # slices and differential cache (memory)
                prev = self.scs.get(getattr(self, '_cur', None))
                if prev is not None:
                    prev.slices.clear()
                    prev.D.clear()
                self._cur = ys
            sc = self.sc(ys)
            psi = {(ys, cross_ops(sw)): Fraction(1)}
            # G g in the conormal basis at ys
            Gg = {}
            hm.add_into(Gg, sc.conv.convert(cert.states[a], A.normalize(A.mul(psi, cert.idem[a]))),
                        tag=a)
            # D g in B-coordinates
            bnd = {}
            for b, x in cert.out[a]:
                nf = A.normalize(A.mul(psi, x))
                for (S2, u, e), c in self.fam.coords(ys, cert.states[b], nf).items():
                    bnd[(b, S2, u, e)] = bnd.get((b, S2, u, e), 0) + c
            bnd = {k: c for k, c in bnd.items() if c}
            self.boundary[(a, S)] = bnd
            rhs = hm.add_into(Gg, self.apply_B(ys, bnd), -1)
            deg = cert.word_degree(ys, sw) + cert.offset[a] + cert.hdeg[a]
            for (b, v, e) in rhs:
                assert sc.degree(b, v, e) == deg, 'degree'
            if (cert.hdeg[a] + 1, deg) not in sc.slices:
                nunk = len(sc.unknowns(cert.hdeg[a] + 1, deg))
                if nunk > 2000:
                    print('slice: state %s hdeg %d degree %d unknowns %d' % (
                        state_name(ys), cert.hdeg[a] + 1, deg, nunk), file=sys.stderr, flush=True)
            unk, solver, _ = sc.slice(cert.hdeg[a] + 1, deg)
            self.max_slice = max(self.max_slice, len(unk))
            sol = solver.solve(rhs)
            if sol is None:
                rat = solver.solve(rhs, rational=True) is not None
                return dict(failure=dict(summand=a, S=[list(s) for s in S],
                                         state=state_name(ys), hdeg=cert.hdeg[a],
                                         rational=rat, slice=len(unk)))
            x = {unk[j]: c for j, c in sol.items()}
            self.h[(a, S)] = sc.apply(sc.G, x)
        return dict(seconds=round(time.time() - t0, 2))

    # ---- sizes ---------------------------------------------------------------------------
    def sizes(self, bcoords=True):
        out = dict(rows=len(self.gens),
                   h_terms=sum(len(x) for x in self.h.values()),
                   boundary_terms=sum(len(x) for x in self.boundary.values()))
        if bcoords:
            # h(g) in B-coordinates (the natural storage for a B-linear check)
            A, cert = self.cert.A, self.cert
            tot = 0
            for (a, S), x in self.h.items():
                ys, _ = self.gen_info[(a, S)]
                by_b = defaultdict(lambda: defaultdict(Fraction))
                for (b, v, e), c in x.items():
                    by_b[b][(ys, dot_ops(e) + cross_ops(v))] += c
                for b, elt in by_b.items():
                    tot += len(self.fam.coords(ys, cert.states[b], A.normalize(dict(elt))))
            out['h_terms_B'] = tot
        out['max_slice'] = self.max_slice
        return out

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


# ---------------------------------------------------------------------------------------------
# Lean-like checkers (normal forms only, no conormal conversion, no slices): the cost of
# re-checking a witness row by row, measured in rule applications of the normalizer.
# ---------------------------------------------------------------------------------------------

def _acc(acc, tgt, key, c):
    d = acc[tgt]
    d[key] = d.get(key, 0) + c


def _zero_nf(A, acc):
    for tgt, elt in acc.items():
        if A.normalize({k: Fraction(v) for k, v in elt.items() if v}):
            return False
    return True


def check_family_rows(fs):
    """Check, on every generator g, the claimed B-coordinates of D g and
    D h(g) + h(D g) = G g, by normalizing.  Returns (failures, rule steps, seconds)."""
    cert, A = fs.cert, fs.cert.A
    t0, s0, bad = time.time(), A.steps, 0
    for (a, S), hg in fs.h.items():
        ys, sw = fs.gen_info[(a, S)]
        psi = cross_ops(sw)
        bnd = fs.boundary[(a, S)]
        ok = True
        # the boundary claim, per target summand
        claim = defaultdict(dict)
        for (b, S2, u, e), c in bnd.items():
            _, sw2 = fs.gen_info[(b, S2)]
            _acc(claim, b, (ys, dot_ops(e) + cross_ops(u) + cross_ops(sw2)), c)
        for b, x in cert.out[a]:
            for (src, ops), c in x.items():
                _acc(claim, b, (ys, psi + ops), -c)
        ok &= _zero_nf(A, claim)
        # D h(g) + h(D g) - G g
        acc = defaultdict(dict)
        for (b, v, e), c in hg.items():
            pre = dot_ops(e) + cross_ops(v)
            for c2, x in cert.out[b]:
                for (src, ops), cx in x.items():
                    _acc(acc, c2, (ys, pre + ops), c * cx)
        for (b, S2, u, e), c in bnd.items():
            pre = dot_ops(e) + cross_ops(u)
            for (c2, v, e2), cc in fs.h.get((b, S2), {}).items():
                _acc(acc, c2, (ys, pre + dot_ops(e2) + cross_ops(v)), c * cc)
        for (src, ops), c in cert.idem[a].items():
            _acc(acc, a, (ys, psi + ops), -c)
        ok &= _zero_nf(A, acc)
        bad += not ok
    return bad, A.steps - s0, round(time.time() - t0, 2)


def check_state_rows(sc, h):
    """The same check for a present witness h at the state sc.y, row by row: the boundary
    D b (conormal expansion) against psi_v ; d, and D h(b) + h(D b) = G b."""
    cert, A, y = sc.cert, sc.cert.A, sc.y
    t0, s0, bad = time.time(), A.steps, 0
    for (a, v) in sc.basis:
        psi = cross_ops(v)
        ok = True
        claim = defaultdict(dict)
        for (b, w, e), c in sc.D[(a, v)].items():
            _acc(claim, b, (y, dot_ops(e) + cross_ops(w)), c)
        for b, x in cert.out[a]:
            for (src, ops), c in x.items():
                _acc(claim, b, (y, psi + ops), -c)
        ok &= _zero_nf(A, claim)
        acc = defaultdict(dict)
        for (b, w, e), c in h[(a, v)].items():
            pre = dot_ops(e) + cross_ops(w)
            for c2, x in cert.out[b]:
                for (src, ops), cx in x.items():
                    _acc(acc, c2, (y, pre + ops), c * cx)
        for (b, w, e), c in sc.D[(a, v)].items():
            for (c2, w2, e2), cc in h[(b, w)].items():
                _acc(acc, c2, (y, dot_ops(hm.mono_add(e, e2)) + cross_ops(w2)), c * cc)
        for (src, ops), c in cert.idem[a].items():
            _acc(acc, a, (y, psi + ops), -c)
        ok &= _zero_nf(A, acc)
        bad += not ok
    return bad, A.steps - s0, round(time.time() - t0, 2)


def leaves(cert, cup):
    """The covering of the states outside the cup class `cup` by families `(P | a | rest)`
    (side 'front') and `(rest | a | S)` (side 'back'): a list of `(side, family, units)`,
    where `units` is the number of generators of the family for each summand whose state has
    the strands of the cup state.  A red strand is only moved past the other red strands if
    all of them are in the block already (`possible`), since red strands do not cross."""
    x0 = cert.states[0]
    n = len(x0)
    labels = sorted(set(x0))
    total = Counter(x0)
    m = tuple(total[c] for c in labels)
    key = lambda cnt: tuple(cnt[c] for c in labels)
    front, back = {}, {}
    for s in cup:
        for k in range(n):
            front.setdefault(key(Counter(s[:k])), set()).add(s[k])
            back.setdefault(key(Counter(s[n - k:])), set()).add(s[n - k - 1])

    def units(p, a):
        i = labels.index(a)
        return prod(comb(mc, pc) for mc, pc in zip(m, p)) * (m[i] - p[i])

    def possible(p, a, side):
        if a[0] != 'r':
            return True
        j = a[1]
        other = [labels.index(r) for r in labels if r[0] == 'r' and
                 (r[1] < j if side == 'front' else r[1] > j)]
        return all(p[i] == m[i] for i in other)

    memo = {}

    def cost(p, s):
        if (p, s) in memo:
            return memo[(p, s)]
        mid = tuple(mc - pc - sc for mc, pc, sc in zip(m, p, s))
        if not any(mid):
            return 0, 'none'
        best = None
        for side, here, table in (('front', p, front), ('back', s, back)):
            u = 0
            for i, a in enumerate(labels):
                if not mid[i]:
                    continue
                if a in table.get(here, ()):
                    nxt = tuple(x + (j == i) for j, x in enumerate(here))
                    u += cost(nxt, s)[0] if side == 'front' else cost(p, nxt)[0]
                elif possible(here, a, side):
                    u += units(here, a)
            if best is None or u < best[0]:
                best = (u, side)
        memo[(p, s)] = best
        return best

    zero = tuple(0 for _ in labels)
    out, stack, visited = set(), [(zero, zero)], set()
    while stack:
        p, s = stack.pop()
        if (p, s) in visited:
            continue
        visited.add((p, s))
        mid = tuple(mc - pc - sc for mc, pc, sc in zip(m, p, s))
        if not any(mid):
            continue
        side = cost(p, s)[1]
        here, table = (p, front) if side == 'front' else (s, back)
        for i, a in enumerate(labels):
            if not mid[i]:
                continue
            if a in table.get(here, ()):
                nxt = tuple(x + (j == i) for j, x in enumerate(here))
                stack.append((nxt, s) if side == 'front' else (p, nxt))
            elif possible(here, a, side):
                out.add((side, here, a))
    fams = []
    for side, here, a in sorted(out):
        P = tuple(c for c, k in zip(labels, here) for _ in range(k))
        rest = list(x0)
        for d in P + (a,):
            rest.remove(d)
        blocks = ([P] if P else []) + [(a,)] + ([tuple(rest)] if rest else [])
        if side == 'back':
            blocks = blocks[::-1]
        fams.append((side, Family(cert, blocks), units(here, a)))
    return fams


def from_strands(st):
    """A state of a stored witness (`-k - 1` for the red strand `k`, `k` for the black
    colour `k + 1`) as a state of the solver."""
    return tuple(('r', -x - 1) if x < 0 else ('b', x + 1) for x in st)


def summarize(path, stored):
    """Tables from the lines of JSON that `main` wrote to `path`, and, if `stored` is given,
    the totals of the stored witnesses in the files that match it, with the ratios."""
    recs = [json.loads(line) for line in open(path)]
    cov = [r for r in recs if r['kind'] == 'covering'][0]
    fams = {r['index']: r for r in recs if r['kind'] == 'family'}
    print('covering: %d families, %d units, %d rows; families solved: %d' %
          (cov['families'], cov['units'], cov['rows'], len(fams)))
    print('| # | family | states | units | rows | gen. states | solve s | s/row | h terms | '
          'boundary terms (B) | max slice | check steps/row | validated (fail) |')
    tot = dict(rows=0, h=0, b=0, s=0, steps=0, chk=0, val=0, fail=0)
    for i in sorted(fams):
        r = fams[i]
        if 'failure' in r:
            print('|', i, '|', r['family'], '| FAILURE', r['failure'])
            continue
        print('| %d | %s | %d | %d | %d | %d | %.0f | %.3f | %d | %d | %d | %.0f | '
              '%d (%d, round trip %d) |' % (
                  i, r['family'], r['states'], r['units'], r['rows'],
                  r['distinct_generator_states'], r['seconds'], r['seconds'] / r['rows'],
                  r['h_terms'], r['boundary_terms'], r['max_slice'],
                  r['row_check'][1] / r['rows'], len(r['validated']),
                  r['validation_failures'], r['round_trip_failures']))
        tot['rows'] += r['rows']
        tot['h'] += r['h_terms']
        tot['b'] += r['boundary_terms']
        tot['s'] += r['seconds']
        tot['steps'] += r['row_check'][1]
        tot['chk'] += r['row_check'][2]
        tot['val'] += len(r['validated'])
        tot['fail'] += r['validation_failures'] + r['round_trip_failures'] + r['row_check'][0]
    rows = max(tot['rows'], 1)
    print('family totals:', tot, 'terms', tot['h'] + tot['b'],
          'terms/row %.2f' % ((tot['h'] + tot['b']) / rows),
          's/row %.3f' % (tot['s'] / rows), 'check steps/row %.0f' % (tot['steps'] / rows))
    if stored:
        n = nh = rows = h = b = hr = hh = 0
        for f in sorted(glob.glob(stored)):
            for st in json.load(open(f))['states']:
                n += 1
                r = len(st['entries'])
                th = sum(len(e[2]) for e in st['entries'])
                tb = sum(len(e[3]) for e in st['entries'])
                rows, h, b = rows + r, h + th, b + tb
                if st['kind'] == 'homotopy':
                    nh, hr, hh = nh + 1, hr + r, hh + th + tb
        print('present: %d base states (%d homotopies, %d comparisons), rows %d, h terms %d, '
              'boundary terms %d, total %d, terms/row %.2f' % (
                  n, nh, n - nh, rows, h, b, h + b, (h + b) / rows))
        print('present homotopies only: rows %d, terms %d' % (hr, hh))
        if tot['rows']:
            print('ratios (present homotopies / family covering): rows %.1f, terms %.1f' % (
                hr / tot['rows'], hh / (tot['h'] + tot['b'])))
    for r in recs:
        if r['kind'] == 'present':
            print('present timed:', r['state'], 'rows', r['rows'],
                  'terms', r['h_terms'] + r['boundary_terms'],
                  's %.1f, s/row %.4f, check steps/row %.0f' % (
                      r['seconds'], r['seconds'] / r['rows'], r['row_check'][1] / r['rows']))


_CASE = {}


def _case(path):
    """The complex of `path` with its states and the covering by families, once per process."""
    if path not in _CASE:
        cert = hm.Certificate(path)
        allst = hm.all_states(cert.states[0])
        cup = hm.cup_class(cert, cert.states[0])
        _CASE[path] = (cert, allst, cup, leaves(cert, cup))
    return _CASE[path]


class TimeLimit(Exception):
    pass


def _time_limit(signum, frame):
    raise TimeLimit()


def _family_worker(args):
    """Solve the family number `i` of the covering and write its witness to the file `out`.
    Returns the record of the solve; it has the key `failure` if there is no homotopy, or
    if the solve took more than `limit` seconds (for a `limit` that is not 0)."""
    import signal
    path, i, out, limit, options = args
    FamilySolver.full_slices, FamilySolver.progress = options   # a new process has defaults
    cert, allst, _, fams = _case(path)
    side, fam, units = fams[i]
    rec = dict(index=i, family=fam.name())
    signal.signal(signal.SIGALRM, _time_limit)
    signal.alarm(limit)
    try:
        fs = FamilySolver(cert, fam)
        rec['rows'] = len(fs.gens)
        rec.update(fs.solve())
        signal.alarm(0)
        if 'failure' not in rec:
            # written under another name first: an interrupted run must not leave a truncated
            # file, on which a later run with `--keep-families` would stop
            with open(out + '.tmp', 'w') as f:
                json.dump(fs.witness_json(), f, separators=(',', ':'))
            os.replace(out + '.tmp', out)
    except TimeLimit:
        rec.setdefault('rows', 0)
        rec['failure'] = 'not solved in %d seconds' % limit
    finally:
        signal.alarm(0)
    return rec


def cup_reductions(cert, cup, rest):
    """Reductions of states of the cup class to the first state of the complex: for every
    state of `rest` that free double crossings reach from that state inside `rest` and the
    cup class, the factorization `e_z = psi_k psi_k` through the state before it.  Returns
    `{state: (kind, terms, method)}` in the order of a chain, as `hm.write_reductions` takes
    it.  These states need no witness: a comparison with the Koszul complex at the first
    state is enough for them."""
    y0 = cert.states[0]
    inside = {y for y in rest if y in cup}
    reds, todo = {}, [y0] if y0 in inside else []
    seen = set(todo)
    for y in todo:                      # `todo` grows: breadth first
        for k in range(len(y) - 1):
            z = hm.cross_state(y, k)
            square = (('c', k), ('c', k))
            if z in inside and z not in seen and not ref.sub(
                    cert.A.normalize({(z, square): Fraction(1)}), {(z, ()): Fraction(1)}):
                seen.add(z)
                todo.append(z)
                reds[z] = ('E', [(1, square)], 'free double crossing')
    return reds


def solved_families(directory, fams):
    """`--states-only`: the indices of the families of the covering whose witnesses the files
    `families_NNN.json` of `directory` hold."""
    import re
    index = {json.dumps([list(x) for x in family_header(f)]): i
             for i, (_, f, _) in enumerate(fams)}
    solved = []
    for name in sorted(os.listdir(directory)):
        if re.fullmatch(r'families_\d{3}\.json', name):
            with open(os.path.join(directory, name)) as f:
                for w in json.load(f)['families']:
                    key = json.dumps([list(w['blocks']), list(w['strands'])])
                    if key not in index:
                        raise SystemExit('%s: a family that is not in the covering' % name)
                    solved.append(index[key])
    return solved


def write_case(path, directory, jobs=1, chunk=4, limit=0, states_only=False, keep=None):
    """`--json-dir`: the data folder of a case, from family witnesses.  A state that no solved
    family covers gets a witness of its own, or, in the cup class, a reduction to the first
    state of the complex (`cup_reductions`).  With `states_only` the families are not solved:
    the files `families_NNN.json` of the folder are kept, and the rest is written for them.
    For `keep` see `solve_families`."""
    t0 = time.time()
    cert, allst, cup, fams = _case(path)
    source = os.path.basename(path)
    # first, so that a case without them fails before the long computation
    facs = hm.factorizations(cert)
    hm.check_factorizations(facs)
    if states_only:
        solved = solved_families(directory, fams)
        print('%d of %d families in the files of %s' % (len(solved), len(fams), directory),
              flush=True)
    else:
        solved = solve_families(path, directory, fams, source, jobs, chunk, limit, keep)
    covered = set()
    for i in solved:
        covered |= set(fams[i][1].states(allst))
    rest = [y for y in allst if y not in covered]
    reds = cup_reductions(cert, cup, rest)
    rest = [y for y in rest if y not in reds]
    print('%d of %d families solved: %d of %d states; of the other %d states (%d in the cup '
          'class), reductions for %d and witnesses at %d' % (
              len(solved), len(fams), len(covered), len(allst), len(rest) + len(reds),
              len([y for y in list(reds) + rest if y in cup]), len(reds), len(rest)),
          flush=True)
    work = [(path, y, False, False, cert.rational) for y in rest]
    results = list(hm.run_tasks(hm._worker, work, jobs))
    for res in results:
        print('witness: %-55s %-10s %6.1fs' % (res['state'], res['kind'], res['seconds']),
              flush=True)
        if res['kind'] == 'error':
            raise SystemExit('no witness at the state %s: use scripts/klrw_homotopy.py with '
                             '--reduce for this case' % res['state'])
    os.makedirs(directory, exist_ok=True)
    for j in range(0, len(results), 15):
        hm.write_json(os.path.join(directory, 'states_%03d.json' % (j // 15)), source,
                      results[j:j + 15], 'boundaries')
    hm.write_factorizations(os.path.join(directory, 'factorizations.json'), facs)
    hm.write_reductions(os.path.join(directory, 'reductions.json'), reds)
    print('total %.1fs' % (time.time() - t0), flush=True)


def kept_family(name, fam):
    """`--keep-families`: whether the file `name` holds a witness of the family `fam`, from
    an earlier run."""
    if not os.path.exists(name):
        return False
    with open(name) as f:
        w = json.load(f)
    if [list(w['blocks']), list(w['strands'])] != [list(x) for x in family_header(fam)]:
        raise SystemExit('%s: the witness of another family' % name)
    return True


def solve_families(path, directory, fams, source, jobs, chunk, limit, keep=None):
    """Solve the families of the covering in `jobs` processes and write `families_NNN.json`
    for those that have a homotopy; returns their indices.  Each family is solved in a
    process of its own (`hm.run_tasks`), which writes the witness to a file.  With a folder
    `keep` these files are written there and stay, and a family whose file is there is not
    solved again: a run that was interrupted goes on from where it was."""
    import shutil
    import tempfile
    spill = keep or tempfile.mkdtemp(prefix='klrw_families_')
    os.makedirs(spill, exist_ok=True)
    files = [os.path.join(spill, 'family_%d.json' % i) for i in range(len(fams))]
    kept = [i for i, (_, fam, _) in enumerate(fams) if keep and kept_family(files[i], fam)]
    if kept:
        print('%d families kept from %s' % (len(kept), keep), flush=True)
    options = (FamilySolver.full_slices, FamilySolver.progress)
    tasks = [(path, i, files[i], limit, options) for i in range(len(fams)) if i not in kept]
    solved = list(kept)
    # a family is reported when it and those before it are solved
    for rec in hm.run_tasks(_family_worker, tasks, jobs):
        ok = 'failure' not in rec
        print('family %d: %-45s rows %5d  %s' % (
            rec['index'], rec['family'], rec['rows'],
            ('%7.1fs' % rec['seconds']) if ok else 'NO homotopy: %s' % rec['failure']),
            flush=True)
        if ok:
            solved.append(rec['index'])
    solved.sort()
    # the witnesses of the families are written before the single states are solved, so that
    # they are not lost if that step fails
    os.makedirs(directory, exist_ok=True)
    for j in range(0, len(solved), chunk):
        ws = []
        for i in solved[j:j + chunk]:
            with open(files[i]) as f:
                ws.append(json.load(f))
        with open(os.path.join(directory, 'families_%03d.json' % (j // chunk)), 'w') as f:
            json.dump(dict(source=source, families=ws), f, separators=(',', ':'))
            f.write('\n')
    if not keep:
        shutil.rmtree(spill)
    return solved


# ---------------------------------------------------------------------------------------------
# Lean modules that check the data (`--lean-prefix`)
# ---------------------------------------------------------------------------------------------

def lean_families_module(prefix, title, j, digest, cert=None, namespace=None, check=None):
    """The Lean module that reads `families_NNN.json` and checks its witnesses, with the
    command `klrw_families` of `KLRW/Certificate/Command.lean`.  For `cert`, `namespace` and
    `check` see `klrw_homotopy.lean_names`."""
    name, data = 'Families%03d' % j, 'families_%03d.json' % j
    cert, namespace, check = hm.lean_names(prefix, cert, namespace, check)
    return hm.LEAN_HEADER + """
public import KLRW.Certificate.Command
public import {cert}
meta import KLRW.Certificate.Command
meta import {cert}

/-! # Exactness of the certificate for {title} at the families of `{data}`

GENERATED FILE, do not edit: produced by `scripts/klrw_families.py`. The command
`klrw_families` (`KLRW/Certificate/Command.lean`) reads the family witnesses of the file
`{data}`, next to this file: one contracting homotopy for each family of states
(`KLRW/Certificate/Family.lean`). It lists the states of the families (`states`, `acyclic`) and
checks the witnesses in compiled code (`native_decide`): **the theorem `hasWitnessesAtStates`
of this file depends on an axiom that `native_decide` adds for it**, that is, on the
correctness of the Lean compiler.

Lake does not track the data file. Its SHA-256 hash at the time of generation is recorded here,
so that this module is rebuilt when the data is regenerated:
`{digest}`
-/

@[expose] public section

namespace {namespace}.{name}

klrw_families "{data}" for {check}

end {namespace}.{name}
""".format(namespace=namespace, title=title, name=name, data=data, digest=digest,
           cert=cert, check=check)



def lean_resolution_module(prefix, title, nverts, nred, first_state, names, counts, digests,
                           cert=None, namespace=None, check=None, state=None):
    """The Lean module that assembles the checks into the projective resolution, with the
    command `klrw_resolution` of `KLRW/Certificate/Command.lean`.  For `cert`, `namespace` and
    `check` see `klrw_homotopy.lean_names`.  `state` is the name of a definition of the first
    state in the module of the certificate; without it the module defines `cupState`."""
    of_cert = '' if cert in (None, prefix) else ' of `%s`' % cert
    cert, namespace, check = hm.lean_names(prefix, cert, namespace, check)
    define_state = '' if state else (
        '\n/-- The state of the first summand of the certificate. -/\n'
        'def cupState : List (StrandData (Fin %d) %d) :=\n  %s\n'
        % (nverts, nred, hm.lean_state(first_state)))
    state = hm.lean_short_name(namespace, state or 'cupState')
    command = 'klrw_resolution for %s at %s' % (check, state)
    if len(command) > 100:
        command = command.replace(' at ', '\n  at ')
    mods = ['%s.%s' % (prefix, n) for n in names]
    chunks = hm.c2l.wrap('  from [' + ', '.join(names) + ']')
    return hm.LEAN_HEADER + """
{imports}
meta import KLRW.Certificate.Command
meta import {cert}
{meta_imports}

/-! # The projective resolution of the certificate for {title}, from family witnesses

GENERATED FILE, do not edit: produced by `scripts/klrw_families.py`.

The certificate `cert`{of_cert}
passes `RawCertificate.check` (`check_cert`), so it is a complex of projective left modules
over the KLRW algebra `A`. The command `klrw_resolution`
(`KLRW/Certificate/Command.lean`) shows here that this complex is a projective resolution of
`A e_X / A f A e_X`, where `X` is the object of the first summand (`cupObject`) and `f` is the
violated idempotent: the left ideal generated by `e_X` in the quotient of `A` by the two-sided
ideal of `f`. The theorem is `exists_projectiveResolution`: there is a projective resolution of
this module whose complex is the complex of the certificate.

There are {nstates} states. The modules `Families000`, ... check {nfam} family witnesses, one
contracting homotopy for all states of a family (`KLRW/Certificate/Family.lean`). The modules
`States000`, ... check witnesses at {nsingle} single states (contracting homotopies, or
comparisons with the Koszul complex).
{reductions}

The command evaluates its checks in compiled code (`native_decide`): `checkDegreeZero` (with the
factorizations of `factorizations.json`), the chain of reductions, the test that the states of
the families and of the witnesses are all the states, and, where they apply, the tests of the
offsets and of minimality. **So `isExactAt_cert`, `projectiveResolution`,
`exists_projectiveResolution` and the theorems on base change, unit parameters, grading and
minimality that the
command declares (the docstring of `klrw_resolution` lists them) depend on the axioms that
`native_decide` adds for these evaluations and for the checks of the certificate and of the
witnesses**, that is, on the correctness of the Lean compiler.

Lake does not track the data files. The SHA-256 hashes of `factorizations.json` and of
`reductions.json` at the time of generation are recorded here, so that this module is rebuilt
when the data is regenerated:
`{digest_fac}`
`{digest_red}`
-/

@[expose] public section

namespace {namespace}

open KLRW
{define_state}
{command}
{chunks}
  with "reductions.json" "factorizations.json"

end {namespace}
""".format(namespace=namespace, title=title, define_state=define_state, command=command,
           imports='\n'.join('public import ' + m for m in mods),
           meta_imports='\n'.join('meta import ' + m for m in mods),
           nstates=counts[0], nfam=counts[1],
           nsingle=counts[2], chunks=chunks, digest_fac=digests[0], digest_red=digests[1],
           reductions=(
               'The file `reductions.json` is empty: every state is in a family or has a '
               'witness.' if not counts[3] else
               'The file `reductions.json` reduces %d more states of the cup class to the '
               'first state,\neach by a double crossing that is the identity.' % counts[3]),
           cert=cert, check=check, of_cert=of_cert)


def short_title(title):
    """The title for the headings of the generated modules, which have room for 22 characters."""
    return title if len(title) <= 22 else 'this case'


def check_line_lengths(texts):
    """Stop if a generated module (`texts`: name -> text) has a line of more than 100 characters:
    the `import` and `namespace` lines grow with the names and cannot be broken."""
    for name, text in texts.items():
        for ln in text.split('\n'):
            if len(ln) > 100:
                raise SystemExit('%s would have a line of more than 100 characters, use shorter '
                                 'names: %s' % (name, ln))


def check_module_names(prefix, title, nverts, cert, cert_module=None, namespace=None,
                       check=None, state=None):
    """Stop if the names of `--lean-prefix` and of the options after it are too long for the
    generated modules.  This runs before the solve; the modules are made up, with no data."""
    title, where, digest = short_title(title), (cert_module, namespace, check), '0' * 64
    nred = sum(1 for d in cert.states[0] if d[0] == 'r')
    check_line_lengths({
        'Families000.lean': lean_families_module(prefix, title, 0, digest, *where),
        'States000.lean': hm.lean_states_module(prefix, title, 0, digest, *where),
        'Resolution.lean': lean_resolution_module(
            prefix, title, nverts, nred, cert.states[0], ['Families000', 'States000'],
            (0, 0, 0, 0), (digest, digest), *where, state=state)})


def write_lean_modules(directory, prefix, title, nverts, cert, cert_module=None,
                       namespace=None, check=None, state=None):
    """`--lean-prefix`: write `FamiliesNNN.lean` and `StatesNNN.lean` for the data files of
    `directory`, and `Resolution.lean`, so that Lake checks the files in parallel."""
    import re
    title = short_title(title)
    where = (cert_module, namespace, check)
    texts, names, nfam, nsingle = {}, [], 0, 0
    for name in sorted(os.listdir(directory)):
        m = re.fullmatch(r'(families|states)_(\d{3})\.json', name)
        if re.fullmatch(r'(Families|States)\d{3}\.lean', name):
            os.remove(os.path.join(directory, name))
        if not m:
            continue
        path, j = os.path.join(directory, name), int(m.group(2))
        with open(path) as f:
            data = json.load(f)
        if m.group(1) == 'families':
            nfam += len(data['families'])
            names.append('Families%03d' % j)
            texts[names[-1] + '.lean'] = lean_families_module(
                prefix, title, j, hm.file_digest(path), *where)
        else:
            nsingle += len(data['states'])
            names.append('States%03d' % j)
            texts[names[-1] + '.lean'] = hm.lean_states_module(
                prefix, title, j, hm.file_digest(path), *where)
    digests = [hm.file_digest(os.path.join(directory, name))
               for name in ('factorizations.json', 'reductions.json')]
    nred = sum(1 for d in cert.states[0] if d[0] == 'r')
    with open(os.path.join(directory, 'reductions.json')) as f:
        nreduced = len(json.load(f)['reductions'])
    texts['Resolution.lean'] = lean_resolution_module(
        prefix, title, nverts, nred, cert.states[0], names,
        (len(hm.all_states(cert.states[0])), nfam, nsingle, nreduced), digests, *where,
        state=state)
    check_line_lengths(texts)
    for name, text in texts.items():
        with open(os.path.join(directory, name), 'w') as f:
            f.write(text)
    print('modules for %d files of family witnesses and of witnesses (%d families, %d states)'
          % (len(names), nfam, nsingle))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('complex', nargs='?')
    ap.add_argument('--json-dir', help='write the data folder of the case: families_NNN.json, '
                    'states_NNN.json, factorizations.json and reductions.json')
    ap.add_argument('--jobs', type=int, default=1, help='processes, with --json-dir')
    ap.add_argument('--chunk', type=int, default=4, help='families in a file, with --json-dir')
    ap.add_argument('--family-time-limit', type=int, default=0, metavar='SECONDS',
                    help='with --json-dir: give up a family after this time, and compute '
                    'witnesses at its states instead (default: no limit)')
    ap.add_argument('--keep-families', metavar='FOLDER', help='with --json-dir: keep the '
                    'witness of each solved family in a file of this folder, and do not solve '
                    'a family whose file is there (to go on after an interrupted run)')
    ap.add_argument('--lean-prefix', help='with --json-dir: also write there the Lean modules '
                    'that check the data, one for each data file and `Resolution.lean`; the '
                    'prefix is the module of the folder, e.g. KLRW.Certificate.Sl5Omega2')
    ap.add_argument('--lean-cert', metavar='MODULE', help='with --lean-prefix: the Lean module '
                    'of the certificate (`cert`, `check_cert`), if it is not the prefix')
    ap.add_argument('--lean-namespace', metavar='NAME', help='with --lean-prefix: the '
                    'namespace of the declarations of the generated modules (default: the '
                    'prefix)')
    ap.add_argument('--lean-check', metavar='NAME', help='with --lean-prefix: the proof of '
                    'the check of the certificate (default: `check_cert`, of the module of '
                    'the certificate)')
    ap.add_argument('--lean-state', metavar='NAME', help='with --lean-prefix: a definition '
                    'of the first state in the module of the certificate (default: '
                    '`Resolution.lean` defines `cupState`)')
    ap.add_argument('--states-only', action='store_true', help='with --json-dir: keep the '
                    'files families_NNN.json of the folder, solve no family, and write the '
                    'rest of the folder for them')
    ap.add_argument('--modules-only', action='store_true', help='with --json-dir and '
                    '--lean-prefix: compute nothing, write the Lean modules for the data that '
                    'the folder already holds')
    ap.add_argument('--lean-title', help='the case, for the docstrings, e.g. "`sl₄`, `ω₂`"')
    ap.add_argument('--lean-vertices', type=int, help='number of vertices of the Dynkin diagram '
                    '(default: the largest colour of the first state)')
    ap.add_argument('--summary', default=None)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--stop', type=int, default=None)
    ap.add_argument('--validate', type=int, default=2)
    ap.add_argument('--present', type=int, default=0)
    ap.add_argument('--stored', default=None)
    ap.add_argument('--list', action='store_true')
    ap.add_argument('--conormal', action='store_true',
                    help='solve in the conormal basis at each state (slower; a cross-check)')
    ap.add_argument('--progress', type=int, default=0, metavar='N',
                    help='print a line to stderr every N generators of a solve')
    ap.add_argument('--full-slices', action='store_true',
                    help='solve on slices with all monomials in the dots among the unknowns, '
                         'not by the number of dots (slower; a cross-check)')
    ap.add_argument('--out', default=None)
    ap.add_argument('--certificate', default=None, metavar='FILE.json',
                    help='write the witnesses of the solved families for the Lean check')
    args = ap.parse_args()
    FamilySolver.full_slices = args.full_slices
    FamilySolver.progress = args.progress
    if args.summary:
        return summarize(args.summary, args.stored)
    if not args.complex:
        ap.error('give the export of a complex, or --summary FILE.jsonl')
    if args.present and not args.stored:
        ap.error('--present needs --stored GLOB')
    if (args.lean_prefix or args.modules_only) and not (args.json_dir and args.lean_prefix):
        ap.error('--lean-prefix and --modules-only need --json-dir and --lean-prefix')
    if args.json_dir:
        if args.lean_prefix:
            cert = hm.Certificate(args.complex)
            nverts = args.lean_vertices or max(d[1] for d in cert.states[0] if d[0] == 'b')
            modules = (args.lean_prefix, args.lean_title or args.lean_prefix.split('.')[-1],
                       nverts, cert, args.lean_cert, args.lean_namespace, args.lean_check,
                       args.lean_state)
            check_module_names(*modules)
        if not args.modules_only:
            write_case(args.complex, args.json_dir, args.jobs, args.chunk,
                       args.family_time_limit, args.states_only, args.keep_families)
        if args.lean_prefix:
            write_lean_modules(args.json_dir, *modules)
        return
    out = open(args.out, 'a') if args.out else None

    def emit(rec):
        print(json.dumps(rec), flush=True)
        if out:
            out.write(json.dumps(rec) + '\n')
            out.flush()

    cert = hm.Certificate(args.complex)
    allst = hm.all_states(cert.states[0])
    cup = hm.cup_class(cert, cert.states[0])
    fams = leaves(cert, cup)
    memb = [set(f.states(allst)) for _, f, _ in fams]
    covered = set().union(*memb)
    emit(dict(kind='covering', summands=cert.size, states=len(allst), cup=len(cup),
              families=len(fams), units=sum(u for _, _, u in fams),
              rows=sum(u for _, _, u in fams) * cert.size,
              covered=len(covered), cup_in_families=len(covered & cup),
              uncovered_noncup=len(set(allst) - cup - covered),
              family_states=[len(s) for s in memb]))
    if args.list:
        for i, (side, f, u) in enumerate(fams):
            print(i, side, f.name(), u, len(memb[i]))
        return
    rnd = random.Random(7)
    witnesses = []
    for i, (side, fam, u) in enumerate(fams):
        if i < args.start or (args.stop is not None and i >= args.stop):
            continue
        sts = sorted(memb[i])
        fs = FamilySolver(cert, fam)
        assert len(fs.gens) == u * cert.size, (len(fs.gens), u)
        r = fs.solve_conormal() if args.conormal else fs.solve()
        rec = dict(kind='family', index=i, family=fam.name(), side=side, states=len(sts),
                   units=u, distinct_generator_states=len({g[2] for g in fs.gens}))
        rec.update(r)
        if 'failure' in r:
            emit(rec)
            continue
        rec.update(fs.sizes())
        if args.certificate:
            witnesses.append(fs.witness_json())
        rec['row_check'] = list(check_family_rows(fs))
        k = args.validate
        val = sts if (k < 0 or len(sts) <= k) else rnd.sample(sts, k)
        vals = [fs.validate(y) for y in val]
        rec['validated'] = [v['state'] for v in vals]
        rec['validation_failures'] = sum(v['failures'] for v in vals)
        rec['round_trip_failures'] = sum(v['round_trip_failures'] for v in vals)
        rec['validation_seconds'] = round(sum(v['seconds'] for v in vals), 2)
        emit(rec)
    if args.certificate:
        with open(args.certificate, 'w') as f:
            json.dump(dict(source=os.path.basename(args.complex), families=witnesses), f,
                      separators=(',', ':'))
            f.write('\n')
    if args.present:
        st = []
        for f in sorted(glob.glob(args.stored)):
            st += [dict(strands=s['strands']) for s in json.load(open(f))['states']
                   if s['kind'] == 'homotopy']
        for s in rnd.sample(st, min(args.present, len(st))):
            y = from_strands(s['strands'])
            t0 = time.time()
            sc = hm.StateComplex(cert, y)
            h, fail = sc.homotopy_series()
            assert fail is None
            sc.verify_homotopy(h)
            secs = time.time() - t0
            chk = check_state_rows(sc, h)
            emit(dict(kind='present', state=state_name(y), rows=len(sc.basis),
                      h_terms=sum(len(x) for x in h.values()),
                      boundary_terms=sum(len(x) for x in sc.D.values()),
                      seconds=round(secs, 2), row_check=list(chk)))


if __name__ == '__main__':
    main()
