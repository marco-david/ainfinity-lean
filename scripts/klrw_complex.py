#!/usr/bin/env python3
"""Compute a complex of projective modules over a KLRW algebra that should resolve the cup
module of a state, and write it in the format of the exports of `klrw_project` (see
`KLRW/Certificate/Export.lean`), for the Lean commands of `KLRW/Certificate/Command.lean`.

Nothing here is trusted, and nothing here proves that the output is a resolution: Lean checks
that it is a complex (`klrw_certificate`) and that it is a projective resolution
(`klrw_resolve`).  If the output is not exact, the solver `scripts/klrw_homotopy.py` finds no
witness at some state and says so.

Usage:
    python3 -I scripts/klrw_complex.py --case A2_w1 --state "W1 V1 V2 W2" --out FILE.json

`--case` is the Dynkin diagram and a name for the weight, as in the exports: `A2_w1` is type
`A`, rank 2 (types `A`, `D` and `E`, Bourbaki labels).  The general method requires the weight,
if the name has the form `_wK`, to be the label of the first red strand; the linear strand does
not look at it.
`--state` is the state `X` of the summand in degree 0, in the syntax of the exports: `Wc` is a
red strand labeled by the fundamental weight `c`, and `Vc` a black strand of colour `c`.
Standard library only; the algebra is the reference implementation
`scripts/klrw_reference_check.py` at parameters 1.

Methods.  `linear`: the linear strand (`linear_strand`), for states in which every colour occurs
at most twice and the strands have at most `--max-states` arrangements (defaults in
`linear_scope`).  `brane`: the general, slow method of `scripts/klrw_brane.py`, for cup states
of minuscule weights; its summands carry a field `offset`, and it cancels contractible pairs
unless `--no-cancel` is given.  `auto` (default): the linear strand, and the general method if
the linear strand does not apply; the reason is printed.

Conventions: as in the exports ("products first-then, dots at the source, a component `a -> b`
is right multiplication `P_a -> P_b`"); an element is a list of terms, each a coefficient,
dots at the left state and a word of crossings.
"""
import argparse
import itertools
import math
import os
import re
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402
import klrw_homotopy as hm  # noqa: E402
from klrw_export import (  # noqa: E402
    CONVENTIONS, export_data, state_str, term_json, write_json)


def basis_of_degree(alg, y, z, deg):
    """The words `y^e psi_w` from `y` to `z` (time order) of degree `deg`."""
    return [ops for ops, d in hm.hom_basis(alg, y, z, deg) if d == deg]


def normal_form(alg, elt):
    """The normal form of an element with one source state, as `{word: integer}`."""
    out = {}
    for (_, ops), c in alg.A.normalize(elt).items():
        assert Fraction(c).denominator == 1, 'non-integer coefficient'
        out[ops] = int(c)
    return out


def pairs(y):
    """The positions `k` with two black strands of the same colour at `k` and `k + 1`."""
    return [k for k in range(len(y) - 1) if y[k][0] == 'b' and y[k] == y[k + 1]]


def idempotent(alg, y):
    """The idempotent of the state `y`: the product over its pairs of "a dot on the first
    strand, then the crossing of the pair"; the identity if there is no pair."""
    ks = pairs(y)
    ops = tuple(('d', k) for k in ks) + tuple(('c', k) for k in ks)
    return alg.A.normalize({(y, ops): Fraction(1)})


def poly_mul(f, g):
    """The product of two polynomials `{exponents: integer}`."""
    out = defaultdict(int)
    for e1, c1 in f.items():
        for e2, c2 in g.items():
            out[hm.mono_add(e1, e2)] += c1 * c2
    return dict(out)


def pair_products(n, ks, total):
    """The products of degree `total` of powers of the sum and of the product of the dots at `k`
    and `k + 1`, for the pairs `k` in `ks`, as polynomials `{exponents of n strands: integer}`."""
    out = []
    for parts in itertools.product(range(total + 1), repeat=2 * len(ks)):
        if sum(parts[::2]) + 2 * sum(parts[1::2]) != total:
            continue
        poly = {(0,) * n: 1}
        for k, sums, prods in zip(ks, parts[::2], parts[1::2]):
            first, second = hm.unit(n, k), hm.unit(n, k + 1)
            factors = [{first: 1, second: 1}] * sums + [{hm.mono_add(first, second): 1}] * prods
            for factor in factors:
                poly = poly_mul(poly, factor)
        out.append(poly)
    return out


def dots_mul(poly, elt):
    """The product of a polynomial in the dots at the source and of an element in normal form
    (`{word: integer}`, the dots first and in the order of their positions)."""
    out = defaultdict(int)
    for e, c1 in poly.items():
        dots = hm.mono_dots(e)
        for ops, c2 in elt.items():
            nd = sum(1 for op in ops if op[0] == 'd')
            new = sorted([op[1] for op in ops[:nd]] + dots)
            out[tuple(('d', p) for p in new) + tuple(ops[nd:])] += c1 * c2
    return {ops: c for ops, c in out.items() if c}


class Summands:
    """The candidates for the summands of the complex at the state `x`.

    A crossing is "free" if it is invertible: two black strands of different colours that are not
    adjacent, or a black strand `i` and a red strand whose label pairs to 0 with `i`.  States in
    one class under free crossings have isomorphic projectives `A e_Y`.  A "pair" of a state is
    two neighbouring black strands of the same colour; the crossing of a pair has degree -2, and
    "a dot on the first strand, then the crossing" is an idempotent of degree 0.  The candidate of
    a class is the module `A g_Y`, shifted by the number of pairs of `Y`, where `Y` is a state
    with the largest number of pairs in the class and `g_Y` is the product of these idempotents
    over the pairs of `Y` (`g_Y = e_Y` if there is no pair).

    A class is used only if the endomorphisms of its candidate of degree at most 0 are the
    multiples of the identity (it is then indecomposable), and of candidates that are isomorphic
    (there are morphisms of degree 0 both ways whose product is the identity) only one is used.
    When no colour is repeated, this is one state for each class.

    `rep` gives, for every
    state, a state with the largest number of pairs in its class under free crossings; `g` its
    idempotent; `local` lists the classes (by these states) whose candidate has only the
    multiples of the identity as endomorphisms of degree at most 0; `reps` has one of them for
    each class of isomorphic candidates, and `iso` gives it; `violated` is the set of the
    `reps` that are summands of projectives of violated states."""

    def __init__(self, alg, x):
        self.alg, self.x = alg, x
        self.cache, self.gens, self.sym = {}, {}, {}
        states = hm.all_states(x)
        self.rep = {}
        for y in states:
            if y not in self.rep:
                cls = hm.cup_class(alg, y)
                most = max(len(pairs(z)) for z in cls)
                least = min(z for z in cls if len(pairs(z)) == most)
                for z in cls:
                    self.rep[z] = least
        classes = sorted(set(self.rep.values()))
        self.type_of = {y: i for i, y in enumerate(classes)}
        self.g = {y: idempotent(alg, y) for y in classes}
        self.g[x] = {(x, ()): Fraction(1)}
        self.local = [y for y in classes if self.is_local(y)]
        self.reps, self.iso = [], {}
        for y in self.local:
            self.iso[y] = next((z for z in self.reps if self.isomorphic(y, z)), y)
            if self.iso[y] == y:
                self.reps.append(y)
        reached = self.summands_of_violated(states)
        self.violated = {self.iso[y] for y in self.local if y in reached}

    def generators(self, y, z, max_deg):
        """Generators of `g_y A g_z` of degree at most `max_deg`, as a module over the
        polynomials in the dots of `y` that are symmetric in the two dots of every pair of `y`:
        the elements `g_y ; x^e ; psi_w ; g_z` for the crossing words `w` from `y` to `z` and a
        dot or none on the first strand of every pair of `y`.  A list of pairs of a degree and
        an element `{word: integer}` in normal form."""
        alg, A = self.alg, self.alg.A
        ks = pairs(y)
        out = []
        for w in alg.words.basis(z, y):
            dw = alg.word_degree(y, w)
            for eps in itertools.product((0, 1), repeat=len(ks)):
                deg = dw + 2 * sum(eps)
                if deg > max_deg:
                    continue
                key = (y, z, w, eps)
                if key not in self.gens:
                    dots = tuple(('d', k) for k, e in zip(ks, eps) if e)
                    ops = dots + tuple(('c', k) for k in w)
                    self.gens[key] = normal_form(
                        alg, A.mul(A.mul(self.g[y], {(y, ops): Fraction(1)}), self.g[z]))
                if self.gens[key]:
                    out.append((deg, self.gens[key]))
        return out

    def symmetric(self, y, deg):
        """A basis of the polynomials of degree `deg` in the dots of `y` that are symmetric in
        the two dots of every pair: the products of a monomial in the other dots and of powers
        of the sum and of the product of the two dots of each pair.  A list of polynomials
        `{exponents: integer}`."""
        if (y, deg) not in self.sym:
            ks = pairs(y)
            free = [p for p, d in enumerate(y) if d[0] == 'b' and p not in ks
                    and p - 1 not in ks]
            # the order of this list decides the echelon form in `lattice`, and so the output
            products = [pair_products(len(y), ks, total) for total in range(deg + 1)]
            self.sym[(y, deg)] = [poly_mul({mono: 1}, p) for total in range(deg + 1)
                                  for mono in hm.monomials(free, len(y), deg - total)
                                  for p in products[total]]
        return self.sym[(y, deg)]

    def lattice(self, y, z, deg):
        """A basis of the lattice `g_y A_deg g_z`, as a list of `{word: integer}`."""
        cols = [dots_mul(poly, elt) for d, elt in self.generators(y, z, deg)
                if (deg - d) % 2 == 0 for poly in self.symmetric(y, (deg - d) // 2)]
        solver = hm.IntSolver(cols)
        return [dict(solver.L[j]) for _, j in solver.pivots]

    def is_local(self, y):
        """`g_y A_d g_y` is 0 for `d < 0` and of rank 1 for `d = 0`."""
        gens = self.generators(y, y, 0)
        return all(d == 0 for d, _ in gens) and hm.IntSolver([e for _, e in gens]).rank == 1

    def isomorphic(self, y, z):
        """The summands of `y` and `z` are isomorphic: there are morphisms of degree 0 both
        ways whose product is the identity `g_y`."""
        d = self.shift(y) - self.shift(z)
        us = self.lattice(y, z, d)
        vs = self.lattice(z, y, -d) if us else []
        g = normal_form(self.alg, self.g[y])
        word = min(g)
        A, found = self.alg.A, 0
        for u in us:
            for v in vs:
                uv = normal_form(self.alg, A.mul(scaled(u, y), scaled(v, z)))
                n, r = divmod(uv.get(word, 0), g[word])
                assert r == 0 and uv == {w: n * c for w, c in g.items() if n}, 'not local'
                found = math.gcd(found, n)
        return found == 1

    def shift(self, y):
        """The summand of the state `y` is `A g_y` shifted by the number of pairs of `y`."""
        return len(pairs(y)) if y != self.x else 0

    def hom(self, y, z):
        """A basis of the morphisms of degree 1 from the summand of `y` to that of `z`: of the
        lattice `g_y A_d g_z` with `d = 1 + shift y - shift z`, as a list of `{word: integer}`."""
        if (y, z) not in self.cache:
            deg = 1 + self.shift(y) - self.shift(z)
            if not pairs(y) and not pairs(z):
                self.cache[(y, z)] = [{ops: 1} for ops in basis_of_degree(self.alg, y, z, deg)]
            else:
                self.cache[(y, z)] = self.lattice(y, z, deg)
        return self.cache[(y, z)]

    def summands_of_violated(self, states):
        """The states reached from the violated states by free crossings and by the moves
        `i s i -> i i s, s i i` for a strand `s` whose crossing with the colour `i` has
        degree 1: `A e_(i s i)` is the sum of the candidates of `i i s` and of `s i i`."""
        alg = self.alg
        seen = {z for z in states if hm.is_violated(z)}
        todo = list(seen)
        while todo:
            y = todo.pop()
            new = []
            for k in range(len(y) - 1):
                if alg.cross_degree(y, k) == 0 and hm.cross_state(y, k) != y:
                    new.append(hm.cross_state(y, k))
                if (k + 2 < len(y) and y[k] == y[k + 2] and y[k][0] == 'b'
                        and alg.cross_degree(y, k) == 1):
                    new.append(hm.cross_state(y, k))
                    new.append(hm.cross_state(y, k + 1))
            for z in new:
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        return seen


def scaled(elt, y):
    """`{word: integer}` as an element of the reference algebra with source `y`."""
    return {(y, ops): Fraction(v) for ops, v in elt.items()}


def kernel_basis(sm, y, level, out):
    """A basis of the lattice of families `(z_a)`, `a` in `level` (pairs of an index and a
    state), of morphisms of degree 1 from the summand of `y` to the summand `a` with
    `sum_a z_a ; d_ab = 0` for all `b`, where `out[a]` lists the components `(b, d_ab)`: a
    list of `{a: {word: integer}}`."""
    alg = sm.alg
    cols, labels = [], []
    for a, xa in level:
        for elt in sm.hom(y, xa):
            col = defaultdict(int)
            for b, d in out[a]:
                for word, c in normal_form(alg, alg.A.mul(scaled(elt, y), d)).items():
                    col[(b, word)] += c
            cols.append({k: c for k, c in col.items() if c})
            labels.append((a, elt))
    families = []
    for vec in hm.IntSolver(cols).kernel() if cols else []:
        z = defaultdict(lambda: defaultdict(int))
        for j, c in vec.items():
            a, elt = labels[j]
            for ops, v in elt.items():
                z[a][ops] += c * v
        families.append({a: {ops: v for ops, v in e.items() if v} for a, e in z.items()})
    return families


class OutOfScope(Exception):
    """The linear strand does not apply to the state (the message says why)."""


def linear_strand(alg, x, log=print):
    """The linear strand at the state `x`: its summands `(state, h)` (the summand is `A e_x`
    for `h = 0` and the candidate of the state otherwise), its components
    `{(src, tgt): {word: integer}}`, and the candidates (`Summands`).

    `P_0 = A e_x`.  The summands of `P_1` are a basis of the morphisms of degree 1 to `P_0` from
    each candidate that is a summand of the projective of a violated state
    (`Summands.summands_of_violated`).  The summands of `P_(n+1)` are a basis of the families
    `(z_a)`, `a` in `P_n`, of morphisms of degree 1 from a candidate to the summands of `P_n` with
    `sum_a z_a ; d_ab = 0` for all `b` (`kernel_basis`); the component from the new summand to `a`
    is `z_a`.  The process stops when there are no solutions.  Degrees are counted with the
    shifts: a morphism of degree 1 from the candidate of `Y` to that of `Z` is an element of
    `g_Y A_d g_Z` with `d = 1 + pairs(Y) - pairs(Z)`.

    One expects a resolution when the candidates are all the indecomposable projectives that
    occur, there are no morphisms of degree 0 or less between different ones, the candidates of
    violated states are found, and the kernels, that of `P_0 -> L` included, are generated in
    degree 1 (the module `L` has a linear resolution).  None of this is proved here.

    Raises `OutOfScope` if the endomorphisms of `A e_x` of degree at most 0 are more than the
    multiples of the identity (for example if `x` has a pair), if the module is zero, or if the
    process has not stopped after `4 m` steps for `m` strands."""
    sm = Summands(alg, x)
    if sm.rep[x] not in sm.local or pairs(sm.rep[x]):
        raise OutOfScope('the projective of the state has endomorphisms of degree at most 0 '
                         'other than the multiples of the identity (for example, it is '
                         'decomposable): this is not treated')
    if sm.iso[sm.rep[x]] in sm.violated:
        raise OutOfScope('the module is zero: the projective of the state is a summand of the '
                         'projective of a violated state')
    summands, comps = [(x, 0)], {}
    for y in sm.reps:
        if y in sm.violated:
            for elt in sm.hom(y, x):
                comps[(len(summands), 0)] = normal_form(alg, scaled(elt, y))
                summands.append((y, 1))
    n = 1
    while any(h == n for _, h in summands):
        log('degree %d: %d summands' % (n, sum(1 for _, h in summands if h == n)))
        if n > 4 * len(x):
            raise OutOfScope('the linear strand has not stopped in degree %d: giving up' % n)
        level = [(a, st) for a, (st, h) in enumerate(summands) if h == n]
        out = defaultdict(list)
        for (a, b), d in comps.items():
            if summands[a][1] == n:
                out[a].append((b, scaled(d, summands[a][0])))
        for y in sm.reps:
            for family in kernel_basis(sm, y, level, out):
                for a, elt in family.items():
                    comps[(len(summands), a)] = elt
                summands.append((y, n + 1))
        n += 1
    return summands, comps, sm


def export_json(case, reds, summands, comps, sm):
    """The complex in the format of the exports of `klrw_project`; `reds` are the tokens of the
    red strands, from the left, and the type of a summand is the number of its class."""
    return {
        'source': 'scripts/klrw_complex.py (linear strand, generated in degree 1)',
        'case': case,
        'conventions': CONVENTIONS,
        'summands': [{'id': i, 'type': sm.type_of[sm.rep[st]], 'h': h,
                      'state': state_str(reds, st),
                      'idempotent': [term_json(reds, st, ops, c)
                                     for (_, ops), c in sorted(sm.g[st].items())]}
                     for i, (st, h) in enumerate(summands)],
        'differential': [{'src': a, 'tgt': b,
                          'element': [term_json(reds, summands[a][0], ops, c)
                                      for ops, c in sorted(elt.items())]}
                         for (a, b), elt in sorted(comps.items())],
    }


def linear_scope(tokens, max_states=None):
    """Why the linear strand does not apply, from the strands alone (before any algebra), or
    None: a colour occurs three times or more, or the strands have more than `max_states`
    arrangements (a multinomial coefficient).  Without `max_states` the limit is 250000 if a
    colour is repeated and 2000000 if none is."""
    blacks = [tok for tok in tokens if tok[0] == 'V']
    if any(blacks.count(tok) > 2 for tok in blacks):
        return ('a colour occurs three times: the linear strand only treats states in which '
                'every colour occurs at most twice')
    if max_states is None:
        # with a repeated colour: the cup states of sl_6 with omega_2 and of D_5 with omega_1 (10
        # strands) have 226800 arrangements, which takes 20 minutes and 3 GB; without one: the cup
        # state of sl_9 with omega_1 (10 strands) has 1814400, which takes 4 minutes and 0.7 GB
        max_states = 250000 if len(set(blacks)) < len(blacks) else 2000000
    count = math.factorial(len(tokens)) // math.factorial(len(tokens) - len(blacks))
    for tok in set(blacks):
        count //= math.factorial(blacks.count(tok))
    if count > max_states:
        return ('the strands have %d arrangements, more than %d (--max-states): the '
                'computation would need too much time and memory' % (count, max_states))
    return None


def general_method(args, case, tokens, why=None):
    """The general method (`scripts/klrw_brane.py`): the cup brane as iterated cones of stable
    envelopes, after `standard_ebranes` of `klrw_project`.  `why` is the reason why the linear
    strand does not apply, if it was tried first; it is repeated if this method fails too."""
    weight = int(case.group(3)[2:]) if case.group(3) and re.fullmatch(r'_w[0-9]+',
                                                                     case.group(3)) else None

    def log(msg):
        print(msg, flush=True)

    try:
        cx, grad, alg, wt = kb.standard_ebrane(case.group(1), int(case.group(2)), weight,
                                               tokens, log=log)
        if not args.no_cancel:
            cx = kb.cancel(alg, cx, log)
    except kb.BraneError as err:
        sys.exit('general method: %s%s' % (err, '' if why is None else ' (tried because the '
                                           'linear strand does not apply: %s)' % why))
    reds = [tok for tok in tokens if tok[0] == 'W']
    write_json(args.out, export_data(args.case, reds, cx, grad))
    print('%s: %d summands, %d components, length %d' %
          (args.out, len(cx.summands), len(cx.comps), max(cx.h(a) for a in
                                                          range(len(cx.summands)))))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--case', required=True, help='for example A2_w1: type A, rank 2')
    ap.add_argument('--state', required=True, help='for example "W1 V1 V2 W2"')
    ap.add_argument('--out', required=True, help='the JSON file to write')
    ap.add_argument('--max-states', type=int, default=None,
                    help='no linear strand if the strands have more arrangements than this '
                    '(default: 250000 with a repeated colour, 2000000 without)')
    ap.add_argument('--method', choices=('auto', 'linear', 'brane'), default='auto',
                    help='linear: the linear strand; brane: the general method; auto (the '
                    'default): the linear strand if it applies, otherwise the general method')
    ap.add_argument('--no-cancel', action='store_true', help='general method: keep the '
                    'contractible pairs of the iterated cone')
    args = ap.parse_args()
    tokens = args.state.split()
    if not tokens:
        sys.exit('the state is empty')
    case = re.fullmatch(r'([ADE])([1-9][0-9]*)(_\w*)?', args.case)
    if not case:
        sys.exit('the case %r is not of the form A2_w1, D4_w1 or E6_w1' % args.case)
    try:
        kb.check_strands(case.group(1), int(case.group(2)), tokens)
    except kb.BraneError as err:
        sys.exit(str(err))
    if not os.path.isdir(os.path.dirname(args.out) or '.'):
        sys.exit('cannot write %s: its directory does not exist' % args.out)
    if args.method == 'brane':
        return general_method(args, case, tokens)
    # this test comes before the algebra, which lists all arrangements of the strands
    why = linear_scope(tokens, args.max_states)
    if why is not None:
        if args.method == 'linear':
            sys.exit(why)
        print('the linear strand does not apply (%s): general method' % why, flush=True)
        return general_method(args, case, tokens, why)
    alg = hm.Algebra(None, case=args.case, state=args.state)
    x = alg.states[0]
    try:
        summands, comps, sm = linear_strand(alg, x)
    except OutOfScope as err:
        if args.method == 'linear':
            sys.exit(str(err))
        print('the linear strand does not apply (%s): general method' % err, flush=True)
        return general_method(args, case, tokens, str(err))
    reds = [tok for tok in tokens if tok[0] == 'W']
    data = export_json(args.case, reds, summands, comps, sm)
    write_json(args.out, data)
    print('%s: %d summands, %d components, length %d' %
          (args.out, len(summands), len(comps), max(h for _, h in summands)))


if __name__ == '__main__':
    main()
