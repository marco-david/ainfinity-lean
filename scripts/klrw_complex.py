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
`A`, rank 2 (types `A` and `D`, Bourbaki labels; only the letter and the rank are used).
`--state` is the state `X` of the summand in degree 0, in the syntax of the exports: `Wc` is a
red strand labeled by the fundamental weight `c`, and `Vc` a black strand of colour `c`.
Standard library only; the algebra is the reference implementation
`scripts/klrw_reference_check.py` at parameters 1.

Scope.  The black strands of the state must have pairwise different colours (for example `sl_n`
with `omega_1`: `W1 V1 V2 ... V(n-1) W(n-1)`).  Then no crossing has negative degree, a morphism
of degree 0 is a combination of products of crossings that are invertible ("free" crossings:
two black strands of colours that are not adjacent, or a black strand `i` and a red strand
whose label pairs to 0 with `i`), and every projective `A e_Y` is indecomposable.  With a
repeated colour the minimal resolution in general needs summands `A g` for idempotents `g`
other than the `e_Y` (divided powers), which this script does not produce; `klrw_project` does.

Method: the linear strand.  `P_0 = A e_X`.  The summands of `P_1` are a basis of the morphisms
`Y -> X` of degree 1 in the two-sided ideal of the violated idempotents (the kernel of
`P_0 -> L` in degree 1), for one state `Y` in each class of states under free crossings.  These
are the combinations of products `v ; u` through a violated state with `v` or `u` of degree 0
and the other of degree 1, since no basis element has negative degree.  The summands of
`P_(n+1)` are a basis of the families `(z_a : Y -> X_a)`, `a` in `P_n`, of morphisms of
degree 1 with `sum_a z_a ; d_ab = 0` for all `b`, again for one `Y` in each class; the
component from the new summand to `a` is `z_a`.  All of this is integer linear algebra in the
bases of the reference normalizer (`IntSolver` of `scripts/klrw_homotopy.py`): for `P_1` a
basis of the lattice that the products span, for `P_(n+1)` a basis of the lattice of integer
solutions.  The process stops when there are no solutions (and gives up, with an error, after
`4 m` steps for `m` strands).  The result is a resolution exactly when the kernels, that of
`P_0 -> L` included, are generated in degree 1, that is, when the module has a linear
resolution; this is what the Lean check decides.

Conventions: as in the exports ("products first-then, dots at the source, a component `a -> b`
is right multiplication `P_a -> P_b`"); an element is a list of terms, each a coefficient,
dots at the left state and a word of crossings.
"""
import argparse
import json
import os
import re
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_homotopy as hm  # noqa: E402

CONVENTIONS = ('klrw: products first-then, dots at the source (left), element = coeff * dots '
               '* braid; a component a -> b is right multiplication P_a -> P_b')


def classes(alg, states):
    """The classes of states under free crossings: `{state: least state of its class}`."""
    rep = {}
    for y in states:
        if y not in rep:
            cls = hm.cup_class(alg, y)
            least = min(cls)
            for z in cls:
                rep[z] = least
    return rep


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


def ideal_basis(alg, y, x, violated):
    """A basis of the lattice spanned by the products `v ; u` of degree 1 from `y` to `x`
    through violated states, `v` and `u` basis elements: a list of elements `{word: integer}`."""
    cols = []
    for z in violated:
        for i in (0, 1):
            us = basis_of_degree(alg, z, x, 1 - i)
            if us:
                cols += [normal_form(alg, {(y, v + u): Fraction(1)})
                         for v in basis_of_degree(alg, y, z, i) for u in us]
    solver = hm.IntSolver(cols)
    return [dict(solver.L[j]) for _, j in solver.pivots]


def kernel_basis(alg, y, level, out):
    """A basis of the lattice of families `(z_a)`, `a` in `level` (pairs of an index and a
    state), of morphisms `y -> X_a` of degree 1 with `sum_a z_a ; d_ab = 0` for all `b`, where
    `out[a]` lists the components `(b, d_ab)`: a list of `{a: {word: integer}}`."""
    cols, labels = [], []
    for a, xa in level:
        for ops in basis_of_degree(alg, y, xa, 1):
            col = defaultdict(int)
            for b, d in out[a]:
                for word, c in normal_form(alg, alg.A.mul({(y, ops): Fraction(1)}, d)).items():
                    col[(b, word)] += c
            cols.append({k: c for k, c in col.items() if c})
            labels.append((a, ops))
    families = []
    for vec in hm.IntSolver(cols).kernel() if cols else []:
        z = defaultdict(dict)
        for j, c in vec.items():
            a, ops = labels[j]
            z[a][ops] = c
        families.append(dict(z))
    return families


def linear_strand(alg, x, log=print):
    """The linear strand at the state `x`: its summands `(state, h)`, its components
    `{(src, tgt): {word: integer}}`, a number for each class of states (by its least state),
    and the least state of the class of every state."""
    states = hm.all_states(x)
    rep = classes(alg, states)
    reps = sorted(set(rep.values()))
    violated = [z for z in states if hm.is_violated(z)]
    if any(hm.is_violated(z) for z in states if rep[z] == rep[x]):
        sys.exit('the module is zero: free crossings take the state to a violated state')
    summands, comps = [(x, 0)], {}
    for y in reps:
        for elt in ideal_basis(alg, y, x, violated):
            comps[(len(summands), 0)] = elt
            summands.append((y, 1))
    n = 1
    while any(h == n for _, h in summands):
        log('degree %d: %d summands' % (n, sum(1 for _, h in summands if h == n)))
        if n > 4 * len(x):
            sys.exit('the linear strand has not stopped in degree %d: giving up' % n)
        level = [(a, st) for a, (st, h) in enumerate(summands) if h == n]
        out = defaultdict(list)
        for (a, b), d in comps.items():
            if summands[a][1] == n:
                out[a].append((b, {(summands[a][0], ops): Fraction(c) for ops, c in d.items()}))
        for y in reps:
            for family in kernel_basis(alg, y, level, out):
                for a, elt in family.items():
                    comps[(len(summands), a)] = elt
                summands.append((y, n + 1))
        n += 1
    return summands, comps, {y: i for i, y in enumerate(reps)}, rep


def export_json(case, reds, summands, comps, type_of, rep):
    """The complex in the format of the exports of `klrw_project`; `reds` are the tokens of the
    red strands, from the left, and the type of a summand is the number of its class."""

    def state_str(st):
        return ' '.join(reds[d[1]] if d[0] == 'r' else 'V%d' % d[1] for d in st)

    def term(src, ops, c):
        dots = defaultdict(int)
        for op in ops:
            if op[0] == 'd':
                colour = src[op[1]][1]
                index = sum(1 for d in src[:op[1] + 1] if d == ('b', colour))
                dots['x_%d_%d' % (colour, index)] += 1
        word = [op[1] for op in ops if op[0] == 'c']
        assert list(ops) == [op for op in ops if op[0] == 'd'] + [('c', k) for k in word]
        right = src
        for k in word:
            right = hm.cross_state(right, k)
        return {'right_state': state_str(right), 'word': [k + 1 for k in word],
                'dots': dict(sorted(dots.items())), 'coeff': str(c), 'laurent': {}}

    return {
        'source': 'scripts/klrw_complex.py (linear strand, generated in degree 1)',
        'case': case,
        'conventions': CONVENTIONS,
        'summands': [{'id': i, 'type': type_of[rep[st]], 'h': h, 'state': state_str(st),
                      'idempotent': [term(st, (), 1)]} for i, (st, h) in enumerate(summands)],
        'differential': [{'src': a, 'tgt': b,
                          'element': [term(summands[a][0], ops, c)
                                      for ops, c in sorted(elt.items())]}
                         for (a, b), elt in sorted(comps.items())],
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('--case', required=True, help='for example A2_w1: type A, rank 2')
    ap.add_argument('--state', required=True, help='for example "W1 V1 V2 W2"')
    ap.add_argument('--out', required=True, help='the JSON file to write')
    args = ap.parse_args()
    tokens = args.state.split()
    case = re.fullmatch(r'([AD])([1-9][0-9]*)(_\w*)?', args.case)
    if not case:
        sys.exit('the case %r is not of the form A2_w1 or D4_w1' % args.case)
    for tok in tokens:
        if not re.fullmatch(r'[WV][1-9][0-9]*', tok) or int(tok[1:]) > int(case.group(2)):
            sys.exit('the strand %r is not W or V with a number from 1 to the rank' % tok)
    alg = hm.Algebra(None, case=args.case, state=args.state)
    x = alg.states[0]
    blacks = [d for d in x if d[0] == 'b']
    if len(set(blacks)) != len(blacks):
        sys.exit('a colour is repeated: this script only treats states whose black strands '
                 'have pairwise different colours')
    summands, comps, type_of, rep = linear_strand(alg, x)
    reds = [tok for tok in tokens if tok[0] == 'W']
    data = export_json(args.case, reds, summands, comps, type_of, rep)
    tmp = args.out + '.tmp'
    try:
        with open(tmp, 'w') as f:
            json.dump(data, f, sort_keys=True, separators=(',', ':'))
            f.write('\n')
        os.replace(tmp, args.out)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    print('%s: %d summands, %d components, length %d' %
          (args.out, len(summands), len(comps), max(h for _, h in summands)))


if __name__ == '__main__':
    main()
