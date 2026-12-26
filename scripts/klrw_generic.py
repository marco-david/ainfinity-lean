"""A check of complexes of projectives with generic parameters: `check_generic` computes the
square of the differential with Laurent polynomial coefficients.  A debugging aid that no
script calls; `scripts/klrw_brane.py` imports its names again.  Standard library only."""
import os
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_reference_check as ref  # noqa: E402
from klrw_projectives import split_by_monomial  # noqa: E402


class Laurent:
    """A Laurent polynomial with integer coefficients: `{((var, exp), ...): int}`."""
    __slots__ = ('terms',)

    def __init__(self, terms=None):
        self.terms = terms or {}

    @staticmethod
    def lift(x):
        if isinstance(x, Laurent):
            return x
        if x == 0:
            return Laurent()
        assert Fraction(x).denominator == 1
        return Laurent({(): int(x)})

    def __add__(self, other):
        other = Laurent.lift(other)
        out = dict(self.terms)
        for k, v in other.terms.items():
            nv = out.get(k, 0) + v
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
        return Laurent(out)

    __radd__ = __add__

    def __neg__(self):
        return Laurent({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-Laurent.lift(other))

    def __mul__(self, other):
        other = Laurent.lift(other)
        out = defaultdict(int)
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                e = dict(k1)
                for var, x in k2:
                    e[var] = e.get(var, 0) + x
                out[tuple(sorted((var, x) for var, x in e.items() if x))] += v1 * v2
        return Laurent({k: v for k, v in out.items() if v})

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Laurent({(): 1})
        for _ in range(n):
            out = out * self
        return out

    def __eq__(self, other):
        return self.terms == Laurent.lift(other).terms

    def __bool__(self):
        return bool(self.terms)

    def __repr__(self):
        return repr(self.terms)


class GenericAlg(ref.Alg):
    """The reference algebra with Laurent polynomial coefficients (a wrapper: only the
    conversion of coefficients in `normalize` differs from `ref.Alg`)."""

    def normalize(self, elt):
        res = defaultdict(Laurent)
        for (src, ops), c in elt.items():
            out = defaultdict(Laurent)
            self.normalize_word(src, ops, out, Laurent.lift(c))
            for o, cc in out.items():
                res[(src, o)] = res[(src, o)] + cc
        return {k: v for k, v in res.items() if v}


def generic_algebra(grad, wt, red_labels):
    var = {p: Laurent({((i, 1),): 1}) for i, p in enumerate(grad.params)}
    one = Laurent({(): 1})
    r = {c: var[('r', c)] for c in range(1, wt.rank + 1)}
    u = {c: var.get(('u', c), one) for c in range(1, wt.rank + 1)}
    t = {}
    for a, b in grad.edges:
        t[(a, b)], t[(b, a)] = var[('t', a, b)], var[('t', b, a)]
    return GenericAlg(wt.edges, [{c: 1} for c in red_labels], r, t, u)


def generic_element(grad, cx, a, b, x):
    """The component `x : a -> b` with the parameter monomials of its terms."""
    out = {}
    for m, part in split_by_monomial(grad, cx, a, b, x).items():
        mono = Laurent({tuple((i, e) for i, e in enumerate(m) if e): 1})
        for ops, c in part.items():
            out[(cx.state(a), ops)] = mono * c
    return out


def check_generic(grad, wt, red_labels, cx):
    """The number of pairs `(a, c)` at which `d ; d` is not zero with generic (Laurent)
    parameters; raises `BraneError` if a component is not homogeneous."""
    A = generic_algebra(grad, wt, red_labels)
    gen = {k: generic_element(grad, cx, k[0], k[1], x) for k, x in cx.comps.items()}
    out = defaultdict(list)
    for (a, b) in gen:
        out[a].append(b)
    bad = 0
    for a in range(len(cx.summands)):
        acc = defaultdict(dict)
        for b in out[a]:
            for c in out[b]:
                for k, v in A.mul(gen[(a, b)], gen[(b, c)]).items():
                    acc[c][k] = acc[c].get(k, 0) + v
        for c, z in acc.items():
            if A.normalize(z):
                bad += 1
    return bad
