#!/usr/bin/env python3
"""The general method of `scripts/klrw_complex.py`: the cup brane of a minuscule fundamental
weight as an iterated cone of stable envelopes, for the types A, D and E.  A port of
`standard_ebranes` of `klrw/standard_ebranes.py` in `klrw_project` (commit `e476d20`) to the
standard library.  Nothing here is trusted: Lean checks the output.

1. The weights of the minuscule representation, each with a left and a right sequence of
   colours (`MinusculeWeight`, `sequences`).
2. The stable envelope of each weight: a cube with a leading differential (`stable_envelope`),
   corrected order by order in the parameters until `d^2 = 0` (`correct`).
3. In a linear extension of the weights, the cone of the generator of `Ext^0` from the shifted
   stable envelope to the brane so far (`ext_generator`, `cone`).
4. Cancellation of contractible pairs (`cancel`), and the export (`export_data`).

This file has the steps 2 and 3.  The shared layers are in `klrw_weights.py` (weights and
multigrading), `klrw_projectives.py` (algebra, bases, complexes), `klrw_export.py` (the export
format) and `klrw_generic.py` (a check with generic parameters); this module imports their names
again, for the scripts that use them from here.

Conventions.  The algebra is that of `scripts/klrw_reference_check.py`: products first-then,
words in time order from the source state, dots first.  A component `a -> b` is an element from
the state of `a` to the state of `b`.  Parameters are `r_c`, `t_c_c'`, `u_c`.

Multidegrees (`Multigrading`): a dot of colour `c` has `2q + delta_c`; a crossing of equal
colours `-2q + sigma_c`, of adjacent colours, or of a black strand with a red strand of its
colour, `q + epsilon`, any other `0`; `r_c` has `sigma_c + delta_c`, `t_c_c'` has
`2 epsilon - delta_c`, `u_c` has `2 epsilon - delta_c`.  The degrees of the parameters are
linearly independent, so the monomial of a term is determined by its dots and crossings: all
products are computed at the parameters 1, and the monomials are recovered from the degrees."""
import itertools
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_export  # noqa: E402
import klrw_homotopy as hm  # noqa: E402
import klrw_reference_check as ref  # noqa: E402,F401
from klrw_generic import (  # noqa: E402,F401
    GenericAlg, Laurent, check_generic, generic_algebra, generic_element)
from klrw_projectives import (  # noqa: E402,F401
    Algebra, Complex, cancel, compositions, cone, dot_placements, hom_basis, inverse,
    permutations_between, reduced_word, shifted, split_by_monomial, square)
from klrw_weights import (  # noqa: E402,F401
    BraneError, MinusculeWeight, Multigrading, check_rank, check_strands, crossing_grading,
    cup_data, grad_zero, left_degree, monomial_name, sequences, vadd, vsub)


def export_data(case, reds, cx, grad, *_):
    """`klrw_export.export_data`.  Further arguments are ignored: `scripts/klrw_rigidity.py` still
    passes the conventions and the two functions that are now in `klrw_export.py`."""
    return klrw_export.export_data(case, reds, cx, grad)


# ---------------------------------------------------------------------------------------------
# The stable envelopes
# ---------------------------------------------------------------------------------------------

def stable_envelope(alg, grad, left, right, tag):
    """The cube of `stable_envelope` (`klrw/stable_envelopes.py`) for the left and right
    sequences of colours, uncorrected: summands in the order of `itertools.product`."""
    nl, n = len(left), len(left) + len(right)
    strands = [('b', c) for c in left + right]

    def marked(ind):
        st = [i for i in range(nl - 1, -1, -1) if ind[i] == 0] + ['L']
        st += [i for i in range(nl) if ind[i] == 1]
        st += [nl + i for i in range(len(right)) if ind[nl + i] == 0] + ['R']
        st += [nl + i for i in range(len(right) - 1, -1, -1) if ind[nl + i] == 1]
        return st

    def unmark(st):
        return tuple(('r', 0) if m == 'L' else ('r', 1) if m == 'R' else strands[m]
                     for m in st)

    cx = Complex()
    index, shift = {}, {}
    for ind in itertools.product((0, 1), repeat=n):
        st = marked(ind)
        state = unmark(st)
        edges = []
        if not any(ind):
            shift[ind] = grad.zero
        for i in [i for i in range(n) if ind[i] == 1]:
            new = ind[:i] + (0,) + ind[i + 1:]
            w = reduced_word(st, marked(new))
            ops = tuple(('c', k) for k in w)
            assert hm.end_state_list(state, list(w)[::-1]) == unmark(marked(new))
            s = vsub(shift[new], grad.ops(state, ops))
            if shift.setdefault(ind, s) != s:
                raise BraneError('stable envelope: inhomogeneous cube')
            edges.append((new, ops, -1 if sum(ind[i + 1:]) % 2 else 1))
        index[ind] = cx.add(state, sum(ind), shift[ind], tag)
        for new, ops, sign in edges:
            cx.comps[(index[ind], index[new])] = alg.element(alg.one, state, {ops: sign})
    return cx


def geometric_part(alg, grad, cx):
    """The terms of the differential without parameters, as elements `{(a, b): element}` of the
    algebra at the parameters 0."""
    geom = {}
    for (a, b), x in cx.comps.items():
        g = split_by_monomial(grad, cx, a, b, x).get(grad_zero(grad))
        if g:
            geom[(a, b)] = alg.element(alg.geom, cx.state(a), g)
    return geom


def correction_columns(alg, grad, cx, gout, ginc, mono):
    """The ansatz for a correction `X` with the parameter monomial `mono`: for every basis
    element `X` between summands in adjacent degrees the column `d ; X + X ; d` at the parameters
    0, with `d` the geometric part (`gout`, `ginc`: its components from and to each summand), and
    the label `(a, b, word)` of `X`."""
    cols, labels = [], []
    by_h = cx.by_degree()
    for a in range(len(cx.summands)):
        src = cx.state(a)
        for b in by_h.get(cx.h(a) - 1, ()):
            for ops, _ in hom_basis(grad, src, cx.state(b), cx.degree(a, b), mono):
                x = alg.nf(alg.geom, src, ops)
                col = defaultdict(int)
                for c, y in gout[b]:
                    for o, v in alg.mul(alg.geom, src, x, y).items():
                        col[(a, c, o)] += v
                for a2, y in ginc[a]:
                    for o, v in alg.mul(alg.geom, cx.state(a2), y, x).items():
                        col[(a2, b, o)] += v
                cols.append({k: v for k, v in col.items() if v})
                labels.append((a, b, ops))
    return cols, labels


def apply_correction(alg, cx, sq, added):
    """Add the correction `X = added` to the differential of `cx`, and `delta_old ; X +
    X ; delta_new` to its square `sq`; both are changed in place."""
    # `delta_old ; X` first: `incoming` returns the components themselves, not copies, and
    # the next loop changes them.
    old_inc = cx.incoming()
    for (a, b), x in added.items():
        for a2, y in old_inc[a]:
            alg.mul(alg.one, cx.state(a2), y, x, sq.setdefault((a2, b), {}))
    for (a, b), x in added.items():
        y = cx.comps.setdefault((a, b), {})
        for o, c in x.items():
            y[o] = y.get(o, 0) + c
            if not y[o]:
                del y[o]
        if not y:
            del cx.comps[(a, b)]
    new_out = cx.outgoing()
    for (a, b), x in added.items():
        for c, y in new_out[b]:
            alg.mul(alg.one, cx.state(a), x, y, sq.setdefault((a, c), {}))
    for k in list(sq):
        z = {o: v for o, v in sq[k].items() if v}
        if z:
            sq[k] = z
        else:
            del sq[k]


def correct(alg, grad, cx, log, label):
    """Correct the differential order by order in the parameters until `d^2 = 0`
    (`corrected_diffirential_csc` of `klrw/perfect_complex_corrections.py`): each round solves
    for the smallest parameter monomial of `d^2`, in the lexicographic order of the exponents.
    The geometric part of the differential (the terms without parameters) is that of `delta_0`.
    Changes `cx` in place and returns it."""
    gout, ginc = defaultdict(list), defaultdict(list)
    for (a, b), x in geometric_part(alg, grad, cx).items():
        gout[a].append((b, x))
        ginc[b].append((a, x))
    sq = square(alg, cx)
    previous = None
    for it in range(10000):
        parts = {}
        for (a, c), z in sq.items():
            for m, part in split_by_monomial(grad, cx, a, c, z).items():
                parts[(a, c, m)] = part
        if not parts:
            if it:
                log('  %s: the differential closes after %d corrections' % (label, it))
            return cx
        mstar = min(m for _, _, m in parts)
        if not any(mstar):
            raise BraneError('%s: the leading differential does not square to zero modulo the '
                             'parameters' % label)
        if previous is not None and mstar <= previous:
            raise BraneError('%s: the corrections do not progress' % label)
        previous = mstar
        rhs = {(a, c, ops): -v for (a, c, m), part in parts.items() if m == mstar
               for ops, v in part.items()}
        cols, labels = correction_columns(alg, grad, cx, gout, ginc, mstar)
        names = monomial_name(grad, mstar)
        log('  %s: correcting the terms with %s: %d unknowns, %d equations' %
            (label, names, len(cols), len(rhs)))
        sol = hm.IntSolver(cols).solve(rhs) if cols else None
        if sol is None:
            raise BraneError('%s: no integral correction for the terms with %s' % (label, names))
        added = defaultdict(lambda: defaultdict(int))
        for j, v in sol.items():
            a, b, ops = labels[j]
            for o, c in alg.nf(alg.one, cx.state(a), ops).items():
                added[(a, b)][o] += v * c
        apply_correction(alg, cx, sq, added)
    raise BraneError('%s: too many corrections' % label)


# ---------------------------------------------------------------------------------------------
# Ext^0 and the iterated cone
# ---------------------------------------------------------------------------------------------

def residual(solver, vec):
    """`vec` reduced modulo the columns of an echelon form (`RatSolver`)."""
    res = {r: v for r, v in vec.items() if v}
    for r, p in solver.pivots:
        val = res.get(r, 0)
        if not val:
            continue
        t = Fraction(val) / solver.L[p][r]
        for r2, v2 in solver.L[p].items():
            nv = res.get(r2, 0) - t * v2
            if nv:
                res[r2] = nv
            else:
                res.pop(r2, None)
    return res


def hom_degree_basis(alg, grad, src, tgt, p):
    """A basis of `Hom^p(src, tgt)`, the maps `src_n -> tgt_(n+p)` with components of the
    multidegree `shift_b - shift_a` (any Laurent monomial in the parameters): a list of
    `(a, b, element)`."""
    tgt_h = tgt.by_degree()
    out = []
    for a in range(len(src.summands)):
        for b in tgt_h.get(src.h(a) + p, ()):
            deg = vsub(tgt.shift(b), src.shift(a))
            for ops, _ in hom_basis(grad, src.state(a), tgt.state(b), deg):
                out.append((a, b, alg.nf(alg.one, src.state(a), ops)))
    return out


def hom_columns(alg, src, tgt, elts, sign, log):
    """The columns `D f = f ; d_tgt - sign * d_src ; f` of the maps `elts` (as in
    `hom_degree_basis`), indexed by `(a, b, word)`."""
    sinc, tout = src.incoming(), tgt.outgoing()
    out = []
    for j, (a, b, f) in enumerate(elts):
        if j and j % 100000 == 0:
            log('%d of %d columns' % (j, len(elts)))
        col = defaultdict(int)
        for b2, y in tout[b]:
            for o, v in alg.mul(alg.one, src.state(a), f, y).items():
                col[(a, b2, o)] += v
        for a2, y in sinc[a]:
            for o, v in alg.mul(alg.one, src.state(a2), y, f).items():
                col[(a2, b, o)] -= sign * v
        out.append({k: v for k, v in col.items() if v})
    return out


def rational_multiples(residues):
    """The ratios of the vectors `residues` to the first one that is not zero; `BraneError` if
    their span over `Q` has rank more than 1.  At least one must not be zero."""
    first = next(r for r in residues if r)
    row = min(first)
    ratios = [Fraction(r.get(row, 0)) / first[row] for r in residues]
    for r, la in zip(residues, ratios):
        if any(r.get(k, 0) != la * first[k] for k in set(r) | set(first)):
            raise BraneError('Ext^0 has rank more than 1 over Q')
    return ratios


def gcd_combination(nums):
    """Integers `coef` such that the sum of `coef[i] * nums[i]` is the gcd of `nums`."""
    coef, g = [0] * len(nums), 0
    for i, v in enumerate(nums):
        if not v:
            continue
        if not g:
            g, coef[i] = abs(v), (1 if v > 0 else -1)
            continue
        g, x, y = ext_gcd(g, v)
        coef = [c * x for c in coef]
        coef[i] = y
    return coef


def ext_generator(alg, grad, src, tgt, log):
    """A chain map `src -> tgt` of degree 0 whose class generates the image of the integral
    cycles in `Ext^0 = H_0(Hom(src, tgt))` over `Q`, which must be of rank 1.  The differential
    of `Hom^p` (`hom_degree_basis`) is `D f = f ; d_tgt - (-1)^p d_src ; f`.  Returns
    `{(a, b): element}` with `a` in `src`, `b` in `tgt`."""
    t0 = time.time()

    def timed(msg):
        log('  %s [%.0fs]' % (msg, time.time() - t0))

    b0, b1 = (hom_degree_basis(alg, grad, src, tgt, p) for p in (0, 1))
    timed('Hom^0: %d, Hom^1: %d basis elements' % (len(b0), len(b1)))
    kernel = hm.IntSolver(hom_columns(alg, src, tgt, b0, 1, lambda msg: timed(
        'D on Hom^0: ' + msg))).kernel()
    timed('cycles: %d' % len(kernel))
    bounds = hm.RatSolver(hom_columns(alg, src, tgt, b1, -1, lambda msg: timed(
        'D on Hom^1: ' + msg)))
    cycles = []
    for vec in kernel:
        z = defaultdict(int)
        for j, c in vec.items():
            a, b, f = b0[j]
            for o, v in f.items():
                z[(a, b, o)] += c * v
        cycles.append({k: v for k, v in z.items() if v})
    residues = [residual(bounds, z) for z in cycles]
    if not any(residues):
        raise BraneError('Ext^0 is zero (%d cycles, boundaries of rank %d)' %
                         (len(cycles), bounds.rank))
    ratios = rational_multiples(residues)
    log('  Ext^0: rank 1 (%d integral cycles, boundaries of rank %d)' %
        (len(cycles), bounds.rank))
    den = math.lcm(*(la.denominator for la in ratios))
    f = defaultdict(int)
    for c, z in zip(gcd_combination([int(la * den) for la in ratios]), cycles):
        if c:
            for k, v in z.items():
                f[k] += c * v
    out = defaultdict(dict)
    for (a, b, o), v in f.items():
        if v:
            out[(a, b)][o] = v
    return dict(out)


def ext_gcd(a, b):
    """`(g, x, y)` with `g = gcd(a, b) = a x + b y`, `g >= 0`."""
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q, a, b = a // b, b, a % b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    if a < 0:
        a, x0, y0 = -a, -x0, -y0
    return a, x0, y0


def cone_source(grad, stab, left):
    """The stable envelope `stab` with the left sequence `left`, shifted so that its connecting
    map to the brane so far has degree 0."""
    return shifted(stab, len(left) - 1, vsub(grad.zero, left_degree(grad, left)))


def standard_ebrane(case_letter, rank, case_weight, tokens, log=print, check=False):
    """The brane of the cup state `tokens` (`standard_ebranes`): a `Complex` at the parameters
    1, and the data to interpret it.  Returns `(brane, grad, alg, wt)`."""
    t0 = time.time()
    wt, seq = cup_data(case_letter, rank, case_weight, tokens)
    red_labels = [wt.k, wt.dual]
    grad = Multigrading(wt, red_labels)
    alg = Algebra(wt, red_labels)
    seqs = sequences(wt, seq)
    order = wt.linear_extension()
    log('general method: %d weights, %d black strands, %d summands before cancellation' %
        (len(order), len(seq), len(order) * 2 ** len(seq)))
    brane = None
    for step, mu in enumerate(order):
        left, right = seqs[mu]
        label = 'weight %d/%d %s (left %s, right %s)' % (
            step + 1, len(order), mu, ''.join(map(str, left)) or '-',
            ''.join(map(str, right)) or '-')
        log('%s [%.0fs]' % (label, time.time() - t0))
        stab = stable_envelope(alg, grad, left, right, step)
        stab = correct(alg, grad, stab, log, 'stable envelope')
        if check:
            assert not square(alg, stab), 'stable envelope: d^2 != 0'
        if brane is None:
            brane = stab
            continue
        src = cone_source(grad, stab, left)
        f = ext_generator(alg, grad, src, brane, log)
        brane = cone(src, brane, f)
        log('  cone: %d summands, %d components' % (len(brane.summands), len(brane.comps)))
        if check:
            assert not square(alg, brane), 'cone: d^2 != 0'
    log('brane: %d summands [%.0fs]' % (len(brane.summands), time.time() - t0))
    return brane, grad, alg, wt
