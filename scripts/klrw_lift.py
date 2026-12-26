"""Chain maps one summand at a time: the component of a map from one summand is a solution of a
linear system over the integers.  Shared by `klrw_cone.py`, `klrw_retract.py` and
`study/local_cone.py`.  Nothing here is trusted: Lean checks the data that these scripts write.

`solve` gives the solution of a system, `solve_locally` builds the system for one summand from
the summands that matter, and `combination` turns a solution into components.  An element is a
dictionary `{word: integer}` in normal form at the parameters 1 (`klrw_projectives.py`).
Standard library only.
"""
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402


def size(x):
    """The sum of the absolute values of a vector `{index: integer}`, then the number of its
    entries: what `solve` makes small."""
    return (sum(abs(v) for v in x.values()), len(x))


def solve(columns, rhs, reduce):
    """An integer solution of `A x = rhs`; with `reduce`, made smaller with the kernel: for
    each kernel vector the multiple that lowers the sum of the absolute values, repeated.  The
    multiples are tried in a fixed order (by absolute value, the negative one first), so that
    the result does not depend on the order of a set."""
    solver = kb.hm.IntSolver(columns)
    x = solver.solve(rhs)
    if x is None or not reduce:
        return x
    x = {j: v for j, v in x.items() if v}
    kernel = solver.kernel()
    for _ in range(20):
        better = False
        for k in kernel:
            best, arg = size(x), None
            quotients = {q for j in k if j in x for q in (x[j] // k[j], -(-x[j] // k[j]))}
            for t in sorted(quotients | {1, -1}, key=lambda t: (abs(t), t)):
                y = dict(x)
                for j, v in k.items():
                    y[j] = y.get(j, 0) - t * v
                y = {j: v for j, v in y.items() if v}
                if t and size(y) < best:
                    best, arg = size(y), y
            if arg is not None:
                x, better = arg, True
        if not better:
            break
    return x


def columns_at(alg, grad, st, deg, tgt, tout, b):
    """The basis elements `x` of degree `deg` from the state `st` to the summand `b` of `tgt`,
    each with the column `x ; d`."""
    for ops, _ in kb.hom_basis(grad, st, tgt.state(b), deg):
        x = alg.nf(alg.one, st, ops)
        col = defaultdict(int)
        for c, y in tout[b]:
            for o, v in alg.mul(alg.one, st, x, y).items():
                col[(c, o)] += v
        yield x, {key: v for key, v in col.items() if v}


def combination(cands, sol, stat):
    """The components `{b: element}` of a solution `{k: integer}` for the candidates `(b, x)`,
    without the zero terms; `stat` counts the coefficients of the solution."""
    out = {}
    for k, v in sol.items():
        stat['coefficient %d' % abs(v)] += 1
        b, x = cands[k]
        acc = out.setdefault(b, defaultdict(int))
        for o, c in x.items():
            acc[o] += v * c
    return {b: {o: v for o, v in x.items() if v} for b, x in out.items()}


def solve_locally(alg, grad, st, shift, tgt, tout, tinc, flat, reduce, stat, allowed=None):
    """A solution `{b: element}` of `f ; d = flat` for a summand with the state `st` and the
    shift `shift`, or `None`: first with the summands `b` that have a component into the
    support of `flat`, then up to five steps further.  With `allowed`, only the summands `b`
    with `allowed(b)` are used.  The solution depends on the order of the unknowns."""
    cands, columns, seen, sol = [], [], set(), None
    frontier = {c for c, _ in flat}
    for attempt in range(6):
        new = {b for c in frontier for b, _ in tinc[c]} - seen
        if not new:
            break
        for b in sorted(new):
            if allowed is not None and not allowed(b):
                continue
            for x, col in columns_at(alg, grad, st, kb.vsub(tgt.shift(b), shift), tgt, tout, b):
                cands.append((b, x))
                columns.append(col)
        seen |= new
        sol = solve(columns, dict(flat), reduce) if columns else None
        if sol is not None:
            break
        frontier = {c for col in columns for c, _ in col}
    if sol is None:
        return None
    # `second step` counts all later steps; `klrw_gen` prints the same name
    stat['second step' if attempt else 'first step'] += 1
    stat['largest system'] = max(stat['largest system'], len(columns))
    return combination(cands, sol, stat)
