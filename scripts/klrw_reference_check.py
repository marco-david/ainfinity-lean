#!/usr/bin/env python3
"""Reference arithmetic of the KLRW algebra, written from the relations of
`KLRW/KLRWAlgebra.lean`, and a check of an exported complex.

A word is a tuple of generators in TIME order (the first one is applied first): `('d', p)` is a
dot on the strand `p`, `('c', k)` a crossing of the strands `k` and `k + 1`, counted from 0 in the
state at that moment.  `Alg.plan` picks the next rule and `Alg.rule` applies it; every rule is a
relation in context.  An element is a dictionary `{(source state, word): coefficient}`.

    python3 scripts/klrw_reference_check.py EXPORT.json[.gz] [one]

checks the idempotents, the components and `d ; d = 0`, at random parameters or, with `one`, at
the parameters 1.  The exit status is 0 if all checks pass.  Exports that are only valid at the
parameters 1 (those without parameter monomials) need `one`.  Standard library only; the other
scripts import the arithmetic from here.
"""
import argparse
import gzip
import json
import random
import re
import sys
from collections import defaultdict
from fractions import Fraction


class ExportError(ValueError):
    """The export is not in the expected format."""


def require(cond, message):
    """Raise `ExportError` unless `cond` holds."""
    if not cond:
        raise ExportError(message)


class Alg:
    """The KLRW algebra with the edges `adj` of its diagram, the labels `red_labels` of its red
    strands and the parameters `r`, `t` and `u`; `steps` counts the applications of rules."""

    def __init__(self, adj, red_labels, r, t, u):
        self.adj = adj            # set of frozenset({i,j})
        self.red = red_labels     # list of dict colour -> n
        self.r, self.t, self.u = r, t, u
        self.steps = 0
        self.reds = {}            # state -> positions of its red strands (for `plan`)

    def is_adj(self, i, j):
        """Whether the colours `i` and `j` are joined in the diagram."""
        return frozenset((i, j)) in self.adj

    # ---- states -------------------------------------------------------------------------
    def after(self, st, op):
        """The state after the generator `op`."""
        if op[0] == 'd':
            return st
        k = op[1]
        if st[k][0] == 'r' and st[k + 1][0] == 'r':
            return st
        st = list(st)
        st[k], st[k + 1] = st[k + 1], st[k]
        return tuple(st)

    def state_before(self, src, ops, j):
        """The state in front of the generator `j` of the word `ops` from the state `src`."""
        st = src
        for op in ops[:j]:
            st = self.after(st, op)
        return st

    def end(self, src, ops):
        """The state after the word `ops` from the state `src`."""
        return self.state_before(src, ops, len(ops))

    # ---- local rules: (state before sub-word, sub-word) -> list of (coeff, replacement) ----
    def rule(self, name, st, part):
        """The terms `(coefficient, word)` that replace the part `part` of a word by the relation
        `name`; `st` is the state in front of it."""
        self.steps += 1
        if name == 'dot_on_red':
            (_, p), = part
            assert st[p][0] == 'r'
            return []
        if name == 'cross_two_red':
            (_, k), = part
            assert st[k][0] == 'r' and st[k + 1][0] == 'r'
            return []
        if name == 'dot_dot':
            a, b = part
            assert a[0] == 'd' and b[0] == 'd'
            return [(1, [b, a])]
        if name == 'cross_cross':
            (_, k), (_, l) = part
            assert abs(k - l) >= 2
            return [(1, [('c', l), ('c', k)])]
        if name == 'dot_back':            # cross k, then dot p  ->  dot p', then cross k (+ corr)
            (c, k), (d, p) = part
            assert c == 'c' and d == 'd'
            if p != k and p != k + 1:
                return [(1, [('d', p), ('c', k)])]
            a, b = st[k], st[k + 1]
            same = a[0] == 'b' and a == b
            if p == k + 1:
                out = [(1, [('d', k), ('c', k)])]
                if same:
                    out.append((-self.r[a[1]], []))
            else:
                out = [(1, [('d', k + 1), ('c', k)])]
                if same:
                    out.append((self.r[a[1]], []))
            return out
        if name == 'bigon':
            (_, k), (_, k2) = part
            assert k == k2
            a, b = st[k], st[k + 1]
            if a[0] == 'b' and b[0] == 'b':
                if a == b:
                    return []
                if self.is_adj(a[1], b[1]):
                    return [(self.t[(a[1], b[1])], [('d', k)]),
                            (self.t[(b[1], a[1])], [('d', k + 1)])]
                return [(1, [])]
            if a[0] == 'r' and b[0] == 'b':
                n = self.red[a[1]].get(b[1], 0)
                return [(self.u[b[1]] ** n, [('d', k + 1)] * n)]
            if a[0] == 'b' and b[0] == 'r':
                n = self.red[b[1]].get(a[1], 0)
                return [(self.u[a[1]] ** n, [('d', k)] * n)]
            raise AssertionError('bigon of two reds')
        if name == 'braid':               # (k+1, k, k+1) -> (k, k+1, k) - C
            (_, k1), (_, k), (_, k1b) = part
            assert k1 == k + 1 == k1b
            a, b, c = st[k], st[k + 1], st[k + 2]
            out = [(1, [('c', k), ('c', k + 1), ('c', k)])]
            if a[0] == 'b' and a == c:
                i = a[1]
                if b[0] == 'b' and self.is_adj(i, b[1]):
                    out.append((-self.r[i] * self.t[(i, b[1])], []))
                elif b[0] == 'r':
                    n = self.red[b[1]].get(i, 0)
                    for e in range(n):
                        out.append((-self.r[i] * self.u[i] ** n,
                                    [('d', k)] * e + [('d', k + 2)] * (n - 1 - e)))
            return out
        raise KeyError(name)

    # ---- planner ----------------------------------------------------------------------------
    def plan(self, src, ops):
        """Return a list of (index, length, rule) to apply successively to the main term,
        or None if the word is in normal form."""
        # Only the positions of the red strands are followed through the word: this function
        # runs once for every rewriting step.
        reds = self.reds.get(src)
        if reds is None:
            reds = self.reds[src] = frozenset(p for p, s in enumerate(src) if s[0] == 'r')
        if reds:
            reds = set(reds)
            for j, (kind, p) in enumerate(ops):
                if kind == 'd':
                    if p in reds:
                        return [(j, 1, 'dot_on_red')]
                elif p in reds:
                    if p + 1 in reds:
                        return [(j, 1, 'cross_two_red')]
                    reds.discard(p)
                    reds.add(p + 1)
                elif p + 1 in reds:
                    reds.discard(p + 1)
                    reds.add(p)
        n = len(ops)
        nd = 0
        while nd < n and ops[nd][0] == 'd':
            nd += 1
        # the first dot after a crossing, if any, follows a crossing immediately
        for j in range(nd + 1, n):
            if ops[j][0] == 'd':
                return [(j - 1, 2, 'dot_back')]
        for j in range(nd - 1):
            if ops[j][1] > ops[j + 1][1]:
                return [(j, 2, 'dot_dot')]
        w = [op[1] for op in ops[nd:]]
        for j in range(len(w) - 1):
            if w[j] == w[j + 1]:
                return [(nd + j, 2, 'bigon')]
            if w[j] > w[j + 1] + 1:
                return [(nd + j, 2, 'cross_cross')]
            # generalised braid: (i+1) i (i-1) ... m (i+1)
            i1 = w[j]
            e = j + 1
            while e < len(w) and w[e] == i1 - (e - j):
                e += 1
            # w[j+1..e-1] is the descending run i, i-1, ..., m ; need w[e] == i+1 and run nonempty
            if e > j + 1 and e < len(w) and w[e] == i1:
                steps = [(nd + q, 2, 'cross_cross') for q in range(e - 1, j + 1, -1)]
                steps.append((nd + j, 3, 'braid'))
                return steps
        return None

    def normalize_word(self, src, ops, out, coeff):
        """Add `coeff` times the normal form of the word `ops` from the state `src` to `out`
        (`{word: coefficient}`)."""
        stack = [(coeff, list(ops))]
        while stack:
            c, ops = stack.pop()
            if c == 0:
                continue
            steps = self.plan(src, ops)
            if steps is None:
                out[tuple(ops)] += c
                continue
            alive = True
            for (j, ln, name) in steps:
                if name == 'dot_on_red' or name == 'cross_two_red':
                    self.steps += 1       # the term is zero; `plan` has looked at the strands
                    alive = False
                    break
                # the state is needed where the rule depends on the strands only
                if name == 'bigon' or name == 'braid' or (
                        name == 'dot_back' and ops[j][1] <= ops[j + 1][1] <= ops[j][1] + 1):
                    st = self.state_before(src, ops, j)
                else:
                    st = None
                res = self.rule(name, st, ops[j:j + ln])
                if not res:
                    alive = False
                    break
                for (c2, rep) in res[1:]:
                    stack.append((c * c2, ops[:j] + rep + ops[j + ln:]))
                c *= res[0][0]
                ops = ops[:j] + res[0][1] + ops[j + ln:]
            if alive:
                stack.append((c, ops))

    def normalize(self, elt):
        """elt: dict (src, ops) -> coeff.  Returns the same kind of dict in normal form."""
        res = {}
        for (src, ops), c in elt.items():
            out = defaultdict(Fraction)
            self.normalize_word(src, ops, out, Fraction(c))
            for o, cc in out.items():
                if cc != 0:
                    res[(src, o)] = res.get((src, o), 0) + cc
        return {k: v for k, v in res.items() if v != 0}

    def mul(self, x, y):
        """first x, then y"""
        out = defaultdict(Fraction)
        for (s1, o1), c1 in x.items():
            e1 = self.end(s1, o1)
            for (s2, o2), c2 in y.items():
                if e1 == s2:
                    out[(s1, tuple(o1) + tuple(o2))] += c1 * c2
        return dict(out)


def sub(x, y):
    """The difference `x - y` of two elements."""
    out = defaultdict(Fraction)
    for k, v in x.items():
        out[k] += v
    for k, v in y.items():
        out[k] -= v
    return {k: v for k, v in out.items() if v != 0}


def parse_state(s):
    """The strands of a state `"W2 V1 ..."`: `('r', m)` for the red strand `m`, counted from the
    left, and `('b', c)` for a black strand of the colour `c`."""
    st, m = [], 0
    for tok in s.split():
        if tok[0] == 'W':
            st.append(('r', m))
            m += 1
        elif tok[0] == 'V':
            st.append(('b', int(tok[1:])))
        else:
            raise ExportError('bad strand token %r' % tok)
    return tuple(st)


def dynkin_edges(typ, n):
    """Edges of the Dynkin diagram of type A_n, D_n or E_n (n = 6, 7, 8), Bourbaki labelling
    (for A and D as in `klrw_project`, `03_lib.py`), 1-based colours."""
    if typ == 'A':
        edges = [(i, i + 1) for i in range(1, n)]
    elif typ == 'D':
        edges = [(i, i + 1) for i in range(1, n - 1)] + [(n - 2, n)]
    elif typ == 'E' and n in (6, 7, 8):
        edges = [(1, 3), (2, 4)] + [(i, i + 1) for i in range(3, n)]
    else:
        raise ValueError('unsupported type %s%d' % (typ, n))
    return {frozenset(e) for e in edges}


def read_json(path):
    """The JSON data of `path`, gzip-compressed if the name ends in `.gz`."""
    with (gzip.open(path, 'rt', encoding='utf8') if path.endswith('.gz')
          else open(path, encoding='utf8')) as f:
        return json.load(f)


def case_type(d):
    """The letter of the type and the rank of the Dynkin diagram of an export: from its field
    `case` (e.g. `A3_w2`, `D4_w1`, `E6_w1`), else type A on the colours that occur."""
    n = max((int(tok[1:]) for s in d['summands'] for tok in s['state'].split()
             if tok[0] == 'V'), default=0)
    case = re.fullmatch(r'([ADE])([1-9][0-9]*)([_, ].*)?', d.get('case') or '')
    if not case:
        return 'A', n
    rank = int(case.group(2))
    require(n <= rank, 'the colour %d is not a vertex of the diagram of %s' % (n, d.get('case')))
    return case.group(1), rank


def crossings(tm, right):
    """The word of a term of an export, counted from 0, and the state in front of it, which is
    found by undoing the word from the right state `right`."""
    st, word = list(right), []
    for k in reversed(tm['word']):
        require(1 <= k < len(st), 'the crossing %r of %r is not from 1 to %d'
                % (k, tm, len(st) - 1))
        st[k - 1], st[k] = st[k], st[k - 1]
        word.append(k - 1)
    return word[::-1], st


def dot_position(st, name):
    """The position in the state `st` of the strand that a dot `x_c_n` of an export names: the
    strand `n` of the colour `c`, counted from 1."""
    _, col, idx = name.split('_')
    at = [p for p, s in enumerate(st) if s == ('b', int(col))]
    require(1 <= int(idx) <= len(at), 'the dot %s is on no strand of the state' % name)
    return at[int(idx) - 1]


def distinct_ids(d):
    """Raise `ExportError` if two summands of an export have the same id."""
    ids = [s['id'] for s in d['summands']]
    require(len(set(ids)) == len(ids), 'two summands have the same id')


def load(path, params_one=False, seed=1, data=None):
    """The algebra, the summands `{id: {state, g, h, type}}` and the components
    `{(src, tgt): element}` of an export; the parameters are 1 or random fractions.  `data`:
    the parsed file, if the caller has read it."""
    d = read_json(path) if data is None else data
    rnd = random.Random(seed)
    distinct_ids(d)
    typ, n = case_type(d)
    adj = dynkin_edges(typ, n)

    def val():
        if params_one:
            return Fraction(1)
        return Fraction(rnd.choice([2, 3, 5, 7, -2, -3, 11, 13]), rnd.choice([1, 3, 5, 7]))
    r = {i: val() for i in range(1, n + 1)}
    u = {i: val() for i in range(1, n + 1)}
    t = {}
    for e in adj:
        i, j = sorted(e)
        t[(i, j)] = val()
        t[(j, i)] = val()
    reds = [tok for tok in d['summands'][0]['state'].split() if tok[0] == 'W']
    red_labels = [{int(tok[1:]): 1} for tok in reds]
    A = Alg(adj, red_labels, r, t, u)

    def pval(name):
        """The value of a parameter from its name in the export."""
        p = name.split('_')
        if p[0] == 'r':
            return r[int(p[1])]
        if p[0] == 'u':
            return u[int(p[1])]
        return t[(int(p[1]), int(p[2]))]

    def elt(terms):
        """The element with the given terms of the export."""
        out = {}
        for tm in terms:
            word, st = crossings(tm, parse_state(tm['right_state']))
            left, ops = tuple(st), []
            for name, e in sorted(tm['dots'].items()):
                ops += [('d', dot_position(left, name))] * e
            ops += [('c', k) for k in word]
            c = Fraction(tm['coeff'])
            for name, e in tm['laurent'].items():
                c *= pval(name) ** e
            key = (left, tuple(ops))
            out[key] = out.get(key, 0) + c
        return out

    summ = {s['id']: dict(state=parse_state(s['state']), g=elt(s['idempotent']), h=s['h'],
                          type=s['type']) for s in d['summands']}
    comp = {(c['src'], c['tgt']): elt(c['element']) for c in d['differential']}
    return A, summ, comp


def check_ends(A, x, src, tgt, what):
    """Raise `ExportError` unless every word of `x` goes from the state `src` to `tgt`."""
    for st, ops in x:
        require(st == src and A.end(st, ops) == tgt, 'a term of %s has the wrong states' % what)


def squares(A, summ, comp):
    """The normal form of `d ; d` for every pair of summands that a path of two components
    joins."""
    out = defaultdict(list)
    for a, b in comp:
        out[a].append(b)
    for a in summ:
        acc = defaultdict(dict)
        for b in out[a]:
            for c in out[b]:
                for k, v in A.mul(comp[(a, b)], comp[(b, c)]).items():
                    acc[c][k] = acc[c].get(k, 0) + v
        for z in acc.values():
            yield A.normalize(z)


def check(A, summ, comp):
    """Print the results of the checks of a complex as `load` returns it; the result is the
    number of failures."""
    bad = 0
    for i, s in summ.items():
        g = s['g']
        check_ends(A, g, s['state'], s['state'], 'the idempotent of the summand %s' % i)
        bad += bool(sub(A.normalize(A.mul(g, g)), A.normalize(g)))
    print('idempotents not idempotent:', bad, 'of', len(summ), ' rule applications so far',
          A.steps)
    failed, bad = bad, 0
    for (a, b), x in comp.items():
        check_ends(A, x, summ[a]['state'], summ[b]['state'], 'the component %s -> %s' % (a, b))
        y = A.mul(A.mul(summ[a]['g'], x), summ[b]['g'])
        bad += bool(sub(A.normalize(y), A.normalize(x)))
    print('components not in g A g:', bad, 'of', len(comp), ' rule applications so far', A.steps)
    failed += bad
    nonzero = [bool(z) for z in squares(A, summ, comp)]
    print('d^2 nonzero at', sum(nonzero), 'of', len(nonzero), 'pairs;  total rule applications',
          A.steps)
    failed += sum(nonzero)
    if comp:
        # negative control: double one component (printed as information; it does not count)
        k0 = sorted(comp)[len(comp) // 3]
        doubled = {**comp, k0: {k: 2 * v for k, v in comp[k0].items()}}
        bad = sum(1 for z in squares(A, summ, doubled) if z)
        print('negative control (one component doubled): d^2 nonzero at', bad, 'pairs')
    return failed


def main():
    ap = argparse.ArgumentParser(description='Check an exported complex: the idempotents, the '
                                             'components and d ; d = 0.')
    ap.add_argument('path', help='the export, EXPORT.json or EXPORT.json.gz')
    ap.add_argument('one', nargs='?', choices=('one',),
                    help='check at the parameters 1, not at random ones')
    args = ap.parse_args()
    try:
        return 1 if check(*load(args.path, params_one=args.one is not None)) else 0
    except (OSError, ValueError) as err:
        sys.exit('klrw_reference_check: %s' % err)


if __name__ == '__main__':
    sys.exit(main())
