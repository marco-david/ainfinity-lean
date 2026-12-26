#!/usr/bin/env python3
"""Counts for the type E study (standalone; reads nothing outside this folder).

For a minuscule fundamental weight omega_k of a simply-laced type:
  * the weights of V(omega_k), the cup state (red, black strands along the chain that always
    takes the smallest colour, red omega_{k*}), the multiplicities of the colours;
  * the number of states (reds keep their order), the words between two states;
  * N(omega) = sum over weights mu, nu with mu - nu >= 0 of Kostant's p(mu - nu);
  * the cup class (states reached from the cup state by free crossings);
  * the covering by families of docs/plan-ten-strands.md section 6.2: number of families, rows
    per summand (sum of the generators), the largest family, and the number of states in the
    largest family.  `leaves` is a copy of the function in scripts/klrw_families.py, so its
    agreement with that script is not an independent check (`verify_cover.py` tests the
    covering by listing states).

Run: `python3 -I scripts/study/count.py E6w1 E7w7` (names: `CASES`; none: all cases).
"""
import sys
import math
from collections import Counter
from itertools import product


def edges(typ, n):
    if typ == 'A':
        return [(i, i + 1) for i in range(1, n)]
    if typ == 'D':
        return [(i, i + 1) for i in range(1, n - 1)] + [(n - 2, n)]
    if typ == 'E':
        return [(1, 3), (2, 4), (3, 4)] + [(i, i + 1) for i in range(4, n)]
    raise ValueError(typ)


class RootSystem:
    def __init__(self, typ, n):
        self.n = n
        self.E = edges(typ, n)
        self.nb = {c: set() for c in range(1, n + 1)}
        for a, b in self.E:
            self.nb[a].add(b)
            self.nb[b].add(a)
        # Cartan matrix
        self.C = [[2 if i == j else (-1 if j in self.nb[i] else 0) for j in range(1, n + 1)]
                  for i in range(1, n + 1)]
        self.pos = self._roots()

    def _roots(self):
        simple = [tuple(int(i == j) for i in range(self.n)) for j in range(self.n)]
        roots = set(simple)
        todo = list(simple)
        while todo:
            r = todo.pop()
            for j in range(self.n):
                # <r, alpha_j^vee> = sum_i r_i C[i][j]
                p = sum(r[i] * self.C[i][j] for i in range(self.n))
                s = tuple(r[i] - (p if i == j else 0) for i in range(self.n))
                if all(x >= 0 for x in s) and any(s) and s not in roots:
                    roots.add(s)
                    todo.append(s)
        return sorted(roots)


def minuscule(R, k):
    """weights of V(omega_k) as dicts: weight (fundamental coords) -> root-coords of lambda-mu"""
    n = R.n
    lam = tuple(int(c == k) for c in range(1, n + 1))
    W = {lam: (0,) * n}
    todo = [lam]
    while todo:
        mu = todo.pop()
        for c in range(1, n + 1):
            if mu[c - 1] == 1:
                nu = tuple(mu[i] - R.C[c - 1][i] for i in range(n))
                d = tuple(W[mu][i] + (i == c - 1) for i in range(n))
                if nu not in W:
                    W[nu] = d
                    todo.append(nu)
    return lam, W


def cup_state(R, k):
    lam, W = minuscule(R, k)
    n = R.n
    mu, chain = lam, []
    while True:
        cs = [c for c in range(1, n + 1) if mu[c - 1] == 1]
        if not cs:
            break
        c = cs[0]
        chain.append(c)
        mu = tuple(mu[i] - R.C[c - 1][i] for i in range(n))
    low = mu
    kstar = [c for c in range(1, n + 1) if low[c - 1] == -1]
    assert len(kstar) == 1 and sum(low) == -1
    return lam, W, chain, kstar[0]


def kostant_table(R, box):
    """p(beta) for 0 <= beta <= box (componentwise), as a dict keyed by tuples."""
    n = R.n
    dims = [b + 1 for b in box]
    size = 1
    for d in dims:
        size *= d
    strides = []
    s = 1
    for d in reversed(dims):
        strides.append(s)
        s *= d
    strides = strides[::-1]
    table = [0] * size
    table[0] = 1
    allidx = list(product(*[range(d) for d in dims]))  # lexicographic = increasing index
    for r in R.pos:
        if any(r[i] > box[i] for i in range(n)):
            continue
        off = sum(r[i] * strides[i] for i in range(n))
        for idx in allidx:
            if all(idx[i] >= r[i] for i in range(n)):
                j = sum(idx[i] * strides[i] for i in range(n))
                table[j] += table[j - off]
    return lambda beta: table[sum(beta[i] * strides[i] for i in range(n))]


def N_omega(R, W):
    n = R.n
    ds = list(W.values())
    box = tuple(max(d[i] for d in ds) for i in range(n))
    p = kostant_table(R, box)
    tot = 0
    for d1 in ds:          # mu = lam - d1
        for d2 in ds:      # nu = lam - d2 ; mu - nu = d2 - d1
            beta = tuple(d2[i] - d1[i] for i in range(n))
            if all(b >= 0 for b in beta):
                tot += p(beta)
    return tot


def free(R, a, b):
    """crossing of two neighbouring strands a, b is invertible (degree 0)"""
    if a[0] == 'r' and b[0] == 'r':
        return False
    if a[0] == 'r' or b[0] == 'r':
        red, blk = (a, b) if a[0] == 'r' else (b, a)
        return red[2] != blk[1]
    return a[1] != b[1] and b[1] not in R.nb[a[1]]


def cup_class(R, x0):
    seen = {x0}
    todo = [x0]
    while todo:
        x = todo.pop()
        for i in range(len(x) - 1):
            if free(R, x[i], x[i + 1]):
                y = x[:i] + (x[i + 1], x[i]) + x[i + 2:]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
    return seen


def leaves(x0, cup):
    """The covering: a copy of `leaves` of scripts/klrw_families.py that returns tuples (side,
    content of the outer block, middle strand, units, labels, multiplicities) in place of
    `Family` objects, and the number of nodes visited."""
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
        return math.prod(math.comb(mc, pc) for mc, pc in zip(m, p)) * (m[i] - p[i])

    def possible(p, a, side):
        if a[0] != 'r':
            return True
        j = a[1]
        other = [labels.index(r) for r in labels if r[0] == 'r' and
                 (r[1] < j if side == 'front' else r[1] > j)]
        return all(p[i] == m[i] for i in other)

    memo = {}
    sys.setrecursionlimit(100000)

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
    res = []
    for side, here, a in sorted(out):
        res.append((side, here, a, units(here, a), labels, m))
    return res, len(visited)


def covering(typ, n, k):
    """The cup state, its cup class, the families of `leaves` and the number of nodes."""
    R = RootSystem(typ, n)
    _, _, chain, kstar = cup_state(R, k)
    x0 = (('r', 0, k),) + tuple(('b', c) for c in chain) + (('r', 1, kstar),)
    cup = cup_class(R, x0)
    return (x0, cup) + leaves(x0, cup)


def two_block_contents(fams):
    """The families with two blocks (P + a | rest) as pairs (side, content of P + a)."""
    return {(side, tuple(x + (c == a) for c, x in zip(labels, here)))
            for side, here, a, _, labels, _ in fams}


def arrangements(cnt):
    """number of arrangements of a multiset of strands (reds distinct, cannot cross)"""
    nred = sum(v for c, v in cnt.items() if c[0] == 'r')
    nb = sum(cnt.values())
    num = math.factorial(nb)
    for c, v in cnt.items():
        if c[0] == 'b':
            num //= math.factorial(v)
    return num // math.factorial(nred)


def family_states(labels, m, here, a):
    P = Counter({c: k for c, k in zip(labels, here) if k})
    rest = Counter({c: mc - k for c, mc, k in zip(labels, m, here)})
    rest[a] -= 1
    rest = +rest
    return arrangements(P) * arrangements(rest)


def run(name, typ, n, k):
    R = RootSystem(typ, n)
    lam, W, chain, kstar = cup_state(R, k)
    x0, cup, fams, nodes = covering(typ, n, k)
    mult = Counter(chain)
    nstr = len(x0)
    states = arrangements(Counter(x0))
    words = math.prod(math.factorial(v) for v in mult.values())
    Nw = N_omega(R, W)
    rows = sum(f[3] for f in fams)
    big = max(fams, key=lambda f: f[3])
    maxstates = max(family_states(f[4], f[5], f[1], f[2]) for f in fams)
    sumstates = sum(family_states(f[4], f[5], f[1], f[2]) for f in fams)
    word = ' '.join(['W%d' % k] + ['V%d' % c for c in chain] + ['W%d' % kstar])
    print('%-8s strands %2d dim %3d black %2d mult %s' % (
        name, nstr, len(W), len(chain), [mult[c] for c in range(1, n + 1)]))
    print('   cup state %s' % word)
    print('   states %d (%.3g)  words %d  N(omega) %d  cup class %d' % (
        states, states, words, Nw, len(cup)))
    print('   dim*2^black %d (%.3g)' % (len(W) * 2 ** len(chain), len(W) * 2 ** len(chain)))
    print('   families %d  rows/summand %d  largest %d  states in families %d (largest %d)'
          '  nodes %d' % (len(fams), rows, big[3], sumstates, maxstates, nodes))
    print('   N*words = %d (%.3g)' % (Nw * words, Nw * words))
    sys.stdout.flush()
    return dict(fams=fams)


CASES = [
    ('sl4w2', 'A', 3, 2), ('sl5w2', 'A', 4, 2), ('so8w1', 'D', 4, 1), ('sl8w1', 'A', 7, 1),
    ('sl9w1', 'A', 8, 1), ('sl6w2', 'A', 5, 2), ('D5w1', 'D', 5, 1), ('sl6w3', 'A', 5, 3),
    ('D5w5', 'D', 5, 5), ('D6w1', 'D', 6, 1), ('sl7w2', 'A', 6, 2), ('sl7w3', 'A', 6, 3),
    ('D6w6', 'D', 6, 6), ('E6w1', 'E', 6, 1), ('E6w6', 'E', 6, 6), ('E7w7', 'E', 7, 7),
]


def find_case(name):
    """The entry of `CASES` with this name; stops if there is none."""
    for c in CASES:
        if c[0] == name:
            return c
    sys.exit('unknown case %s; known: %s' % (name, ' '.join(c[0] for c in CASES)))


if __name__ == '__main__':
    sel = sys.argv[1:]
    for case_name in sel:
        find_case(case_name)
    for c in CASES:
        if not sel or c[0] in sel:
            run(*c)
