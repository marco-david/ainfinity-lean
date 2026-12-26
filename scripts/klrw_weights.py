"""The weights of a minuscule representation of type A, D or E, the cup states, and the
multigrading of the KLRW algebra: the combinatorics that the scripts on cup branes share
(`scripts/klrw_brane.py` imports all names again).  The conventions are those of the docstring
of `scripts/klrw_brane.py`.  Standard library only; nothing here is trusted."""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_homotopy as hm  # noqa: E402
import klrw_reference_check as ref  # noqa: E402


class BraneError(Exception):
    """The input is not a cup state of a minuscule weight, or a step of the construction fails
    (a linear system without an integral solution, an Ext group that is not of rank 1)."""


def check_rank(typ, rank):
    """Raise `BraneError` if there is no Dynkin diagram of type `typ` (D or E) with this rank."""
    if typ == 'D' and rank < 4:
        raise BraneError('type D needs the rank 4 or more, not %d' % rank)
    if typ == 'E' and rank not in (6, 7, 8):
        raise BraneError('type E has the ranks 6, 7 and 8, not %d' % rank)


def check_strands(typ, rank, tokens):
    """Raise `BraneError` unless the rank fits the type and every token of the state is `Wc` or
    `Vc` with a vertex `c` of the diagram."""
    check_rank(typ, rank)
    for tok in tokens:
        if not re.fullmatch(r'[WV][1-9][0-9]*', tok) or int(tok[1:]) > rank:
            raise BraneError('the strand %r is not W or V with a number from 1 to the rank' % tok)


# ---------------------------------------------------------------------------------------------
# The weights of a minuscule representation
# ---------------------------------------------------------------------------------------------

class MinusculeWeight:
    """The weights of the representation of the fundamental weight `omega_k` of type `typ`,
    rank `rank` (Bourbaki labels, `ref.dynkin_edges`), in the coordinates of the fundamental
    weights.  `weights` maps each weight to its height (the sum of the coefficients of
    `lambda - mu` in the simple roots); `dual` is `k*`."""

    def __init__(self, typ, rank, k):
        check_rank(typ, rank)
        self.rank, self.k = rank, k
        self.edges = ref.dynkin_edges(typ, rank)
        self.nbrs = {c: {d for e in self.edges if c in e for d in e if d != c}
                     for c in range(1, rank + 1)}
        if any(r[k - 1] > 1 for r in self.positive_roots()):
            raise BraneError('the weight omega_%d of %s%d is not minuscule' % (k, typ, rank))
        lam = tuple(int(c == k) for c in range(1, rank + 1))
        self.top = lam
        self.weights = {lam: 0}
        todo = [lam]
        while todo:
            mu = todo.pop()
            for c in range(1, rank + 1):
                if mu[c - 1] == 1:
                    nu = self.lower(mu, c)
                    if nu not in self.weights:
                        self.weights[nu] = self.weights[mu] + 1
                        todo.append(nu)
        low = [mu for mu in self.weights if all(v <= 0 for v in mu)]
        assert len(low) == 1 and sorted(low[0]).count(-1) == 1, low
        self.bottom = low[0]
        self.dual = low[0].index(-1) + 1

    def positive_roots(self):
        """The positive roots in the coordinates of the simple roots (simply laced: `beta +
        alpha_j` is a root exactly when `<beta, alpha_j> = -1`)."""
        n = self.rank
        roots = {tuple(int(i == j) for i in range(n)) for j in range(n)}
        todo = list(roots)
        while todo:
            beta = todo.pop()
            for j in range(1, n + 1):
                pair = 2 * beta[j - 1] - sum(beta[d - 1] for d in self.nbrs[j])
                if pair == -1:
                    new = tuple(b + (i == j - 1) for i, b in enumerate(beta))
                    if new not in roots:
                        roots.add(new)
                        todo.append(new)
        return roots

    def lower(self, mu, c):
        """`mu - alpha_c`."""
        return tuple(m - (2 if d == c else (-1 if d in self.nbrs[c] else 0))
                     for d, m in enumerate(mu, 1))

    def raise_(self, mu, c):
        """`mu + alpha_c`."""
        return tuple(m + (2 if d == c else (-1 if d in self.nbrs[c] else 0))
                     for d, m in enumerate(mu, 1))

    def path(self, mu, seq):
        """The weights along the colours `seq` going down from `mu`, or None if a step is not a
        cover of the weight poset."""
        out = [mu]
        for c in seq:
            if mu[c - 1] != 1:
                return None
            mu = self.lower(mu, c)
            out.append(mu)
        return out

    def chain_down(self, mu):
        """The colours of the maximal chain from `mu` down to the lowest weight that always
        takes the smallest colour."""
        seq = []
        while mu != self.bottom:
            c = min(c for c in range(1, self.rank + 1) if mu[c - 1] == 1)
            seq.append(c)
            mu = self.lower(mu, c)
        return seq

    def chain_up(self, mu):
        """The colours of a maximal chain from `lambda` down to `mu` (built from `mu` upwards,
        always with the smallest colour)."""
        seq = []
        while mu != self.top:
            c = min(c for c in range(1, self.rank + 1) if mu[c - 1] == -1)
            seq.append(c)
            mu = self.raise_(mu, c)
        return seq[::-1]

    def linear_extension(self):
        """The weights in an order in which a larger weight comes first (Ivan:
        `pos_dual.linear_extension()`): by height, then by the coordinates."""
        return sorted(self.weights, key=lambda mu: (self.weights[mu], [-v for v in mu]))


def cup_data(case_letter, rank, case_weight, tokens):
    """Check that the tokens are a cup state of a minuscule weight: `W_k`, black strands along
    a maximal chain of the weight poset of `omega_k` from `omega_k` to `-omega_(k*)`, `W_(k*)`.
    Returns the weight data and the colours of the black strands; raises `BraneError`."""
    reds = [i for i, tok in enumerate(tokens) if tok[0] == 'W']
    if reds != [0, len(tokens) - 1]:
        raise BraneError('not a cup state: the general method needs exactly two red strands, '
                         'the first and the last strand')
    k, kd = int(tokens[0][1:]), int(tokens[-1][1:])
    if case_weight is not None and case_weight != k:
        raise BraneError('the case names the weight omega_%d, but the first red strand is '
                         'labeled W%d' % (case_weight, k))
    wt = MinusculeWeight(case_letter, rank, k)
    if kd != wt.dual:
        raise BraneError('not a cup state: the last red strand must be labeled by the dual '
                         'weight, W%d, not W%d' % (wt.dual, kd))
    seq = [int(tok[1:]) for tok in tokens[1:-1]]
    walk = wt.path(wt.top, seq)
    if walk is None or walk[-1] != wt.bottom:
        raise BraneError('not a cup state: the black strands %s are not the colours of a '
                         'maximal chain of the weights of omega_%d from omega_%d down to '
                         '-omega_%d' % (' '.join(tokens[1:-1]), k, k, wt.dual))
    return wt, seq


def sequences(wt, seq):
    """The left and right sequences of every weight (`standard_ebranes`)."""
    on_chain = {mu: j for j, mu in enumerate(wt.path(wt.top, seq))}
    out = {}
    for mu in wt.weights:
        if mu in on_chain:
            j = on_chain[mu]
            out[mu] = (list(seq[:j]), list(seq[j:]))
        else:
            out[mu] = (wt.chain_up(mu), wt.chain_down(mu))
    return out


# ---------------------------------------------------------------------------------------------
# Multigrading and parameter monomials
# ---------------------------------------------------------------------------------------------

class Multigrading:
    """The multigrading with all three scalings, as integer tuples indexed by `keys`, and the
    parameters `r_c`, `t_c_c'` (oriented edges), `u_c` (colours that label a red strand)."""

    def __init__(self, wt, red_labels):
        n = wt.rank
        self.wt, self.red_labels = wt, red_labels
        self.edges = sorted(tuple(sorted(e)) for e in wt.edges)
        self.framed = sorted(set(red_labels))
        keys = ['q'] + [('s', c) for c in range(1, n + 1)] + [('d', c) for c in range(1, n + 1)]
        keys += [('e', e) for e in self.edges] + [('w', c) for c in self.framed]
        self.keys = keys
        self.index = {key: i for i, key in enumerate(keys)}
        self.size = len(keys)
        self.params = [('r', c) for c in range(1, n + 1)]
        self.params += [('t', a, b) for a, b in self.edges] + [('t', b, a) for a, b in self.edges]
        self.params = self.params[:n] + sorted(self.params[n:])
        self.params += [('u', c) for c in self.framed]
        self.pindex = {p: i for i, p in enumerate(self.params)}
        self.zero = (0,) * self.size
        self.pdeg = [self.param_degree(p) for p in self.params]
        self.cache, self.pairs = {}, {}

    def param_degree(self, p):
        """The multidegree of the parameter `p`."""
        v = [0] * self.size
        if p[0] == 'r':
            v[self.index[('s', p[1])]] += 1
            v[self.index[('d', p[1])]] += 1
        elif p[0] == 't':
            v[self.index[('e', tuple(sorted(p[1:])))]] += 2
            v[self.index[('d', p[1])]] -= 1
        else:
            v[self.index[('w', p[1])]] += 2
            v[self.index[('d', p[1])]] -= 1
        return tuple(v)

    def cross(self, a, b):
        """The degree of the crossing of the strands `a`, `b` (`('b', colour)`, `('r', m)`)."""
        v = [0] * self.size
        if a[0] == 'b' and b[0] == 'b':
            if a == b:
                v[0] = -2
                v[self.index[('s', a[1])]] = 1
            elif b[1] in self.wt.nbrs[a[1]]:
                v[0] = 1
                v[self.index[('e', tuple(sorted((a[1], b[1]))))]] = 1
        elif a[0] != b[0]:
            red, black = (a, b) if a[0] == 'r' else (b, a)
            if self.red_labels[red[1]] == black[1]:
                v[0] = 1
                v[self.index[('w', black[1])]] = 1
        return v

    def ops(self, src, ops):
        """The multidegree of a time-order word from `src`."""
        key = (src, ops)
        if key in self.cache:
            return self.cache[key]
        v = [0] * self.size
        st = src
        for op in ops:
            if op[0] == 'd':
                v[0] += 2
                v[self.index[('d', st[op[1]][1])]] += 1
            else:
                k = op[1]
                for i, x in enumerate(self.cross(st[k], st[k + 1])):
                    v[i] += x
                st = hm.cross_state(st, k)
        out = tuple(v)
        if len(self.cache) > 500000:
            self.cache.clear()
        self.cache[key] = out
        return out

    def pair_table(self, st):
        """For the state `st`, the pairs of positions `p < q` whose crossing has a nonzero
        degree, with the nonzero entries `(index, value)` of that degree."""
        if st not in self.pairs:
            table = []
            for p in range(len(st)):
                for q in range(p + 1, len(st)):
                    v = self.cross(st[p], st[q])
                    entries = [(i, x) for i, x in enumerate(v) if x]
                    if entries:
                        table.append((p, q, entries))
            if len(self.pairs) > 100000:
                self.pairs.clear()
            self.pairs[st] = table
        return self.pairs[st]

    def mono_degree(self, exps):
        """The multidegree of the monomial with the exponents `exps`."""
        v = [0] * self.size
        for i, e in enumerate(exps):
            if e:
                for j, x in enumerate(self.pdeg[i]):
                    v[j] += e * x
        return tuple(v)

    def monomial(self, res):
        """The exponents (a tuple over `params`, integers of any sign) of the parameter
        monomial of degree `res`, or None if there is none."""
        if res[0] != 0:
            return None
        ix = self.index
        n = self.wt.rank
        exps = [0] * len(self.params)
        out = {}
        for c in range(1, n + 1):
            a = res[ix[('s', c)]]
            exps[self.pindex[('r', c)]] = a
            v = 0
            if c in self.framed:
                w = res[ix[('w', c)]]
                if w % 2:
                    return None
                v = w // 2
                exps[self.pindex[('u', c)]] = v
            out[c] = a - v - res[ix[('d', c)]]
        total = {}
        for e in self.edges:
            s = res[ix[('e', e)]]
            if s % 2:
                return None
            total[e] = s // 2
        alive = set(range(1, n + 1))
        nb = {c: set(self.wt.nbrs[c]) for c in alive}
        while len(alive) > 1:
            c = min(c for c in alive if len(nb[c]) == 1)
            (p,) = nb[c]
            b = out[c]
            exps[self.pindex[('t', c, p)]] = b
            back = total[tuple(sorted((c, p)))] - b
            exps[self.pindex[('t', p, c)]] = back
            out[p] -= back
            alive.discard(c)
            nb[p].discard(c)
        (last,) = alive
        if out[last] != 0:
            return None
        return tuple(exps)

    def name(self, i):
        """The name of the `i`-th parameter in the export format."""
        p = self.params[i]
        return '_'.join([p[0]] + [str(x) for x in p[1:]])


def vadd(u, v):
    return tuple(a + b for a, b in zip(u, v))


def vsub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def grad_zero(grad):
    """The exponents of the monomial 1."""
    return (0,) * len(grad.params)


def monomial_name(grad, m):
    """The monomial `m` as text."""
    return '*'.join('%s^%d' % (grad.name(i), e) if e != 1 else grad.name(i)
                    for i, e in enumerate(m) if e) or '1'


def crossing_grading(grad, a, b):
    """`crossing_grading` of `klrw/gradings.py` for two colours, or a colour and the left red
    strand (`'L'`)."""
    if b == 'L':
        return tuple(grad.cross(('b', a), ('r', 0)))
    return tuple(grad.cross(('b', a), ('b', b)))


def left_degree(grad, left):
    """The multidegree of the crossings among the strands `left` (their colours) and with the
    left red strand."""
    deg = grad.zero
    for j in range(len(left)):
        for i in range(j):
            deg = vadd(deg, crossing_grading(grad, left[i], left[j]))
        deg = vadd(deg, crossing_grading(grad, left[j], 'L'))
    return deg
