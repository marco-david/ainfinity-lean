"""Reference straightening for the KLRW algebra, written against the relations of
KLRW/KLRWAlgebra.lean (not against the klrw Sage package).

Words are in TIME order (first generator applied first), positions 0-based and relative to
the state at the moment the generator is applied.  ops: ('d', p) dot on strand p, ('c', k)
crossing of positions k, k+1.

Architecture mirrors the planned Lean one: a small set of local rules (each one a relation
constructor in context) and an unverified planner that picks which rule to apply where.
"""
import gzip, json, re, sys, random, itertools
from fractions import Fraction
from collections import defaultdict


class Alg:
    def __init__(self, adj, red_labels, r, t, u):
        self.adj = adj            # set of frozenset({i,j})
        self.red = red_labels     # list of dict colour -> n
        self.r, self.t, self.u = r, t, u
        self.steps = 0
        self.reds = {}            # state -> positions of its red strands (for `plan`)

    def is_adj(self, i, j):
        return frozenset((i, j)) in self.adj

    # ---- states -------------------------------------------------------------------------
    def after(self, st, op):
        if op[0] == 'd':
            return st
        k = op[1]
        if st[k][0] == 'r' and st[k + 1][0] == 'r':
            return st
        st = list(st)
        st[k], st[k + 1] = st[k + 1], st[k]
        return tuple(st)

    def state_before(self, src, ops, j):
        st = src
        for op in ops[:j]:
            st = self.after(st, op)
        return st

    def end(self, src, ops):
        return self.state_before(src, ops, len(ops))

    # ---- local rules: (state before sub-word, sub-word) -> list of (coeff, replacement) ----
    def rule(self, name, st, sub):
        self.steps += 1
        if name == 'dot_on_red':
            (_, p), = sub
            assert st[p][0] == 'r'
            return []
        if name == 'cross_two_red':
            (_, k), = sub
            assert st[k][0] == 'r' and st[k + 1][0] == 'r'
            return []
        if name == 'dot_dot':
            a, b = sub
            assert a[0] == 'd' and b[0] == 'd'
            return [(1, [b, a])]
        if name == 'cross_cross':
            (_, k), (_, l) = sub
            assert abs(k - l) >= 2
            return [(1, [('c', l), ('c', k)])]
        if name == 'dot_back':            # cross k, then dot p  ->  dot p', then cross k (+ corr)
            (c, k), (d, p) = sub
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
            (_, k), (_, k2) = sub
            assert k == k2
            a, b = st[k], st[k + 1]
            if a[0] == 'b' and b[0] == 'b':
                if a == b:
                    return []
                if self.is_adj(a[1], b[1]):
                    return [(self.t[(a[1], b[1])], [('d', k)]), (self.t[(b[1], a[1])], [('d', k + 1)])]
                return [(1, [])]
            if a[0] == 'r' and b[0] == 'b':
                n = self.red[a[1]].get(b[1], 0)
                return [(self.u[b[1]] ** n, [('d', k + 1)] * n)]
            if a[0] == 'b' and b[0] == 'r':
                n = self.red[b[1]].get(a[1], 0)
                return [(self.u[a[1]] ** n, [('d', k)] * n)]
            raise AssertionError('bigon of two reds')
        if name == 'braid':               # (k+1, k, k+1) -> (k, k+1, k) - C
            (_, k1), (_, k), (_, k1b) = sub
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

    # ---- planner (unverified in the Lean design) --------------------------------------------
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
    out = defaultdict(Fraction)
    for k, v in x.items():
        out[k] += v
    for k, v in y.items():
        out[k] -= v
    return {k: v for k, v in out.items() if v != 0}


def parse_state(s):
    st, m = [], 0
    for tok in s.split():
        if tok[0] == 'W':
            st.append(('r', m))
            m += 1
        else:
            st.append(('b', int(tok[1:])))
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
    with (gzip.open(path, 'rt') if path.endswith('.gz') else open(path)) as f:
        return json.load(f)


def load(path, params_one=False, seed=1):
    d = read_json(path)
    rnd = random.Random(seed)
    colours = sorted({int(tok[1:]) for s in d['summands'] for tok in s['state'].split() if tok[0] == 'V'})
    # the Dynkin diagram: the letter of the type and the rank in the field `case` (e.g.
    # `A3_w2`, `D4_w1`, `E6_w1`), else type A on the colours that occur
    typ, n = 'A', max(colours)
    case = re.fullmatch(r'([ADE])([1-9][0-9]*)([_, ].*)?', d.get('case', ''))
    if case:
        typ, rank = case.group(1), int(case.group(2))
        if rank < n:
            raise ValueError('the colour %d is not a vertex of the diagram of %s' % (n, d['case']))
        n = rank
    adj = dynkin_edges(typ, n)
    val = (lambda: Fraction(1)) if params_one else (lambda: Fraction(rnd.choice([2, 3, 5, 7, -2, -3, 11, 13]), rnd.choice([1, 3, 5, 7])))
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
        p = name.split('_')
        if p[0] == 'r':
            return r[int(p[1])]
        if p[0] == 'u':
            return u[int(p[1])]
        return t[(int(p[1]), int(p[2]))]

    def elt(terms):
        out = {}
        for tm in terms:
            right = parse_state(tm['right_state'])
            word = [k - 1 for k in tm['word']]
            # left state: undo the word from the right state
            st = list(right)
            for k in reversed(word):
                st[k], st[k + 1] = st[k + 1], st[k]
            left = tuple(st)
            ops = []
            for name, e in sorted(tm['dots'].items()):
                _, col, idx = name.split('_')
                pos = [p for p, s in enumerate(left) if s == ('b', int(col))][int(idx) - 1]
                ops += [('d', pos)] * e
            ops += [('c', k) for k in word]
            c = Fraction(tm['coeff'])
            for name, e in tm['laurent'].items():
                c *= pval(name) ** e
            key = (left, tuple(ops))
            out[key] = out.get(key, 0) + c
        return out

    summ = {s['id']: dict(state=parse_state(s['state']), g=elt(s['idempotent']), h=s['h'], type=s['type']) for s in d['summands']}
    comp = {(c['src'], c['tgt']): elt(c['element']) for c in d['differential']}
    return A, summ, comp


if __name__ == '__main__':
    path = sys.argv[1]
    one = len(sys.argv) > 2 and sys.argv[2] == 'one'
    A, summ, comp = load(path, params_one=one)
    bad = 0
    # 1. idempotents
    for i, s in summ.items():
        g = s['g']
        for (src, ops) in g:
            assert src == s['state'] and A.end(src, ops) == s['state'], i
        if sub(A.normalize(A.mul(g, g)), A.normalize(g)):
            bad += 1
    print('idempotents not idempotent:', bad, 'of', len(summ), ' rule applications so far', A.steps)
    failed = bad
    # 2. components in g_src A g_tgt
    bad = 0
    for (a, b), x in comp.items():
        for (src, ops) in x:
            assert src == summ[a]['state'] and A.end(src, ops) == summ[b]['state'], (a, b)
        y = A.mul(A.mul(summ[a]['g'], x), summ[b]['g'])
        if sub(A.normalize(y), A.normalize(x)):
            bad += 1
    print('components not in g A g:', bad, 'of', len(comp), ' rule applications so far', A.steps)
    failed += bad
    # 3. d^2 = 0
    out = defaultdict(list)
    for (a, b) in comp:
        out[a].append(b)
    bad = 0
    pairs = 0
    maxterms = 0
    for a in summ:
        acc = defaultdict(dict)
        for b in out[a]:
            for c in out[b]:
                z = A.mul(comp[(a, b)], comp[(b, c)])
                for k, v in z.items():
                    acc[c][k] = acc[c].get(k, 0) + v
        for c, z in acc.items():
            pairs += 1
            nz = A.normalize(z)
            maxterms = max(maxterms, len(nz))
            if nz:
                bad += 1
    print('d^2 nonzero at', bad, 'of', pairs, 'pairs;  total rule applications', A.steps)
    failed += bad
    if not comp:
        sys.exit(1 if failed else 0)
    # negative control: double one component (printed as information; it does not count)
    k0 = sorted(comp)[len(comp) // 3]
    comp[k0] = {k: 2 * v for k, v in comp[k0].items()}
    bad = 0
    for a in summ:
        acc = defaultdict(dict)
        for b in out[a]:
            for c in out[b]:
                z = A.mul(comp[(a, b)], comp[(b, c)])
                for k, v in z.items():
                    acc[c][k] = acc[c].get(k, 0) + v
        for c, z in acc.items():
            if A.normalize(z):
                bad += 1
    print('negative control (one component doubled): d^2 nonzero at', bad, 'pairs')
    sys.exit(1 if failed else 0)
