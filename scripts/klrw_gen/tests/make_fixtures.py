#!/usr/bin/env python3
"""Fixtures for the differential tests of the Rust crate `klrw_gen`: random inputs with the
answers of the Python reference (`scripts/klrw_brane.py`, `scripts/klrw_homotopy.py`,
`scripts/klrw_lift.py`).

    python3 make_fixtures.py OUTDIR [CASE ...]

`CASE` is a name such as `A3w2`, or `solver`; without a name all fixtures are written, one file
`OUTDIR/<case>.json` each.  The seeds are fixed, so that the files only differ in the measured
times (the fields `python_us`).

Some random inputs are left out, by criteria that do not depend on the machine: words whose
normal form takes the reference more than `steps` rewriting steps (a product of two random
permutations of 18 strands can take it hours), bases with more than 3000 elements, and linear
systems with an answer beyond 62 bits or with intermediate results beyond 100 bits.  For `E7`
(29 strands) only normal forms and degrees are compared: the bases and the products of elements are
out of reach of the reference.

Encoding.  A strand is an integer: `c` for the black strand `('b', c)`, `-1 - m` for the red
strand `('r', m)`.  An operation is an integer: `k` for `('c', k)`, `128 + p` for `('d', p)`.
"""
import json
import math
import os
import random
import sys
import time
from collections import defaultdict

sys.dont_write_bytecode = True
SCRIPTS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, SCRIPTS)
import klrw_brane as kb  # noqa: E402
import klrw_lift  # noqa: E402

CASES = [('A', 3, 2), ('A', 4, 2), ('A', 5, 2), ('A', 5, 3), ('D', 4, 1), ('D', 5, 1),
         ('D', 5, 5), ('E', 6, 1), ('E', 6, 6), ('E', 7, 7)]
# the numbers of inputs for each of the two orders of the red labels:
# words, products, degrees, homs with an answer, homs of an arbitrary degree; and the largest
# number of rewriting steps for one word
SMALL = dict(steps=20000, nf=3000, mul=300, mono=1000, hom=300, hom_any=100)
SIZES = {'E6': dict(steps=10000, nf=1500, mul=300, mono=1000, hom=60, hom_any=20),
         'E7': dict(steps=10000, nf=300, mul=0, mono=1000, hom=0, hom_any=0)}


class TooLong(Exception):
    """The reference needs more than `steps` rewriting steps."""


class Algebra(kb.Algebra):
    """The reference algebra, which gives up on a word after `steps` calls of the planner."""

    def __init__(self, wt, red_labels, steps):
        super().__init__(wt, red_labels)
        self.calls = self.left_out = 0
        plan = self.one.plan

        def counted(src, ops):
            self.calls += 1
            if self.calls > steps:
                self.left_out += 1
                raise TooLong
            return plan(src, ops)
        self.one.plan = counted

    def nf(self, alg, src, ops):
        self.calls = 0
        return super().nf(alg, src, ops)


def enc_state(st):
    return [x if kind == 'b' else -1 - x for kind, x in st]


def enc_word(w):
    return [x if kind == 'c' else 128 + x for kind, x in w]


def enc_elt(x):
    return [[enc_word(w), c] for w, c in sorted(x.items())]


def end(src, word):
    for kind, k in word:
        if kind == 'c':
            src = kb.hm.cross_state(src, k)
    return src


class Sampler:
    """Random states, words and elements over the strands of the cup state."""

    def __init__(self, rnd, cup):
        self.rnd, self.cup, self.n = rnd, cup, len(cup)
        # the probabilities of an arbitrary rearrangement and of an arbitrary bijection: with
        # many strands most of these are out of reach of the reference
        self.wild = 0.5 if self.n <= 12 else 0.05

    def state(self):
        st = list(self.cup)
        self.rnd.shuffle(st)
        return tuple(st)

    def target(self, src):
        """A rearrangement of `src`: an arbitrary one or a few swaps away; the red strands
        keep their order, except for a few targets (words that cross them are zero)."""
        rnd, st = self.rnd, list(src)
        if rnd.random() < self.wild:
            rnd.shuffle(st)
        else:
            for _ in range(rnd.randint(0, 2 * self.n)):
                k = rnd.randrange(self.n - 1)
                st[k], st[k + 1] = st[k + 1], st[k]
        if rnd.random() < 0.95:
            reds = iter([d for d in src if d[0] == 'r'])
            st = [next(reds) if d[0] == 'r' else d for d in st]
        return tuple(st)

    def marks(self, src, tgt):
        """A random bijection of the strands that respects the labels: an arbitrary one, or
        the one that keeps the order of the strands of each label, up to 0-2 exchanges."""
        pos = defaultdict(list)
        for i, d in enumerate(src):
            pos[d].append(i)
        if self.rnd.random() < self.wild:
            for p in pos.values():
                self.rnd.shuffle(p)
        else:
            for p in pos.values():
                p.reverse()
            many = [p for p in pos.values() if len(p) > 1]
            for _ in range(self.rnd.randint(0, 2) if many else 0):
                p = self.rnd.choice(many)
                i, j = self.rnd.sample(range(len(p)), 2)
                p[i], p[j] = p[j], p[i]
        return [pos[d].pop() for d in tgt]

    def dots(self, src, most):
        black = [p for p, d in enumerate(src) if d[0] == 'b']
        return tuple(('d', p) for p in sorted(self.rnd.choices(black, k=self.rnd.randint(0, most))))

    def normal_word(self, src, tgt=None, most=3):
        tgt = self.target(src) if tgt is None else tgt
        cross = kb.reduced_word(list(range(self.n)), self.marks(src, tgt))
        return self.dots(src, most) + tuple(('c', k) for k in cross)

    def any_word(self):
        out = []
        for _ in range(self.rnd.randint(0, 25)):
            if self.rnd.random() < 0.25:
                out.append(('d', self.rnd.randrange(self.n)))
            else:
                out.append(('c', self.rnd.randrange(self.n - 1)))
        return tuple(out)

    def elt(self, src, tgt, terms):
        out = {}
        for _ in range(terms):
            out[self.normal_word(src, tgt, 2)] = self.rnd.choice([-3, -2, -1, 1, 2, 3])
        return out


def weight_fixture(typ, rank, k, wt, seq):
    return {'typ': typ, 'rank': rank, 'k': k, 'top': wt.top, 'bottom': wt.bottom,
            'dual': wt.dual, 'weights': [[mu, h] for mu, h in wt.weights.items()],
            'linear_extension': wt.linear_extension(),
            'chains': [[mu, wt.chain_down(mu), wt.chain_up(mu)] for mu in wt.weights],
            'cup': seq,
            'sequences': [[mu, a, b] for mu, (a, b) in kb.sequences(wt, seq).items()]}


def nf_fixture(sam, algebra, count):
    """Normal forms: a third random words, two thirds products of two normal words.  For the
    products also the length of the first word and the time of the reference (cold cache)."""
    out = []
    while len(out) < count:
        src = sam.state()
        if len(out) % 3 == 0:
            cut, word = -1, sam.any_word()
        else:
            w1 = sam.normal_word(src)
            cut, word = len(w1), w1 + sam.normal_word(end(src, w1))
        t0 = time.perf_counter()
        try:
            ans = algebra.nf(algebra.one, src, word)
        except TooLong:
            continue
        us = (time.perf_counter() - t0) * 1e6
        out.append({'src': enc_state(src), 'word': enc_word(word), 'cut': cut,
                    'ans': enc_elt(ans), 'python_us': round(us, 1)})
    return out


def mul_fixture(sam, algebra, count):
    out = []
    one = algebra.one
    while len(out) < count:
        a = sam.state()
        b = sam.target(a)
        c = sam.target(b)
        # normal forms of random elements, and as they are (`mul` does not need normal words)
        x = sam.elt(a, b, sam.rnd.randint(2, 4))
        y = sam.elt(b, c, sam.rnd.randint(2, 4))
        try:
            if sam.rnd.random() < 0.5:
                x = algebra.element(one, a, x)
            ans = algebra.mul(one, a, x, y)
        except TooLong:
            continue
        out.append({'src': enc_state(a), 'x': enc_elt(x), 'y': enc_elt(y), 'ans': enc_elt(ans)})
    return out


def grading_fixture(sam, grad, words, count):
    """Degrees of the words of the normal form test, and `monomial(deg) is not None` for
    random vectors, differences of degrees, and small changes of those."""
    rnd = sam.rnd
    ops, degs = [], []
    for src, word in words:
        # the reference has no degree for a dot on a red strand
        st, good = src, True
        for op in word:
            if op[0] == 'c':
                st = kb.hm.cross_state(st, op[1])
            elif st[op[1]][0] == 'r':
                good = False
        if good:
            degs.append(grad.ops(src, word))
            ops.append([enc_state(src), enc_word(word), degs[-1]])
    mono = []
    for i in range(count):
        if i % 4 == 0:
            v = tuple(rnd.randint(-2, 2) if rnd.random() < 0.5 else 0 for _ in range(grad.size))
        else:
            # for `i % 4` in {2, 3} the draw is kept so that the fixtures do not change
            v = kb.vsub(rnd.choice(degs), rnd.choice(degs))
            if i % 4 == 1:
                v = (0,) + v[1:]
            else:       # the degree of a word without dots plus a parameter monomial
                v = grad.mono_degree([rnd.randint(-2, 2) for _ in grad.params])
                if i % 4 == 3:
                    j = rnd.randrange(grad.size)
                    v = tuple(a + (b == j) * rnd.choice([-2, -1, 1, 2]) for b, a in enumerate(v))
        mono.append([v, grad.monomial(v) is not None])
    tables = []
    for _ in range(20):
        st = sam.state()
        tables.append([enc_state(st), [[p, q, e] for p, q, e in grad.pair_table(st)]])
    return {'ops': ops, 'monomial': mono, 'pair_tables': tables}


def basis_bound(grad, src, tgt, deg):
    """An upper bound for the length of `hom_basis`: for each bijection the number of the
    monomials in the dots of the degree that is left after its crossings."""
    table = [(p, q, dict(entries).get(0, 0)) for p, q, entries in grad.pair_table(src)]
    black = sum(d[0] == 'b' for d in src)
    total = 0
    for marks in kb.permutations_between(src, tgt):
        pos = [0] * len(src)
        for i, m in enumerate(marks):
            pos[m] = i
        rest = deg[0] - sum(x for p, q, x in table if pos[p] > pos[q])
        if rest >= 0:
            total += math.comb(rest // 2 + black - 1, black - 1)
    return total


def hom_fixture(sam, grad, count, count_any):
    out = []
    rnd = sam.rnd
    while len(out) < count + count_any:
        src = sam.state()
        if rnd.random() < 0.7:
            src = sam.cup
            for _ in range(rnd.randint(0, sam.n)):
                src = kb.hm.cross_state(src, rnd.randrange(sam.n - 1))
        tgt = sam.target(src)
        word = sam.normal_word(src, tgt, 2)
        deg = grad.ops(src, word)
        if len(out) >= count:
            j = rnd.randrange(grad.size)
            deg = tuple(a + (b == j) * rnd.choice([-2, -1, 1, 2]) for b, a in enumerate(deg))
            if rnd.random() < 0.3:
                deg = tuple(rnd.randint(-1, 1) for _ in deg)
        elif rnd.random() < 0.5:         # any other parameter monomial, the same answer
            deg = kb.vadd(deg, grad.mono_degree([rnd.randint(-1, 1) for _ in grad.params]))
        # with many strands the basis can be too large for the memory
        if sam.n > 12 and basis_bound(grad, src, tgt, deg) > 3000:
            continue
        t0 = time.perf_counter()
        ans = [w for w, _ in kb.hom_basis(grad, src, tgt, deg)]
        us = (time.perf_counter() - t0) * 1e6
        # `grad.ops` is not the degree of the bijection if the word crosses the red strands
        if len(ans) > 3000 or (len(out) < count and not ans):
            continue
        out.append({'src': enc_state(src), 'tgt': enc_state(tgt), 'deg': deg,
                    'ans': [enc_word(w) for w in ans], 'python_us': round(us, 1)})
    return out


def case_fixture(typ, rank, k):
    name = '%s%d' % (typ, rank)
    size = SIZES.get(name, SMALL)
    wt = kb.MinusculeWeight(typ, rank, k)
    tokens = (['W%d' % wt.k] + ['V%d' % c for c in wt.chain_down(wt.top)] + ['W%d' % wt.dual])
    wt, seq = kb.cup_data(typ, rank, k, tokens)
    cup = (('r', 0),) + tuple(('b', c) for c in seq) + (('r', 1),)
    data = {'case': '%sw%d' % (name, k), 'weight': weight_fixture(typ, rank, k, wt, seq),
            'algebra': []}
    for order, labels in enumerate(([wt.k, wt.dual], [wt.dual, wt.k])):
        rnd = random.Random('%s w%d %s %d' % (name, k, labels, order))
        sam = Sampler(rnd, cup)
        algebra, grad = Algebra(wt, labels, size['steps']), kb.Multigrading(wt, labels)
        part = {'red_labels': labels, 'nf': nf_fixture(sam, algebra, size['nf'])}
        words = [(tuple(('b', x) if x > 0 else ('r', -1 - x) for x in t['src']),
                  tuple(('c', x) if x < 128 else ('d', x - 128) for x in t['word']))
                 for t in part['nf']]
        part['left_out'] = algebra.left_out
        part['mul'] = mul_fixture(sam, algebra, size['mul'])
        part['grading'] = grading_fixture(sam, grad, words, size['mono'])
        part['hom_basis'] = hom_fixture(sam, grad, size['hom'], size['hom_any'])
        data['algebra'].append(part)
    return data


def enc_vec(x):
    return [[j, v] for j, v in sorted(x.items())]


def solver_fixture():
    rnd = random.Random('solver')
    out = []
    skipped = wide = 0
    while len(out) < 2000:
        i = len(out)
        big = i % 4 == 0
        rows, cols = rnd.randint(1, 60 if big else 15), rnd.randint(1, 90 if big else 20)
        fill = rnd.choice([1, 2, 3]) if big else rnd.choice([1, 2, 3, 5])
        vals = rnd.choice([[-1, 1], [-1, 1, 1, -1, 2, -3], [-3, -2, -1, 1, 2, 3]])
        columns = []
        for _ in range(cols):
            if len(columns) > 1 and rnd.random() < 0.15:        # rank-deficient
                a, b = rnd.sample(columns, 2)
                c = {r: a.get(r, 0) - b.get(r, 0) for r in set(a) | set(b)}
                columns.append({r: v for r, v in c.items() if v and abs(v) <= 3})
            else:
                support = rnd.sample(range(rows), min(rows, rnd.randint(0, 2 * fill)))
                columns.append({r: rnd.choice(vals) for r in support})
        rhs = defaultdict(int)
        if rnd.random() < 0.8:
            for c in rnd.sample(columns, min(cols, rnd.randint(0, 6))):
                t = rnd.randint(-3, 3)
                for r, v in c.items():
                    rhs[r] += t * v
        if rnd.random() < 0.25:
            rhs[rnd.randrange(rows)] += rnd.choice([-1, 1, 2])
        rhs = {r: v for r, v in rhs.items() if v}
        solver = kb.hm.IntSolver(columns)
        x = solver.solve(rhs)
        y = klrw_lift.solve(columns, rhs, True)
        kernel = solver.kernel()
        if (any(abs(v) >> 62 for z in kernel + [x or {}] for v in z.values())
                or any(abs(v) >> 100 for z in solver.L + solver.U + [solver.coords(rhs) or {}]
                       for v in z.values())):
            skipped += 1
            continue
        wide += any(abs(v) >> 63 for z in solver.L + solver.U for v in z.values())
        out.append({'columns': [enc_vec(c) for c in columns], 'rhs': enc_vec(rhs),
                    'solve': None if x is None else enc_vec(x),
                    'kernel': [enc_vec(k) for k in kernel],
                    'reduced': None if y is None else enc_vec(y)})
    return {'case': 'solver', 'solver': out, 'skipped': skipped, 'wide': wide}


def summary(data):
    if 'solver' in data:
        tests = data['solver']
        top = max([abs(v) for t in tests for k in t['kernel'] + [t['solve'] or []] for _, v in k])
        return ('%d systems (%d left out), %d without a solution, largest entry %d, '
                '%d with an echelon form beyond 64 bits' % (
                    len(tests), data['skipped'], sum(t['solve'] is None for t in tests), top,
                    data['wide']))
    out = []
    for part in data['algebra']:
        nf = [t for t in part['nf'] if t['cut'] >= 0]
        out.append('labels %s: nf %d (%d left out, %d zero, at most %d terms), '
                   'product %.0f us, mul %d, ops %d, monomial %d/%d, '
                   'hom %d (mean %.0f words, %.0f us)' % (
                       part['red_labels'], len(part['nf']), part['left_out'],
                       sum(not t['ans'] for t in part['nf']),
                       max(len(t['ans']) for t in part['nf']),
                       sum(t['python_us'] for t in nf) / len(nf), len(part['mul']),
                       len(part['grading']['ops']),
                       sum(ok for _, ok in part['grading']['monomial']),
                       len(part['grading']['monomial']), len(part['hom_basis']),
                       sum(len(t['ans']) for t in part['hom_basis'])
                       / max(1, len(part['hom_basis'])),
                       sum(t['python_us'] for t in part['hom_basis'])
                       / max(1, len(part['hom_basis']))))
    return '\n  '.join(out)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    outdir, names = sys.argv[1], sys.argv[2:]
    os.makedirs(outdir, exist_ok=True)
    jobs = [('%s%dw%d' % c, lambda c=c: case_fixture(*c)) for c in CASES]
    jobs.append(('solver', solver_fixture))
    unknown = set(names) - {name for name, _ in jobs}
    if unknown:
        sys.exit('unknown cases: %s' % sorted(unknown))
    for name, job in jobs:
        if names and name not in names:
            continue
        t0 = time.time()
        data = job()
        with open(os.path.join(outdir, name + '.json'), 'w') as f:
            json.dump(data, f, separators=(',', ':'))
        print('%s: %.0f s\n  %s' % (name, time.time() - t0, summary(data)), flush=True)


if __name__ == '__main__':
    main()
