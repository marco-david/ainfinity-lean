"""Test of the resolution of the cup module by standard modules (docs/plan-type-e.md, §10).

Result: no failure for `sl₃ ω₁`, `sl₄ ω₂`, `sl₅ ω₂`, `D₄ ω₁`, `sl₆ ω₃` and `D₅ ω₅` (§10.7).
Now proved in Lean, in the mirror image (a red strand is the first strand of its block): the
basis of a standard module is `KLRW.KLRWObject.IsStandard.standardBasis`
(`KLRW/Standard/Basis.lean`), the exactness `KLRW.standardComplex_exact`
(`KLRW/Standard/Exact.lean`).

For a simply-laced case and each weight `mu` of the minuscule representation, the script builds
the standard module `Delta_mu` over the KLRW algebra `A` on the cuts of `shuffle_character.py`
(class `Standard`), with the action computed by `klrw_reference_check.py`, and tests over the
rational numbers:

1. The module: every defining relation of `KLRW/KLRWAlgebra.lean`, written here a second time
   and independently of the normalizer, on every basis element.
2. The rank a second time (`quotient_ranks`, small cases): that of a quotient of `A e_Y`, by
   linear algebra, against the number of cuts at every state.
3. The maps `Delta_mu -> Delta_(mu + alpha_i)` of §10.4 step 1: they commute with every
   generator of `A` on every basis element.
4. The composites of two maps, the signs of a cube, and `d^2 = 0`.
5. The homology at every state, by ranks over `Q`; the cokernel against the far class of the
   cup state; the determinants of the maps that §10.4 step 4 says are bijective.

Parameters: `one` (all equal to 1), `generic` (a different prime for each of the `r_i`,
`t_(ij)`, `u_i`; the Lean relations impose no constraint on them), or `NAME=0`, for example
`u2=0` or `t12=0` (the others generic): a parameter that is not a unit.  The complex can stay
exact then, but its cokernel need not be the cup module, because the rank of the cup module
(§8.5) needs units.

For a case with too many states, `support` as the third argument runs the tests at the states
where some module is not zero (elsewhere the complex is zero) and at a random sample of the
other states, where the ranks are compared with the numbers of cuts.

Two controls test the tests.  `sign` flips the sign of one map that is a side of a square, so
`d^2` must not be zero (the case needs a square: not `A_n ω₁`).  `relations` changes one
parameter at a time in the relations but not in the modules, and prints how many of the tests
of step 1 fail; they must fail for the parameters that enter the modules (for `sl₄ ω₂`: `r2`,
`u2`, `t21`, `t23`) and for no others.

Run: `python3 -I scripts/study/standard_modules.py A3_w2 one`, `... A3_w2 generic`,
`... A3_w2 u2=0`, `... A3_w2 generic sign`, `... A3_w2 generic relations`.  It reads no data files.
"""
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.dirname(HERE)]
import klrw_reference_check as ref  # noqa: E402
import shuffle_character as sc  # noqa: E402

QUOTIENT_LIMIT = 6      # the second computation of the rank runs up to this many strands
SAMPLE = 20000          # `support`: the number of random states outside the supports
CONTROLS = ("support", "relations", "sign")


# ---- the algebra ------------------------------------------------------------------------------

def primes():
    n = 2
    while True:
        if all(n % p for p in range(2, int(n ** .5) + 1)):
            yield n
        n += 1


def parameters(rank, adj, value):
    """The tables `r`, `u`, `t` with the entries `value(NAME)`, called in this order."""
    colours = range(1, rank + 1)
    r = {i: value(f"r{i}") for i in colours}
    u = {i: value(f"u{i}") for i in colours}
    t = {(i, j): value(f"t{i}{j}") for i in colours for j in colours
         if frozenset((i, j)) in adj}
    return r, u, t


def algebra(kind, rank, k, params):
    """The algebra of `klrw_reference_check` with red labels `k` and its dual."""
    adj = ref.dynkin_edges(kind, rank)
    gen = primes()

    def value(name):
        p = next(gen)
        return Fraction(0 if params == name + "=0" else 1 if params == "one" else p)
    r, u, t = parameters(rank, adj, value)
    values = list(r.values()) + list(u.values()) + list(t.values())
    if params not in ("one", "generic") and 0 not in values:
        raise SystemExit(f"unknown parameter in {params}")
    return ref.Alg(adj, [{k: 1}, {sc.dual(kind, rank, k): 1}], r, t, u)


def relations(alg, st):
    """The defining relations of `KLRW/KLRWAlgebra.lean` at the domain `st`, each a list of
    (coefficient, word) with sum zero.  Words are in time order: the reverse of the lists of
    `strandGenSeq`.  Left out: the relations between idempotents and `bad_comp`, which hold in
    any module graded by the states."""
    n, rels = len(st), []

    def d(p):
        return ("d", p)

    def c(q):
        return ("c", q)

    def power(m, i):
        return alg.red[m].get(i, 0)
    for p in range(n):
        if st[p][0] == "r":
            rels.append([(1, [d(p)])])
        rels.extend([(1, [d(p), d(q)]), (-1, [d(q), d(p)])] for q in range(p))
    for k in range(n - 1):
        (a, i), (b, j) = st[k], st[k + 1]
        same = a == b == "b" and i == j
        if a == b == "r":
            rels.append([(1, [c(k)])])
        rels.extend([(1, [c(k), c(m)]), (-1, [c(m), c(k)])] for m in range(k + 2, n - 1))
        rels.extend([(1, [c(k), d(p)]), (-1, [d(p), c(k)])] for p in range(n)
                    if p not in (k, k + 1))
        # dot_slide_left/right and dot_cross_left/right
        corr = alg.r[i] if same else 0
        rels.append([(1, [c(k), d(k)]), (-1, [d(k + 1), c(k)]), (-corr, [])])
        rels.append([(1, [d(k), c(k)]), (-1, [c(k), d(k + 1)]), (-corr, [])])
        # bigons
        twice = (1, [c(k), c(k)])
        if same:
            rels.append([twice])
        elif a == b == "b":
            if frozenset((i, j)) in alg.adj:
                rels.append([twice, (-alg.t[(i, j)], [d(k)]), (-alg.t[(j, i)], [d(k + 1)])])
            else:
                rels.append([twice, (-1, [])])
        elif a == "r" and b == "b":
            m = power(i, j)
            rels.append([twice, (-alg.u[j] ** m, [d(k + 1)] * m)])
        elif a == "b" and b == "r":
            m = power(j, i)
            rels.append([twice, (-alg.u[i] ** m, [d(k)] * m)])
    for k in range(n - 2):
        rel = [(1, [c(k), c(k + 1), c(k)]), (-1, [c(k + 1), c(k), c(k + 1)])]
        (a, i), (b, j), (a2, i2) = st[k:k + 3]
        if a == a2 == "b" and i == i2:
            if b == "b" and frozenset((i, j)) in alg.adj:
                rel.append((-alg.r[i] * alg.t[(i, j)], []))
            elif b == "r":
                m = power(j, i)
                rel.extend((-alg.r[i] * alg.u[i] ** m, [d(k + 2)] * (m - 1 - e) + [d(k)] * e)
                           for e in range(m))
        rels.append(rel)
    return rels


def check_normalizer(alg, states, trials):
    """The number of relations, multiplied by random words on both sides, that the normalizer
    does not send to zero, and the number tested."""
    rng, bad, count = random.Random(1), 0, 0

    def word(n):
        return [("c", rng.randrange(n - 1)) if rng.random() < .75 else ("d", rng.randrange(n))
                for _ in range(rng.randrange(6))]
    for _ in range(trials):
        src = rng.choice(states)
        before, after = word(len(src)), word(len(src))
        for rel in relations(alg, alg.end(src, before)):
            total = defaultdict(Fraction)
            for coeff, ops in rel:
                total[(src, tuple(before + ops + after))] += coeff
            bad += bool(alg.normalize(total))
            count += 1
    return bad, count


# ---- the standard modules ---------------------------------------------------------------------

def add(x, y, c):
    """`x += c y` for sparse vectors."""
    for key, v in y.items():
        w = x.get(key, 0) + c * v
        if w:
            x[key] = w
        else:
            x.pop(key, None)


def is_far(alg, a, b):
    return a[0] == b[0] == "b" and a != b and not alg.is_adj(a[1], b[1])


def far_words(alg, start):
    """The states reached from `start` by far crossings, each with a word."""
    seen, todo = {start: ()}, [start]
    for s in todo:
        for k in range(len(s) - 1):
            if is_far(alg, s[k], s[k + 1]):
                t = alg.after(s, ("c", k))
                if t not in seen:
                    seen[t] = seen[s] + (("c", k),)
                    todo.append(t)
    return seen


def sorting_word(order, offset):
    """A reduced word from the identity to the arrangement `order` of 0..len-1."""
    ops, row = [], list(order)
    for _ in row:
        for k in range(len(row) - 1):
            if row[k] > row[k + 1]:
                row[k], row[k + 1] = row[k + 1], row[k]
                ops.append(("c", k + offset))
    return tuple(reversed(ops))


class Standard:
    """The standard module of a weight.  Let `Y = u f v g` be a generator state (`u f` a left
    word and `v g` a right word).  The basis elements are the cuts `(Z, mask)`, where `mask` is
    the tuple of the positions of the left word: such an element is `S b_(U,V)`, where `U V` is
    the concatenation of the two words of the cut, `S` is the shuffle without crossings inside
    a block, and `b_(U,V)` is the far word `Y -> U V` applied to the generator.  A dot or
    crossing acts by straightening in `A`, where dots and non-far crossings inside a block kill
    `b_(U,V)`."""

    def __init__(self, alg, lefts, rights):
        self.alg, self.size = alg, len(lefts[0])
        self.lefts, self.rights = lefts, rights
        self.gen_state = lefts[0] + rights[0]
        n, m = len(self.gen_state), self.size
        self.gen = (self.gen_state, tuple(range(m)))
        fl, fr = far_words(alg, lefts[0]), far_words(alg, rights[0])
        if set(fl) != set(lefts) or set(fr) != set(rights):
            raise SystemExit("the words of a weight are not one far class")
        self.masks = [()]
        for p in range(n):
            self.masks = [q for x in self.masks for q in (x, x + (p,)) if len(q) <= m]
        self.masks = [x for x in self.masks if len(x) == m]
        self.words, self.at = {}, defaultdict(list)     # words from the generator
        self.source = {}
        for u, wu in fl.items():
            for v, wv in fr.items():
                far = wu + tuple(("c", k + m) for _, k in wv)
                for mask in self.masks:
                    right = [p for p in range(n) if p not in mask]
                    z = [None] * n
                    for p, x in zip(mask, u):
                        z[p] = x
                    for p, x in zip(right, v):
                        z[p] = x
                    z = tuple(z)
                    if z.index(("r", 0)) > z.index(("r", 1)):
                        continue
                    shuffle = self.shuffle(right)
                    key = (z, mask)
                    self.words[key] = far + shuffle
                    self.source[key] = (u + v, shuffle)
                    self.at[z].append(key)
        self.values, self.table = {}, {}

    def shuffle(self, right):
        """The shuffle that moves the strands of the right block to the positions `right`."""
        return tuple(("c", k) for j, t in enumerate(right)
                     for k in range(self.size + j - 1, t - 1, -1))

    def value(self, src, word):
        """The reduced word `word` (in normal form) applied to `b_src`."""
        key = (src, word)
        if key in self.values:
            return self.values[key]
        row = list(range(len(src)))
        for _, k in word:
            row[k], row[k + 1] = row[k + 1], row[k]
        m = self.size
        mask = tuple(p for p, x in enumerate(row) if x < m)
        right = [p for p, x in enumerate(row) if x >= m]
        inner = sorting_word([row[p] for p in mask], 0) + sorting_word(
            [row[p] - m for p in right], m)
        # the same permutation, with the crossings inside the blocks first
        out, st = {}, src
        for op in inner:
            if not is_far(self.alg, st[op[1]], st[op[1] + 1]):
                break
            st = self.alg.after(st, op)
        else:
            out[(self.alg.end(src, word), mask)] = Fraction(1)
        # that word is `word` plus shorter words
        straight = self.alg.normalize({(src, inner + self.shuffle(right)): 1})
        if straight.pop((src, word), 0) != 1:
            raise SystemExit("unexpected leading term")
        for (_, w), c in straight.items():
            if not w or w[0][0] == "c":
                assert len(w) < len(word)
                add(out, self.value(src, w), -c)
        self.values[key] = out
        return out

    def act_basis(self, key, op):
        res = self.table.get((key, op))
        if res is None:
            src, shuffle = self.source[key]
            res = {}
            for (_, w), c in self.alg.normalize({(src, shuffle + (op,)): 1}).items():
                if not w or w[0][0] == "c":         # a dot kills `b_src`
                    add(res, self.value(src, w), c)
            self.table[(key, op)] = res
        return res

    def act(self, x, ops):
        for op in ops:
            y = {}
            for key, c in x.items():
                add(y, self.act_basis(key, op), c)
            x = y
        return x

    def relation_failures(self, alg=None):
        """The basis elements and relations with a nonzero value, and the number tested."""
        bad, count = [], 0
        for z, keys in self.at.items():
            for rel in relations(alg or self.alg, z):
                for key in keys:
                    total = {}
                    for c, ops in rel:
                        add(total, self.act({key: Fraction(1)}, ops), c)
                    count += 1
                    if total:
                        bad.append((key, rel))
        return bad, count

    def generated(self):
        """Is every basis element the image of the generator under its word?"""
        return all(self.act({self.gen: Fraction(1)}, w) == {key: 1}
                   for key, w in self.words.items())


class Echelon:
    """A subspace, by a basis in echelon form."""

    def __init__(self):
        self.rows = {}

    def insert(self, x):
        x = dict(x)
        while x:
            lead = max(x)
            if lead not in self.rows:
                c = x[lead]
                self.rows[lead] = {k: v / c for k, v in x.items()}
                return True
            add(x, self.rows[lead], -x[lead])
        return False


def quotient_ranks(mod):
    """The rank at each state of `A e_Y / A R`, by linear algebra in `A` alone.  The quotient by
    the dots, `A e_Y / sum_p A y_p e_Y`, is free on the reduced words from `Y`; the rank of the
    submodule generated by the other relations of the generator (dots and non-far crossings
    after a far word) is subtracted."""
    alg, src, m = mod.alg, mod.gen_state, mod.size
    n = len(src)
    ops = [("c", k) for k in range(n - 1)] + [("d", p) for p in range(n)]
    memo = {}

    def act(x, op):
        y = {}
        for w, c in x.items():
            if (w, op) not in memo:
                memo[(w, op)] = {v: e for (_, v), e in
                                 alg.normalize({(src, w + (op,)): 1}).items()
                                 if not v or v[0][0] == "c"}
            add(y, memo[(w, op)], c)
        return y
    # all reduced words from `src`
    total, words, todo = Counter({src: 1}), {()}, [()]
    for w in todo:
        for op in ops[:n - 1]:
            for v in act({w: Fraction(1)}, op):
                if v not in words:
                    words.add(v)
                    todo.append(v)
                    total[alg.end(src, v)] += 1
    todo = []
    for far_l, wl in far_words(alg, src[:m]).items():
        for far_r, wr in far_words(alg, src[m:]).items():
            word = wl + tuple(("c", k + m) for _, k in wr)
            x, st = {(): Fraction(1)}, far_l + far_r
            for op in word:
                x = act(x, op)
            for op in ops:
                p = op[1]
                if op[0] == "d" or p != m - 1 and not is_far(alg, st[p], st[p + 1]):
                    todo.append((alg.after(st, op), act(x, op)))
    sub = defaultdict(Echelon)
    while todo:
        st, x = todo.pop()
        if x and sub[st].insert(x):
            todo.extend((alg.after(st, op), act(x, op)) for op in ops)
    return {st: total[st] - len(sub[st].rows) for st in total}


# ---- the complex ------------------------------------------------------------------------------

def determinant(rows):
    """The determinant of a square matrix of fractions."""
    rows, det = [list(r) for r in rows], Fraction(1)
    for i in range(len(rows)):
        p = next((q for q in range(i, len(rows)) if rows[q][i]), None)
        if p is None:
            return Fraction(0)
        if p != i:
            rows[i], rows[p], det = rows[p], rows[i], -det
        det *= rows[i][i]
        for q in range(i + 1, len(rows)):
            c = rows[q][i] / rows[i][i]
            if c:
                rows[q] = [a - c * b for a, b in zip(rows[q], rows[i])]
    return det


def strands(word):
    """The strands of a word of labels and the red strands `f`, `g`."""
    return tuple(("r", "fg".index(x)) if x in ("f", "g") else ("b", x) for x in word)


def labels(st):
    """The inverse of `strands`."""
    return tuple("fg"[x[1]] if x[0] == "r" else x[1] for x in st)


def show(st):
    return " ".join(map(str, labels(st)))


def build_modules(alg, kind, rank, k):
    """For each weight its left and right words, its standard module and its depth."""
    left, right = sc.chains(kind, rank, k), sc.chains(kind, rank, sc.dual(kind, rank, k))
    depth = {mu: len(ws[0]) for mu, ws in left.items()}
    plain, mods = {}, {}
    for mu, ws in left.items():
        lefts = [tuple(reversed(w)) + ("f",) for w in ws]
        rights = [tuple(reversed(w)) + ("g",) for w in right[tuple(-x for x in mu)]]
        plain[mu] = lefts, rights
        mods[mu] = Standard(alg, [strands(w) for w in lefts], [strands(w) for w in rights])
    return plain, mods, depth


def random_states(cup, count):
    """The distinct states among `count` random arrangements of the strands of `cup`."""
    rng, sample = random.Random(0), set()
    for _ in range(count):
        z = [x for x in cup if x[0] == "b"]
        rng.shuffle(z)
        for red in sorted(rng.sample(range(len(cup)), 2)):
            z.insert(red, ("r", 0 if ("r", 0) not in z else 1))
        sample.add(tuple(z))
    return sample


def states_to_test(alg, cup, far, mods, control):
    """All states, or (`support`) the states at which a module is not zero and a sample of the
    others."""
    if control == "support":
        support = set(far).union(*(mod.at for mod in mods.values()))
        states = sorted(support) + sorted(random_states(cup, SAMPLE) - support)
        print(f"  {len(mods)} weights, {len(support)} states in the support of a module and "
              f"{len(states) - len(support)} sampled states outside; far class of the cup state "
              f"{show(cup)}: {len(far)}", flush=True)
        return states
    seen, states = {cup}, [cup]
    for s in states:
        for q in range(len(s) - 1):
            t = alg.after(s, ("c", q))
            if t not in seen:
                seen.add(t)
                states.append(t)
    print(f"  {len(mods)} weights, {len(states)} states, far class of the cup state "
          f"{show(cup)}: {len(far)}")
    return states


def test_modules(mods, plain, depth, states):
    """Steps 1 and 2: the relations and the ranks of each module."""
    for mu, mod in mods.items():
        bad, count = mod.relation_failures()
        wrong = [z for z in states if len(mod.at.get(z, ())) != sc.cuts(labels(z), *plain[mu])]
        line = (f"  Delta_{mu} depth {depth[mu]}, generator {show(mod.gen_state)}: rank "
                f"{len(mod.words)}; relations: {len(bad)} failures of {count}; "
                f"generated by its generator: {mod.generated()}; "
                f"ranks not equal to cuts(): {len(wrong)}")
        if len(mod.gen_state) <= QUOTIENT_LIMIT:
            ranks = quotient_ranks(mod)
            wrong = [z for z in states if ranks.get(z, 0) != len(mod.at.get(z, ()))]
            line += f"; rank of A e_Y/AR not equal to cuts: {len(wrong)}"
        print(line, flush=True)
        for key, rel in bad[:3]:
            print("    relation fails at", show(key[0]), key[1], rel)


def control_relations(alg, mods):
    """The control `relations`: the failures of step 1 after a change of each parameter."""
    for table in "rut":
        for name in getattr(alg, table):
            other = ref.Alg(alg.adj, alg.red, dict(alg.r), dict(alg.t), dict(alg.u))
            getattr(other, table)[name] += 1
            bad = sum(len(mod.relation_failures(other)[0]) for mod in mods.values())
            print(f"  CONTROL: {table}{name} changed in the relations only: {bad} failures")


def build_map(alg, mod, target, i):
    """The map `mod -> target` for the label `i`, by the images of the basis elements; the
    pairs (basis element, generator of `A`) at which it is not linear; and the number of
    generators with first strand `i` that do not go to the basis element of the moved cut."""
    moved, n = tuple(range(1, mod.size)), len(mod.gen_state)
    # a state of the class of the generator whose first strand has the label `i`
    firsts = [key for key in mod.words if key[1] == mod.gen[1] and key[0][0] == ("b", i)]
    back = tuple(reversed(mod.words[firsts[0]]))    # far crossings: the inverse word
    image = target.act({(firsts[0][0], moved): Fraction(1)}, back)
    h = {key: target.act(image, w) for key, w in mod.words.items()}
    bad_basis = sum(h[key] != {(key[0], moved): 1} for key in firsts)
    failures = []
    for key in mod.words:
        for op in [("c", q) for q in range(n - 1)] + [("d", p) for p in range(n)]:
            left_side = {}
            for key2, c in mod.act_basis(key, op).items():
                add(left_side, h[key2], c)
            if left_side != target.act(h[key], (op,)):
                failures.append((key, op))
    return h, failures, bad_basis


def build_maps(alg, mods, rank):
    """Step 3: the maps `{(mu, nu): (label, map, sign)}`, and the failures of `build_map`."""
    maps, failures, bad_basis = {}, [], 0
    for mu, mod in mods.items():
        for i in range(1, rank + 1):
            if mu[i - 1] != -1:
                continue
            nu = tuple(mu[j - 1] + (2 if j == i else -1 if frozenset((i, j)) in alg.adj else 0)
                       for j in range(1, rank + 1))
            h, fails, wrong = build_map(alg, mod, mods[nu], i)
            failures.extend((mu, i, key, op) for key, op in fails)
            bad_basis += wrong
            # the sign of a cube: the number of smaller elements of the order ideal of `nu`
            smaller = sum(x[1] < i for x in mods[nu].lefts[0][:-1])
            maps[(mu, nu)] = i, h, (-1) ** smaller
    return maps, failures, bad_basis


def flip_sign(maps):
    """The control `sign`: change the sign of one map that is a side of a square."""
    edge = next(((a, b) for a, b in sorted(maps) if sum(x == -1 for x in a) > 1), None)
    if edge is None:
        raise SystemExit("the control `sign` needs a square of maps; this case has none")
    maps[edge] = maps[edge][:2] + (-maps[edge][2],)
    print("  CONTROL: the sign of one map is flipped")


def compose(h, h2):
    """The composite of two maps that are given by the images of the basis elements."""
    comp = {}
    for key, x in h.items():
        comp[key] = {}
        for key2, e in x.items():
            add(comp[key], h2[key2], e)
    return comp


def test_squares(alg, mods, maps):
    """Step 4: the kinds of the composites of two maps, and the pairs of weights at which `d^2`
    is not zero."""
    kinds, d2 = Counter(), []
    for mu, mod in mods.items():
        ends = defaultdict(list)
        for (a, b), (i, h, s) in maps.items():
            for (b2, c), (j, h2, s2) in maps.items():
                if a == mu and b2 == b:
                    ends[c].append((i, j, compose(h, h2), s * s2))
        for c, paths in ends.items():
            comps, total = [path[2] for path in paths], {key: {} for key in mod.words}
            for _, _, comp, s in paths:
                for key in mod.words:
                    add(total[key], comp[key], s)
            if any(total.values()):
                d2.append((mu, c))
            zero = not any(any(x.values()) for x in comps)
            i, j = paths[0][:2]
            what = "one path" if len(paths) == 1 else "two paths"
            what += ", adjacent labels" if alg.is_adj(i, j) else ", labels not adjacent"
            kinds[what + (", zero" if zero else ", equal and not zero" if len(paths) == 2 and
                          comps[0] == comps[1] else ", not zero")] += 1
    return kinds, d2


def differential_rank(mods, maps, depth, z, deg):
    """The rank at the state `z` of the differential from the modules of depth `deg`."""
    space = Echelon()
    for mu, mod in mods.items():
        if depth[mu] != deg:
            continue
        for key in mod.at.get(z, ()):
            row = {}
            for (a, b), (_, h, s) in maps.items():
                if a == mu:
                    add(row, {(b, key2): c for key2, c in h[key].items()}, s)
            space.insert(row)
    return len(space.rows)


def test_homology(mods, maps, depth, states, far):
    """Step 5: the total rank of the homology in each positive degree, where it is not zero,
    and the states at which the cokernel is not that of the cup module."""
    homology, positive, coker_bad = Counter(), [], []
    longest = max(depth.values())
    for z in states:
        size, rk = Counter(), Counter()
        for mu, mod in mods.items():
            size[depth[mu]] += len(mod.at.get(z, ()))
        for deg in range(1, longest + 1):
            rk[deg] = differential_rank(mods, maps, depth, z, deg)
        for deg in range(longest + 1):
            hom = size[deg] - rk[deg] - rk[deg + 1]
            if deg and hom:
                homology[deg] += hom
                positive.append((show(z), deg, hom))
            if deg == 0 and hom != (z in far):
                coker_bad.append((show(z), hom))
    return homology, positive, coker_bad


def test_pairing(mods, maps, states):
    """Step 5: the determinants of the maps for the label of the first strand of a state, and
    the number of places where such a map cannot be bijective."""
    dets, mismatches = Counter(), 0
    for z in states:
        if z[0][0] != "b":
            continue
        first = z[0][1]
        for (a, b), (i, h, _) in maps.items():
            if i != first:
                continue
            dom, cod = mods[a].at.get(z, []), mods[b].at.get(z, [])
            if len(dom) != len(cod):
                mismatches += 1
            elif dom:
                dets[determinant([[h[x].get(y, Fraction(0)) for y in cod] for x in dom])] += 1
        mismatches += sum(mu[first - 1] == 0 and z in mod.at for mu, mod in mods.items())
    return dets, mismatches


def main(case, params="one", control=None):
    if control not in (None,) + CONTROLS:
        raise SystemExit(f"unknown third argument {control}; known: {', '.join(CONTROLS)}")
    start = time.process_time()
    name, weight = case.split("_")
    kind, rank, k = name[0], int(name[1:]), int(weight[1:])
    alg = algebra(kind, rank, k, params)
    print(f"{case}, parameters {params}: r={[str(x) for x in alg.r.values()]} "
          f"u={[str(x) for x in alg.u.values()]} "
          f"t={ {a: str(x) for a, x in alg.t.items()} }")
    plain, mods, depth = build_modules(alg, kind, rank, k)
    cup = next(mods[mu].gen_state for mu in mods if depth[mu] == 0)
    far = set(far_words(alg, cup))
    states = states_to_test(alg, cup, far, mods, control)
    bad, count = check_normalizer(alg, states, 100)
    print(f"  normalizer against the Lean relations: {bad} failures of {count}")

    test_modules(mods, plain, depth, states)
    if control == "relations":
        control_relations(alg, mods)

    maps, failures, bad_basis = build_maps(alg, mods, rank)
    print(f"  maps: {len(maps)}; pairs (basis element, generator of A) at which a map is not "
          f"A-linear: {len(failures)}; generators with first strand i not sent to the basis "
          f"element of the moved cut: {bad_basis}")
    for mu, i, key, op in failures[:5]:
        print("    not linear:", mu, "label", i, "at", show(key[0]), key[1], op)
    if control == "sign":
        flip_sign(maps)

    kinds, d2 = test_squares(alg, mods, maps)
    print(f"  composites of two maps: {dict(kinds)}")
    print(f"  d^2 = 0: {not d2}" + (f"; fails for {d2[:5]}" if d2 else ""))

    homology, positive, coker_bad = test_homology(mods, maps, depth, states, far)
    print(f"  homology in positive degrees (degree: total rank over the states): "
          f"{dict(homology)}" + ("" if homology else " (exact)"))
    print(f"  states where the cokernel does not have rank one on the far class and zero "
          f"elsewhere: {len(coker_bad)}")
    for x in positive[:3] + coker_bad[:3]:
        print("    ", x)
    dets, mismatches = test_pairing(mods, maps, states)
    print(f"  the pairing of lower and upper weights (step 4): {mismatches} mismatches; "
          f"determinants: { {str(a): b for a, b in dets.items()} }")
    print(f"  CPU time {time.process_time() - start:.1f} s", flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:4])
