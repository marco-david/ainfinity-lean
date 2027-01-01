#!/usr/bin/env python3
"""The resolution of a cup module from blocks that are built one strand at a time
(docs/strand-variant.md), as a certificate for Lean (`KLRW/Certificate/Strand/RawBlockCone.lean`).

Every standard module of the representation has the state `R w_a R w_b` with two words `w_a` and
`w_b` of black strands.  The script computes

* for both words a tower of blocks with one red strand.  A step adds the next strand `i`: with the
  block `M` so far, a chain map from `i M` (the strand on the left) to `M i` (the strand on the
  right) that lifts the diagram in which `i` moves from the left to the right, its cone, and a
  smaller retract of the cone, which is the next block;
* for every module a retract of the product of its two blocks;
* the components of the differential between the modules, one summand at a time, from
  `d ; d = 0`.

The retracts come from cancellation: where a component is an isomorphism between parts of two
summands, these parts are removed, and the summands get smaller idempotents.  This is a program for
small cases: the linear systems are solved over the integers in Python, and the parts that it looks
for come from pairs of equal strands.

    python3 scripts/klrw_strand_blocks.py A 3 2 "W2 V2 V1 V3 V2 W2" --out blocks.json

The command line is that of `scripts/klrw_cone.py`.  The signs are those of Lean: the cone of a
chain map `f` from `L` has the components `d` and `(-1)^h f` at the summands of `L` of degree `h`,
and a product of complexes has the differential `d ; 1 + (-1)^h 1 ; d`.  The script checks with the
reference normalizer that the whole complex squares to zero.  Nothing here is trusted: Lean checks
the file.

The format of the file is described in `KLRW/Certificate/Strand/Json.lean`, which reads it.
"""
import argparse
import functools
import os
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402
import klrw_complex as kc  # noqa: E402
import klrw_cone as kn  # noqa: E402
import klrw_lift as kl  # noqa: E402

ONE = {(): 1}


class Calculus:
    """The arithmetic for given red strands: elements are `{word: integer}` in normal form."""

    def __init__(self, wt, reds):
        self.alg, self.grad = kb.Algebra(wt, reds), kb.Multigrading(wt, reds)

    def element(self, st, x):
        return self.alg.element(self.alg.one, st, x)

    def mul(self, st, x, y, out=None, coeff=1):
        return self.alg.mul(self.alg.one, st, x, y, out, coeff)

    def basis(self, src, tgt, deg):
        return [self.element(src, {ops: 1}) for ops, _ in kb.hom_basis(self.grad, src, tgt, deg)]

    def degree(self, st, x):
        return self.grad.ops(st, next(iter(x)))


def clean(x):
    return {o: v for o, v in x.items() if v}


def add_to(m, key, x, coeff=1):
    """Add `coeff x` to the entry `key` of the matrix `m`."""
    out = defaultdict(int, m.get(key, {}))
    for o, v in x.items():
        out[o] += coeff * v
    m[key] = clean(out)
    if not m[key]:
        del m[key]


def moved(x, k):
    """The element with `k` strands added on the left."""
    return {tuple((kind, p + k) for kind, p in ops): v for ops, v in x.items()}


class Block:
    """A complex of summands with idempotents, the augmentation `u` to the state `point` and the
    lift `v` of its generator.  `shift[a]` is the degree of an element from `a` to the point."""

    def __init__(self, point):
        self.point, self.states, self.hs, self.idems, self.shift = point, [], [], [], []
        self.comps, self.u, self.v = {}, {}, {}

    def add(self, st, h, idem, shift):
        self.states.append(st)
        self.hs.append(h)
        self.idems.append(idem)
        self.shift.append(shift)

    def out(self):
        rows = defaultdict(list)
        for (a, b), x in sorted(self.comps.items()):
            rows[a].append((b, x))
        return rows


def single(calc, st):
    """The block with one summand."""
    m = Block(st)
    m.add(st, 0, ONE, calc.grad.zero)
    m.u[0], m.v[0] = ONE, ONE
    return m


def solve_rows(calc, src, tgt, rhs, choose, left):
    """The matrix `f` with `f ; d = rhs(f)` on the rows of the summands of `src`, in the order of
    the degrees: `rhs(a, f)` is the row `{c: element}` that has to be reached, `choose(a)` the list
    of the summands of `tgt` that may be used.  Every entry absorbs the idempotents."""
    f, rows = defaultdict(dict), tgt.out()
    for a in sorted(range(len(src.states)), key=lambda a: src.hs[a]):
        st = src.states[a]
        flat = {(c, o): v for c, z in rhs(a, f).items() for o, v in z.items() if v}
        if not flat:
            continue
        cands, columns = [], []
        for b in choose(a):
            for x in calc.basis(st, tgt.states[b], kb.vsub(left(a), tgt.shift[b])):
                x = calc.mul(st, x, tgt.idems[b])
                col = defaultdict(int)
                for c, y in rows[b]:
                    for o, v in calc.mul(st, x, y).items():
                        col[(c, o)] += v
                if x and clean(col):
                    cands.append((b, x))
                    columns.append(clean(col))
        sol = kl.solve(columns, flat, True) if columns else None
        if sol is None:
            raise kb.BraneError('no solution at the summand %d of degree %d' % (a, src.hs[a]))
        for b, x in kl.combination(cands, sol, defaultdict(int)).items():
            add_to(f[a], b, calc.mul(st, src.idems[a], x))
    return f


def place(calc, m, before, after):
    """The block with fixed strands on both sides."""
    k = len(before)
    out = Block(before + m.point + after)
    for st, h, e, sh in zip(m.states, m.hs, m.idems, m.shift):
        out.add(before + st + after, h, moved(e, k), sh)
    for name in ('comps', 'u', 'v'):
        setattr(out, name, {key: moved(x, k) for key, x in getattr(m, name).items()})
    return out


def cone(calc, right, left, f):
    """The cone of the chain map `f` from `left` to `right`."""
    n, out = len(right.states), Block(right.point)
    for m, dh in ((right, 0), (left, 1)):
        for st, h, e, sh in zip(m.states, m.hs, m.idems, m.shift):
            out.add(st, h + dh, e, sh)
    out.comps = dict(right.comps)
    out.comps.update({(n + a, n + b): x for (a, b), x in left.comps.items()})
    for (a, b), x in f.items():
        out.comps[(n + a, b)] = {o: (-1) ** left.hs[a] * v for o, v in x.items()}
    out.u, out.v = dict(right.u), dict(right.v)
    return out


def step_map(calc, left, right, move):
    """The chain map from `left` to `right` that lifts the element `move` of the points: in degree
    0 it is `u ; move ; v`."""
    f0 = defaultdict(dict)
    for a, x in left.u.items():
        for b, y in right.v.items():
            st = left.states[a]
            add_to(f0[a], b, calc.mul(st, calc.mul(st, x, move), y))
    base = calc.degree(left.point, move)
    for a in range(len(left.states)):
        left.shift[a] = kb.vadd(left.shift[a], base)
    rows = left.out()

    def rhs(a, f):
        row = defaultdict(lambda: defaultdict(int))
        for a2, x in rows[a]:
            for b, y in (f0 if left.hs[a2] == 0 else f)[a2].items():
                calc.mul(left.states[a], x, y, row[b])
        return row

    f = solve_rows(calc, left, right, rhs,
                   lambda a: [b for b in range(len(right.states)) if right.hs[b] == left.hs[a]],
                   lambda a: left.shift[a])
    f.update(f0)
    return {(a, b): x for a, z in f.items() for b, x in z.items()}


def pieces(calc, far, st):
    """Idempotents at the state `st`: the identity, and for every pair of equal strands that have
    only strands far from them in between, the two parts of the identity of the nilHecke algebra
    of the pair."""
    out = [ONE]
    for i, s in enumerate(st):
        for j in range(i + 1, len(st)):
            if s[0] == 'b' and st[j] == s:
                there = tuple(('c', k) for k in range(j - 1, i, -1))
                word = there + (('d', i + 1), ('c', i)) + there[::-1]
                for sign in (1, -1):
                    e = calc.element(st, {word: sign})
                    if calc.mul(st, e, e) == e:
                        rest = defaultdict(int, {o: -v for o, v in e.items()})
                        rest[()] += 1
                        out += [e, clean(rest)]
            if not far(s, st[j]):
                break
    return out


class Retract:
    """A smaller block `small` with maps `f` to the given block and `g` back, `f ; g = 1`, and the
    row `h` with `v_small ; f + h ; d = v`.  A component between two summands is cancelled where it
    is an isomorphism between parts of them."""

    def __init__(self, calc, far, big):
        self.calc, self.far, self.big, self.small = calc, far, big, big
        self.states, self.hs, self.shift = big.states, big.hs, big.shift
        self.idems = dict(enumerate(big.idems))
        self.d, self.u, self.v = dict(big.comps), dict(big.u), dict(big.v)
        self.f = {(a, a): e for a, e in enumerate(big.idems)}
        self.g, self.h, self.parts = dict(self.f), {}, {}

    def parts_at(self, a):
        """The parts of the summand `a` by the idempotents that commute with its own."""
        calc, st, e = self.calc, self.states[a], self.idems[a]
        if st not in self.parts:
            self.parts[st] = pieces(calc, self.far, st)
        out = []
        for z in self.parts[st]:
            x = calc.mul(st, e, z)
            if x and x == calc.mul(st, z, e) and x not in out:
                out.append(x)
        return out

    def partial_inverse(self, a, b):
        """`(p, y, q)` with idempotents `p` at `a` and `q` at `b` for which `y` is the inverse of
        `p ; x ; q`, where `x` is the component from `a` to `b`, or `None`."""
        calc, sa, sb = self.calc, self.states[a], self.states[b]
        basis = calc.basis(sb, sa, kb.vsub(self.shift[b], self.shift[a]))
        for e1 in self.parts_at(a) if basis else ():
            for e2 in self.parts_at(b):
                x = calc.mul(sa, calc.mul(sa, e1, self.d[(a, b)]), e2)
                cands = [calc.mul(sb, calc.mul(sb, e2, y), e1) for y in basis]
                cands = [y for y in cands if y]
                columns = [calc.mul(sa, calc.mul(sa, x, y), x) for y in cands]
                sol = kl.solve(columns, x, True) if x and columns else None
                if sol is not None:
                    y = kl.combination([(0, y) for y in cands], sol, defaultdict(int))[0]
                    y = calc.mul(sb, calc.mul(sb, y, x), y)
                    return calc.mul(sa, x, y), y, calc.mul(sb, y, x)
        return None

    def rows(self, m, c):
        """The row `c` of a matrix."""
        return [(d, z) for (c2, d), z in m.items() if c2 == c]

    def columns(self, m, d):
        """The column `d` of a matrix."""
        return [(c, z) for (c, d2), z in m.items() if d2 == d]

    def cut(self, m, c, e, source):
        """Multiply the row or the column `c` of a matrix with the idempotent `e`."""
        for key in [key for key in m if key[0 if source else 1] == c]:
            x, st = m.pop(key), self.states[key[0]]
            x = self.calc.mul(st, e, x) if source else self.calc.mul(st, x, e)
            if x:
                m[key] = x

    def cancel(self, a, b, p, y, q):
        """Remove the parts `p` of `a` and `q` of `b`, between which `d` has the inverse `y`.  With
        `r = 1 - p - q` the maps are `r ; (1 - d ; y)` and `(1 - y ; d) ; r`, and the new
        differential is `r ; (d - d ; y ; d) ; r`."""
        calc, st, point = self.calc, self.states, self.big.point
        back = [(c, calc.mul(st[c], z, y)) for c, z in self.columns(self.d, b)]
        forth = [(d, calc.mul(st[b], y, z)) for d, z in self.rows(self.d, a)]
        outof, f_a, g_b = self.rows(self.d, a), self.rows(self.f, a), self.columns(self.g, b)
        if b in self.v:
            w = calc.mul(point, self.v[b], y)
            for c, z in f_a:
                add_to(self.h, (0, c), calc.mul(point, w, z))
            for d, z in forth:
                add_to(self.v, d, calc.mul(point, self.v[b], z), -1)
        for c, z in back:
            for d, w in outof:
                add_to(self.d, (c, d), calc.mul(st[c], z, w), -1)
            for d, w in f_a:
                add_to(self.f, (c, d), calc.mul(st[c], z, w), -1)
        for c, z in g_b:
            for d, w in forth:
                add_to(self.g, (c, d), calc.mul(self.big.states[c], z, w), -1)
        for c, x in ((a, p), (b, q)):
            add_to(self.idems, c, x, -1)
            e = self.idems.get(c, {})
            for m, sides in ((self.d, (True, False)), (self.f, (True,)), (self.g, (False,))):
                for source in sides:
                    self.cut(m, c, e, source)
            if c in self.u:
                add_to(self.u, c, calc.mul(st[c], x, self.u[c]), -1)
            if c in self.v:
                add_to(self.v, c, calc.mul(point, self.v[c], x), -1)

    def run(self):
        """Cancel until no component can be cancelled, and return `self`."""
        todo = True
        while todo:
            todo = False
            for a, b in sorted(self.d):
                found = self.partial_inverse(a, b) if (a, b) in self.d else None
                if found:
                    self.cancel(a, b, *found)
                    todo = True
        new = {a: i for i, a in enumerate(sorted(self.idems))}
        small = Block(self.big.point)
        for a in new:
            small.add(self.states[a], self.hs[a], self.idems[a], self.shift[a])
        small.comps = {(new[a], new[b]): x for (a, b), x in self.d.items()}
        small.u = {new[a]: x for a, x in self.u.items()}
        small.v = {new[a]: x for a, x in self.v.items()}
        self.small = small
        self.f = {(new[a], b): x for (a, b), x in self.f.items()}
        self.g = {(a, new[b]): x for (a, b), x in self.g.items()}
        return self


class Tower:
    """The blocks for the beginnings of a word of colours, next to one red strand."""

    def __init__(self, calc, far, word, log):
        self.word, self.blocks, self.steps = word, [single(calc, (('r', 0),))], []
        for i in word:
            m, strand = self.blocks[-1], (('b', i),)
            right, left = place(calc, m, (), strand), place(calc, m, strand, ())
            move = calc.element(left.point, {tuple(('c', k) for k in range(len(m.point))): 1})
            f = step_map(calc, left, right, move)
            r = Retract(calc, far, cone(calc, right, left, f)).run()
            self.steps.append((i, f, r))
            self.blocks.append(r.small)
        log('  tower %s: %s summands' % (''.join(map(str, word)),
                                         ', '.join(str(len(m.states)) for m in self.blocks)))


def product(calc, m1, m2):
    """The product of two blocks with one red strand each, side by side."""
    k, n2 = len(m1.point), len(m2.states)

    def join(s1, s2):
        return s1 + tuple(('r', 1) if s[0] == 'r' else s for s in s2)

    def tensor(st, x, y):
        return calc.mul(st, x, moved(y, k))

    out = Block(join(m1.point, m2.point))
    for a in range(len(m1.states)):
        for b in range(n2):
            st = join(m1.states[a], m2.states[b])
            shift = calc.grad.zero
            out.add(st, m1.hs[a] + m2.hs[b], tensor(st, m1.idems[a], m2.idems[b]), shift)
    for (a, a2), x in m1.comps.items():
        for b, e in enumerate(m2.idems):
            st = out.states[a * n2 + b]
            out.comps[(a * n2 + b, a2 * n2 + b)] = tensor(st, x, e)
    for (b, b2), y in m2.comps.items():
        for a, e in enumerate(m1.idems):
            st = out.states[a * n2 + b]
            add_to(out.comps, (a * n2 + b, a * n2 + b2), tensor(st, e, y), (-1) ** m1.hs[a])
    for a, x in m1.u.items():
        for b, y in m2.u.items():
            out.u[a * n2 + b] = tensor(out.states[a * n2 + b], x, y)
    for a, x in m1.v.items():
        for b, y in m2.v.items():
            out.v[a * n2 + b] = tensor(out.point, x, y)
    set_shifts(calc, out)
    return out


def set_shifts(calc, m):
    """The shifts of the summands, from the augmentation and the components."""
    shift = {a: calc.degree(m.states[a], x) for a, x in m.u.items()}
    for (a, b), x in sorted(m.comps.items(), key=lambda c: m.hs[c[0][0]]):
        if a not in shift and b in shift:
            shift[a] = kb.vadd(shift[b], calc.degree(m.states[a], x))
    if len(shift) < len(m.states):
        raise kb.BraneError('the product is not connected')
    m.shift = [shift[a] for a in range(len(m.states))]


class Resolution:
    """The towers, the blocks of the modules and the components between them."""

    def __init__(self, wt, seq, log):
        self.wt, self.log = wt, log
        self.far = functools.partial(kn.is_far, wt)
        calcs = [Calculus(wt, [wt.dual]), Calculus(wt, [wt.k])]
        self.calc = Calculus(wt, [wt.dual, wt.k])
        words = []
        for left, right in kb.sequences(wt, seq).values():
            words.append((tuple(reversed(right)), tuple(left)))
        words.sort(key=lambda w: len(w[1]))
        # the two red strands have the same label if the weight is self-dual
        self.towers, self.which = [], []
        for side in (0, 1):
            same = side == 1 and wt.dual == wt.k
            todo = {w[s] for w in words for s in ((0, 1) if wt.dual == wt.k else (side,))}
            self.which.append(self.which[0] if same else
                              self.make_towers(calcs[side], todo))
        self.blocks, self.total = [], Block(None)
        for w in words:
            self.attach(w)

    def make_towers(self, calc, words):
        """Towers that contain all the words as beginnings: `{word: (tower, length)}`."""
        where = {}
        for w in sorted(words, key=lambda w: (-len(w), w)):
            if w not in where:
                self.towers.append(Tower(calc, self.far, w, self.log))
                for n in range(len(w) + 1):
                    where.setdefault(w[:n], (len(self.towers) - 1, n))
        return where

    def attach(self, words):
        """The block of the next module and its components to the blocks before."""
        calc, total = self.calc, self.total
        refs = [self.which[side][w] for side, w in enumerate(words)]
        parts = [self.towers[t].blocks[n] for t, n in refs]
        r = Retract(calc, self.far, product(calc, *parts)).run()
        new, level, start = r.small, len(words[1]), len(total.states)
        fixed, rows, base = defaultdict(dict), new.out(), None
        for point, lv, lo, block in self.blocks:
            if lv != level - 1:
                continue
            move = kn.move_elt(self.wt, calc.alg, new.point, point)
            if not move:
                continue
            base = kb.vadd(total.shift[lo + min(block.u)],
                           kb.vsub(calc.degree(new.point, move), block.shift[min(block.u)]))
            for a, x in new.u.items():
                st = new.states[a]
                for b, y in block.v.items():
                    add_to(fixed[a], lo + b, calc.mul(st, calc.mul(st, x, move), y))
        if base is None:
            base = calc.grad.zero
        below = {lo + b for _, lv, lo, block in self.blocks if lv == level - 1
                 for b in range(len(block.states))}
        out = total.out()

        def rhs(a, f):
            row = defaultdict(lambda: defaultdict(int))
            for a2, x in rows[a]:
                for z in (fixed, f):
                    for b, y in z[a2].items():
                        calc.mul(new.states[a], x, y, row[b], -1)
            for b, x in fixed[a].items():
                for c, y in out[b]:
                    calc.mul(new.states[a], x, y, row[c], -1)
            return row

        f = solve_rows(
            calc, new, total, rhs,
            lambda a: [b for b in range(start) if total.hs[b] == level + new.hs[a] - 1
                       and not (new.hs[a] == 0 and b in below)
                       and not self.same_level(b, level)],
            lambda a: kb.vadd(base, new.shift[a]))
        for m in (fixed, f):
            for a, z in m.items():
                for b, x in z.items():
                    add_to(total.comps, (start + a, b), x)
        for st, h, e, sh in zip(new.states, new.hs, new.idems, new.shift):
            total.add(st, level + h, e, kb.vadd(base, sh))
        for (a, b), x in new.comps.items():
            total.comps[(start + a, start + b)] = x
        self.blocks.append((new.point, level, start, new))
        self.__dict__.setdefault('retracts', []).append((refs, r))
        self.log('  block %s: %d summands, a retract of %d' % (
            kc.state_str(['W%d' % self.wt.dual, 'W%d' % self.wt.k], new.point),
            len(new.states), len(r.big.states)))

    def same_level(self, b, level):
        return any(lv == level and lo <= b < lo + len(block.states)
                   for _, lv, lo, block in self.blocks)

    def check(self):
        """Raise `BraneError` unless the whole complex squares to zero."""
        total, calc = self.total, self.calc
        rows = total.out()
        for a, st in enumerate(total.states):
            acc = defaultdict(lambda: defaultdict(int))
            for b, x in rows[a]:
                for c, y in rows[b]:
                    calc.mul(st, x, y, acc[c])
            if any(clean(z) for z in acc.values()):
                raise kb.BraneError('the differential does not square to zero')


# ---------------------------------------------------------------------------------------------
# The file
# ---------------------------------------------------------------------------------------------

def element_json(x):
    """The terms `[coefficient, generators]`: `k` is a crossing, `-(k + 1)` a dot, and the
    generator that is applied last comes first."""
    return [[c, [-k - 1 if kind == 'd' else k for kind, k in ops[::-1]]]
            for ops, c in sorted(x.items())]


def matrix_json(m):
    return [[a, b, element_json(x)] for (a, b), x in sorted(m.items())]


def state_json(st):
    return [-x - 1 if kind == 'r' else x - 1 for kind, x in st]


def retract_json(r):
    m = r.small
    return {'summands': [[h, state_json(st), element_json(e)]
                         for h, st, e in zip(m.hs, m.states, m.idems)],
            'components': matrix_json(m.comps),
            'augmentation': matrix_json({(a, 0): x for a, x in m.u.items()}),
            'lift': matrix_json({(0, a): x for a, x in m.v.items()}),
            'inclusion': matrix_json(r.f), 'retraction': matrix_json(r.g),
            'homotopy': matrix_json(r.h)}


def export(case, res):
    """The certificate as a dictionary for JSON."""
    maps = defaultdict(dict)
    for (a, b), x in res.total.comps.items():
        k, l = (max(i for i, blk in enumerate(res.blocks) if blk[2] <= c) for c in (a, b))
        if k != l:
            maps[(k, l)][(a - res.blocks[k][2], b - res.blocks[l][2])] = x
    return {
        'source': 'scripts/klrw_strand_blocks.py', 'case': case,
        'towers': [[dict(retract_json(r), letter=i - 1, map=matrix_json(f))
                    for i, f, r in t.steps] for t in res.towers],
        'blocks': [dict(retract_json(r), fst=list(refs[0]), snd=list(refs[1]))
                   for refs, r in res.retracts],
        'maps': [[k, l, matrix_json(m)] for (k, l), m in sorted(maps.items())]}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int, help='the number k of the minuscule weight')
    ap.add_argument('state', help='the cup state of the reference case, "W2 V2 V1 V3 V2 W2"')
    ap.add_argument('--out', help='the JSON file to write')
    args = ap.parse_args()
    t0 = time.time()
    case = '%s%d, w%d, blocks built one strand at a time' % (args.type, args.rank, args.minuscule)
    try:
        wt, seq = kb.cup_data(args.type, args.rank, args.minuscule, args.state.split())
        print(case)
        res = Resolution(wt, seq, print)
        res.check()
    except kb.BraneError as err:
        sys.exit('klrw_strand_blocks: %s' % err)
    print('  %d blocks, %d summands, %d components; squares to zero (%.1f s)' % (
        len(res.blocks), len(res.total.states), len(res.total.comps), time.time() - t0))
    if args.out:
        kc.write_json(args.out, export(case, res))
        print('  wrote %s' % args.out)


if __name__ == '__main__':
    main()
