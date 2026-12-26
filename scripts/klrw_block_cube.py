#!/usr/bin/env python3
"""The cube of one block, generated one vertex at a time (docs/plan-type-e.md, §11.9).

The correction step of the reference construction (`correct` of `scripts/klrw_brane.py`) solves
one linear system over all pairs of vertices of a stable envelope.  This script computes the
same kind of differential for a stable envelope with one block (`left` or `right` empty) by the
recursion of the cube, as in the proof of existence in Lean (`KLRW.exists_hasCubeMaps`):

* the cube of a word is the cone of a map `F` between two copies of the cube of the word with
  one strand less, in which that strand is idle at the far left or at the far right;
* `F` is found vertex by vertex, in the order of the degree, from `d F + F d = 0`: a linear
  system with a few unknowns for each vertex.

The unknowns of a vertex are tried in five stages, the first four for each set of target
vertices before more targets are taken.  First the form that the small cases show
(`correct` on blocks of up to 9 strands, and the last stage on a block of 10 strands of `E6`):
`+1` or `-1` times one diagram without dots, the reduced diagram of a matching of the strands
in which pairs of strands of one colour, one of them bound at the source and the other at the
target, change places (*swaps*).  Then the reduced diagrams of all matchings of the strands of
the colours that change (a block of 14 strands of `E6` has components in which three strands
of one colour change places).  Then all basis elements without dots, then those with one dot.
If there is no solution of these forms, all basis elements of the right degree to the vertices
near the defect (tens of thousands of unknowns at 14 strands: too many for the solver).  If that
fails too the script stops with an error; nothing is guessed.

A component only depends on the strands that are not idle (they are at the far left of the
state), so the table of `F` for a word is used for every word that ends (or, for a left block,
begins) with it.  The tables are the whole differential: `2^m - 1` entries for a word of `m`
strands.

    python3 scripts/klrw_block_cube.py A 3 2 --right 2132 --compare
    python3 scripts/klrw_block_cube.py E 6 1 --all --sample 300

Nothing here is trusted.  The only output file is that of `--dump`, the tables for the comparison
with `scripts/klrw_gen`.  `scripts/klrw_cube.py --blocks` writes the cubes of the two blocks of a
state as certificates for Lean.
"""
import argparse
import itertools
import json
import os
import random
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_brane as kb  # noqa: E402


class NoSolution(Exception):
    """A vertex has no component of the expected form."""


def moved(elt, j):
    """The element with all positions moved by `j` (idle strands at the far left)."""
    return {tuple((kind, q + j) for kind, q in ops): v for ops, v in elt.items()}


def describe(stage, word, j, s, found):
    """The components `(target, coefficient, element)` that the stage with the name `stage` found
    for a vertex, as text."""
    lines = ['%s: word %s, level %d, vertex %s:' % (stage, word, j, ''.join(map(str, s)))]
    for t, v, x in sorted(found, key=lambda f: f[0]):
        lines.append('   to %s: %d * (%s)' % (''.join(map(str, t)), v, ' + '.join(
            '%d %s' % (c, ' '.join('%s%d' % o for o in ops)) for ops, c in x.items())))
    return '\n'.join(lines)


class BlockCube:
    """The cube of the stable envelope of `left`, `right`, one of which is empty."""

    # ((rank, edges, red labels), side, word) ->
    #   {suffix: [(target suffix, element without idle strands)]}
    tables = {}
    general = []  # the vertices that needed the last stage: (word, level, suffix, found)
    wide = 0  # the number of vertices that needed the second stage
    dotless = 0  # the number of vertices that needed the third or the fourth stage
    progress = 0  # report on stderr after this many vertices of a block (0: never)
    start = time.time()

    def __init__(self, alg, grad, wt, left, right):
        assert not left or not right, 'one block only'
        self.alg, self.grad, self.left, self.right = alg, grad, list(left), list(right)
        self.word, self.nl, self.m = list(left) + list(right), len(left), len(left) + len(right)
        # the strands in the order of the cone, the most significant first
        self.order = list(range(self.nl - 1, -1, -1)) if left else list(range(self.m))
        self.side = 'L' if left else 'R'
        self.shifts, self.absolute, self.solves = {}, {}, 0
        self.level = []
        weight = (wt.rank, tuple(grad.edges), tuple(grad.red_labels))
        for j in range(self.m):
            rest = tuple(self.word[i] for i in sorted(self.order[j:]))
            self.level.append(self.tables.setdefault((weight, self.side, rest), {}))
        self.reverse = [None] * self.m
        for j in range(self.m - 1, -1, -1):
            if len(self.level[j]) < 2 ** (self.m - j - 1):
                self.fill(j)
            rev = defaultdict(list)
            for s, comps in self.level[j].items():
                for t, _ in comps:
                    rev[t].append(s)
            self.reverse[j] = rev

    # -- vertices ------------------------------------------------------------------------------

    def marked(self, ind):
        nl = self.nl
        st = [i for i in range(nl - 1, -1, -1) if ind[i] == 0] + ['L']
        st += [i for i in range(nl) if ind[i] == 1]
        st += [nl + i for i in range(len(self.right)) if ind[nl + i] == 0] + ['R']
        st += [nl + i for i in range(len(self.right) - 1, -1, -1) if ind[nl + i] == 1]
        return st

    def state(self, ind):
        return tuple(('r', 0) if mk == 'L' else ('r', 1) if mk == 'R' else ('b', self.word[mk])
                     for mk in self.marked(ind))

    def edge(self, ind, i):
        """The uncorrected component that unbinds the strand `i`: target, word, sign."""
        new = ind[:i] + (0,) + ind[i + 1:]
        ops = tuple(('c', q) for q in kb.reduced_word(self.marked(ind), self.marked(new)))
        later = ind[:i] if self.side == 'L' else ind[i + 1:]
        return new, ops, -1 if sum(later) % 2 else 1

    def shift(self, ind):
        """The multidegree of the vertex, as in `stable_envelope`."""
        if ind not in self.shifts:
            if not any(ind):
                self.shifts[ind] = self.grad.zero
            else:
                new, ops, _ = self.edge(ind, ind.index(1))
                self.shifts[ind] = kb.vsub(self.shift(new), self.grad.ops(self.state(ind), ops))
        return self.shifts[ind]

    def swap_word(self, ind, tgt, swaps):
        """The reduced word from `ind` to `tgt` in which the strands of `swaps` change places;
        `None` if its degree is not that of a component."""
        change = {}
        for x, y in swaps:
            change[x], change[y] = y, x
        return self.matching_word(ind, tgt, change)

    def matching_word(self, ind, tgt, change):
        """The reduced word from `ind` to `tgt` in which the strand `change[x]` takes the place
        of the strand `x`; `None` if its degree is not that of a component."""
        marks = [change.get(mk, mk) for mk in self.marked(tgt)]
        ops = tuple(('c', q) for q in kb.reduced_word(self.marked(ind), marks))
        deg = kb.vsub(kb.vsub(self.shift(tgt), self.shift(ind)),
                      self.grad.ops(self.state(ind), ops))
        return None if self.grad.monomial(deg) is None else ops

    def suffix(self, ind, j):
        return tuple(ind[i] for i in self.order[j + 1:])

    def with_suffix(self, ind, j, bit, suffix):
        out = list(ind)
        out[self.order[j]] = bit
        for i, v in zip(self.order[j + 1:], suffix):
            out[i] = v
        return tuple(out)

    def components(self, j, s, free=None):
        """The components of the table of the level `j` at `s`, as elements of this word when
        `free` of the earlier strands are not bound (all of them by default).  These are at
        the far left of the state; the bound ones are to the right of all other strands."""
        free = j if free is None else free
        if (j, s, free) not in self.absolute:
            if len(self.absolute) > 200000:
                self.absolute.clear()
            self.absolute[(j, s, free)] = [(t, moved(x, free)) for t, x in self.level[j][s]]
        return self.absolute[(j, s, free)]

    def outgoing(self, ind, first=0):
        """The components from `ind` that unbind a strand of the level `first` or later."""
        free = first - sum(ind[i] for i in self.order[:first])
        for j in range(first, self.m):
            if ind[self.order[j]]:
                for t, x in self.components(j, self.suffix(ind, j), free):
                    yield self.with_suffix(ind, j, 0, t), x
            else:
                free += 1

    def incoming(self, ind, first):
        """The sources of the components into `ind` of the level `first` or later."""
        for j in range(first, self.m):
            if not ind[self.order[j]]:
                for s in self.reverse[j].get(self.suffix(ind, j), ()):
                    yield self.with_suffix(ind, j, 1, s)

    # -- the map `F` of one level ----------------------------------------------------------------

    def pairings(self, a, b):
        """The sets of swaps that explain the change from `a` to `b`."""
        removed = [x for x in range(self.m) if a[x] and not b[x]]
        added = [x for x in range(self.m) if b[x] and not a[x]]
        if len(removed) != len(added) + 1:
            return []
        options = [[x for x in removed if self.word[x] == self.word[y]] for y in added]
        out = []
        for choice in itertools.product(*options):
            if len(set(choice)) == len(choice):
                out.append(tuple(sorted(zip(choice, added))))
        return out

    def matchings(self, a, b):
        """All ways to match the strands of the colours that change from `a` to `b`, as maps
        from a strand to the strand that takes its place.  The swaps are among them."""
        removed = [x for x in range(self.m) if a[x] and not b[x]]
        added = [x for x in range(self.m) if b[x] and not a[x]]
        if len(removed) != len(added) + 1:
            return []
        colours = sorted({self.word[x] for x in removed + added})
        groups = [[x for x in range(self.m) if self.word[x] == c] for c in colours]
        out = []
        for perms in itertools.product(*(itertools.permutations(g) for g in groups)):
            change = {x: y for g, p in zip(groups, perms) for x, y in zip(g, p) if x != y}
            if change:
                out.append(change)
        return out

    def fill(self, j):
        """The table of the level `j`, by increasing degree, with the earlier strands idle."""
        rest = self.order[j + 1:]
        for size in range(len(rest) + 1):
            for ones in itertools.combinations(range(len(rest)), size):
                s = tuple(int(q in ones) for q in range(len(rest)))
                if s not in self.level[j]:
                    self.level[j][s] = self.solve(j, s)

    def defect(self, j, a, lead):
        """Minus `lead ; d + d ; F` from the vertex `a`, by target and word."""
        alg, src = self.alg, self.state(a)
        low = self.with_suffix(a, j, 0, self.suffix(a, j))
        rhs = defaultdict(lambda: defaultdict(int))
        for c, y in self.outgoing(low, j + 1):
            alg.mul(alg.one, src, lead, y, rhs[c], -1)
        for a2, x in self.outgoing(a, j + 1):
            for t, y in self.components(j, self.suffix(a2, j)):
                alg.mul(alg.one, src, x, y, rhs[self.with_suffix(a2, j, 0, t)], -1)
        return {(c, o): v for c, z in rhs.items() for o, v in z.items() if v}

    def candidates(self, a, b, stage):
        """The words of the unknowns from `a` to `b`."""
        if stage == 0:
            words = [self.swap_word(a, b, swaps) for swaps in self.pairings(a, b) if swaps]
            return [w for w in words if w is not None]
        if stage == 1:
            words = [self.matching_word(a, b, change) for change in self.matchings(a, b)]
            return [w for w in words if w is not None]
        deg = kb.vsub(self.shift(b), self.shift(a))
        words = [w for w, _ in kb.hom_basis(self.grad, self.state(a), self.state(b), deg)]
        if stage in (2, 3):
            return [w for w in words if sum(op[0] != 'c' for op in w) == stage - 2]
        return words

    def extend(self, a, src, j, low, ops, targets, stage, cands, columns, seen):
        """Add the unknowns of `stage` from `a` to `targets`, with their columns; `seen` are the
        pairs of a target and a word that were tried before."""
        alg = self.alg
        for b in targets:
            for w in self.candidates(a, b, stage):
                if (b, w) in seen or (b == low and w == ops):
                    continue
                seen.add((b, w))
                x = alg.element(alg.one, src, {w: 1})
                col = defaultdict(int)
                for c2, y in self.outgoing(b, j + 1):
                    for o, v in alg.mul(alg.one, src, x, y).items():
                        col[(c2, o)] += v
                cands.append((b, x))
                columns.append({key: v for key, v in col.items() if v})

    def search(self, j, a, src, low, ops, flat, stages):
        """A solution for the defect `flat` of the vertex `a` by the unknowns of `stages`, for four
        growing sets of targets: the stage that found it and the list of its terms `(target,
        coefficient, element)`, or `None`.  The edge to `low` with the word `ops` is no unknown."""
        cands, columns, seen_targets, seen_words = [], [], set(), set()
        frontier = {c for c, _ in flat}
        for _ in range(4):
            targets = sorted({b for c in frontier - seen_targets
                              for b in self.incoming(c, j + 1)})
            seen_targets |= frontier
            for stage in stages:
                self.extend(a, src, j, low, ops, targets, stage, cands, columns, seen_words)
                sol = kb.hm.IntSolver(columns).solve(dict(flat)) if columns else None
                if sol is not None:
                    return stage, [(cands[k][0], v, cands[k][1]) for k, v in sol.items()]
            frontier = {c for col in columns for c, _ in col}
        return None

    def report_progress(self):
        """Count a vertex, with a line on stderr after every `progress` vertices."""
        self.solves += 1
        if BlockCube.progress and self.solves % BlockCube.progress == 0:
            print('  %s: %d vertices solved, %d by all matchings, %d by basis elements with at '
                  'most one dot, %d by the last stage [%.0f s]' % (
                      ''.join(map(str, self.word)), self.solves, BlockCube.wide,
                      BlockCube.dotless, len(BlockCube.general), time.time() - BlockCube.start),
                  file=sys.stderr, flush=True)

    def record(self, j, s, stage, terms):
        """Count the vertex `s` of the level `j` for the stage that solved it, and report the
        solutions of the stages after the matchings."""
        if stage == 1:
            BlockCube.wide += 1
        if stage < 2:
            return
        found = (''.join(map(str, self.word)), j, s,
                 [(self.suffix(b, j), v, x) for b, v, x in terms])
        if stage == 4:
            BlockCube.general.append(found)
        else:
            BlockCube.dotless += 1
        if BlockCube.progress:
            print(describe('last stage' if stage == 4 else 'stage %d' % stage, *found),
                  file=sys.stderr, flush=True)

    def solve(self, j, s):
        """The components of `F` of the level `j` from the vertex with the suffix `s`, as in
        `tables`: the edge and a solution for its defect."""
        self.report_progress()
        alg = self.alg
        a = self.with_suffix((0,) * self.m, j, 1, s)
        src = self.state(a)
        low, ops, sign = self.edge(a, self.order[j])
        lead = alg.element(alg.one, src, {ops: sign})
        flat = self.defect(j, a, lead)
        result = {self.suffix(low, j): dict(lead)}
        if flat:
            # At each set of targets: swaps, all matchings, the basis elements without dots, those
            # with one dot; the full basis only if all four fail.
            found = (self.search(j, a, src, low, ops, flat, (0, 1, 2, 3))
                     or self.search(j, a, src, low, ops, flat, (4,)))
            if found is None:
                raise NoSolution('level %d of %s, vertex %s: no component found' %
                                 (j, ''.join(map(str, self.word)), s))
            stage, terms = found
            for b, v, x in terms:
                acc = result.setdefault(self.suffix(b, j), {})
                for o, c in x.items():
                    acc[o] = acc.get(o, 0) + v * c
            self.record(j, s, stage, terms)
        return [(t, moved({o: v for o, v in x.items() if v}, -j)) for t, x in result.items()
                if any(x.values())]

    # -- checks ----------------------------------------------------------------------------------

    def count(self):
        """The numbers of components: all, and those that are not edges."""
        total = other = 0
        for j in range(self.m):
            for s_, comps in self.level[j].items():
                total += len(comps) * 2 ** j
                other += (len(comps) - 1) * 2 ** j
        return total, other

    def square_row(self, ind):
        """The nonzero entries of `d ; d` from the vertex `ind`, and the number of products."""
        acc, prods = defaultdict(lambda: defaultdict(int)), 0
        src = self.state(ind)
        for b, x in self.outgoing(ind):
            for c, y in self.outgoing(b):
                self.alg.mul(self.alg.one, src, x, y, acc[c], 1)
                prods += 1
        return {c: z for c, z in acc.items() if any(z.values())}, prods


def dump_tables():
    """The tables of all blocks as data for JSON: for the side and the word, for each suffix
    (the bound strands as a string of `0` and `1`), the list of the targets with their elements;
    a word of an element is written `c3 d0 ...` in time order."""
    def text(elt):
        return [[' '.join('%s%d' % op for op in ops), v] for ops, v in sorted(elt.items())]
    return {'%s %s' % (side, ''.join(map(str, word))): {
        ''.join(map(str, s)): [[''.join(map(str, t)), text(x)] for t, x in sorted(comps)]
        for s, comps in table.items()} for (_, side, word), table in BlockCube.tables.items()}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('type')
    ap.add_argument('rank', type=int)
    ap.add_argument('minuscule', type=int)
    ap.add_argument('--left', help='the colours of a left block, "213243"')
    ap.add_argument('--right', help='the colours of a right block')
    ap.add_argument('--all', action='store_true', help='the two blocks of every weight')
    ap.add_argument('--max', type=int, default=99, help='skip blocks with more strands')
    ap.add_argument('--sample', type=int, help='check this many random rows of d ; d')
    ap.add_argument('--progress', type=int, default=0,
                    help='report on stderr after this many vertices of a block')
    ap.add_argument('--show', type=int, default=6,
                    help='print this many solutions of the last stage')
    ap.add_argument('--compare', action='store_true',
                    help='also print the number of components of `correct`')
    ap.add_argument('--dump', help='write the tables of all blocks to this JSON file')
    args = ap.parse_args()
    random.seed(0)
    BlockCube.progress, BlockCube.start = args.progress, time.time()
    wt = kb.MinusculeWeight(args.type, args.rank, args.minuscule)
    red_labels = [wt.k, wt.dual]
    grad, alg = kb.Multigrading(wt, red_labels), kb.Algebra(wt, red_labels)
    blocks = []
    if args.left:
        blocks.append(([int(c) for c in args.left], []))
    if args.right:
        blocks.append(([], [int(c) for c in args.right]))
    if args.all:
        tokens = ['W%d' % wt.k] + ['V%d' % c for c in wt.chain_down(wt.top)] + \
            ['W%d' % wt.dual]
        _, seq = kb.cup_data(args.type, args.rank, args.minuscule, tokens)
        seqs = kb.sequences(wt, seq)
        for mu in wt.linear_extension():
            left, right = seqs[mu]
            blocks += [(left, []), ([], right)]
        blocks = sorted({(tuple(le), tuple(ri)) for le, ri in blocks if le or ri},
                        key=lambda b: (len(b[0]) + len(b[1]), b))
    t_all = time.time()
    failed = 0
    for left, right in blocks:
        if len(left) + len(right) > args.max:
            continue
        t0 = time.time()
        cube = BlockCube(alg, grad, wt, list(left), list(right))
        t1 = time.time()
        m = cube.m
        inds = list(itertools.product((0, 1), repeat=m)) if m <= 12 else None
        if args.sample is None and inds is not None:
            rows = inds
        else:
            k = args.sample or 200
            rows = [tuple(random.randint(0, 1) for _ in range(m)) for _ in range(k)]
        bad = prods = 0
        for ind in rows:
            nonzero, k = cube.square_row(ind)
            bad += len(nonzero)
            prods += k
        failed += bad
        total, other = cube.count()
        line = ('%s | %s: %d vertices, %d components, %d not edges; %d new vertices solved, '
                '%d so far by all matchings, %d with at most one dot, %d by the last stage '
                '(%.1f s); d^2: %d rows, %d products, %d nonzero entries (%.1f s)' %
                (''.join(map(str, left)) or '-', ''.join(map(str, right)) or '-', 2 ** m, total,
                 other, cube.solves, BlockCube.wide, BlockCube.dotless, len(BlockCube.general),
                 t1 - t0, len(rows), prods, bad, time.time() - t1))
        if args.compare:
            ref = kb.correct(alg, grad, kb.stable_envelope(alg, grad, list(left), list(right), 0),
                             lambda *a: None, 'envelope')
            line += '; `correct`: %d components' % len(ref.comps)
        print(line)
        sys.stdout.flush()
    print('total %.0f s, %d tables' % (time.time() - t_all, len(BlockCube.tables)))
    if args.dump:
        # through a temporary file, so that an interrupted run leaves no truncated file
        with open(args.dump + '.tmp', 'w') as f:
            json.dump(dump_tables(), f, indent=0, sort_keys=True)
        os.replace(args.dump + '.tmp', args.dump)
    for found in BlockCube.general[:args.show]:
        print(describe('last stage', *found))
    return 1 if failed else 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except kb.BraneError as err:
        sys.exit('klrw_block_cube: %s' % err)
