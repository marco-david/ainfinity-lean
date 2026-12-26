"""States, normal words, monomials and degrees of the KLRW algebra, for the solver of witnesses
(`scripts/klrw_homotopy.py`) and the scripts that use it.  Mirrors
`KLRW/Straightening/BasisWords.lean`.  Standard library only.

A state is a tuple of `('r', m)` and `('b', colour)`, colours from 1.  Words in time order are
tuples of `('d', p)` and `('c', k)`, the first generator first; normal words are the tuples of
crossings of `basisWords`, in Lean list order (the head is applied last)."""
import itertools
import os
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_reference_check as ref  # noqa: E402


# ---------------------------------------------------------------------------------------------
# States
# ---------------------------------------------------------------------------------------------

def parse_state_arg(s):
    """A state from the command line: Lean syntax `red 0, black 1, ...` or data syntax
    `W2 V2 ...`.  Returns a tuple of ('r', m) / ('b', colour) with 1-based colours."""
    s = s.strip().strip('[]')
    if ',' in s or 'red' in s or 'black' in s:
        st = []
        for tok in s.split(','):
            kind, num = tok.replace('.', ' ').split()
            if kind not in ('red', 'black'):
                raise ValueError('bad strand %r: expected `red m` or `black i`' % tok.strip())
            st.append(('r', int(num)) if kind == 'red' else ('b', int(num) + 1))
        return tuple(st)
    return ref.parse_state(s)


def state_str(st):
    return ', '.join(('red %d' % d[1]) if d[0] == 'r' else ('black %d' % (d[1] - 1)) for d in st)


def is_red(st, p):
    return 0 <= p < len(st) and st[p][0] == 'r'


def cross_state(st, k):
    """`RawGen.apply (.cross k)`: a crossing of two red strands does not change the state."""
    if is_red(st, k) and is_red(st, k + 1):
        return st
    st = list(st)
    st[k], st[k + 1] = st[k + 1], st[k]
    return tuple(st)


def is_violated(y):
    """A state whose first or last strand is black."""
    return y[0][0] == 'b' or y[-1][0] == 'b'


def passes_violated(src, ops):
    """`passesViolated`: some state along the time-order word (the source and the end state
    included) is violated."""
    st = src
    if is_violated(st):
        return True
    for op in ops:
        if op[0] == 'c':
            st = cross_state(st, op[1])
        if is_violated(st):
            return True
    return False


def is_free_crossing(A, y, k):
    """Whether `psi_k psi_k = 1` at the state `y`, in the reference algebra `A`."""
    return A.normalize({(y, (('c', k), ('c', k))): Fraction(1)}) == {(y, ()): 1}


def strands_json(y):
    """The state for the Lean reader: black label i -> i, red m -> -(m + 1)."""
    return [-(d[1] + 1) if d[0] == 'r' else d[1] - 1 for d in y]


def all_states(st):
    """All valid states with the strands of `st` (red strands in their order)."""
    blacks = [d for d in st if d[0] == 'b']
    reds = [d for d in st if d[0] == 'r']
    perms = set(itertools.permutations(blacks))
    out = set()
    n = len(st)
    for redpos in itertools.combinations(range(n), len(reds)):
        rest = [p for p in range(n) if p not in redpos]
        for perm in perms:
            y = [None] * n
            for p, r in zip(redpos, reds):
                y[p] = r
            for p, b in zip(rest, perm):
                y[p] = b
            out.add(tuple(y))
    return sorted(out)


# ---------------------------------------------------------------------------------------------
# Normal words
# ---------------------------------------------------------------------------------------------

def normal_words(m):
    """`normalWordsNat m`, in the same order."""
    if m == 0:
        return [[]]
    prev = normal_words(m - 1)
    return [list(range(j, m - 1)) + v for j in range(m) for v in prev]


def end_state_list(x, w):
    """`endState X (w.map .cross)`: the word applied right to left."""
    st = x
    for k in reversed(w):
        st = cross_state(st, k)
    return st


def is_crossable(x, w):
    """`isCrossableRaw X w`."""
    st = x
    for k in reversed(w):
        if is_red(st, k) and is_red(st, k + 1):
            return False
        st = cross_state(st, k)
    return True


def word_of_permutation(p):
    """The word of `normal_words(len(p))` whose permutation is `p` (`p[i]` is the position in
    the source of the strand at position `i` of the target), with its index in that list.  The
    largest value is at some position `j`: the word starts with `j, j + 1, ...`, and the rest
    is the word of `p` without that value.  (No table of all the permutations: 10 strands have
    3.6 million.)"""
    p = list(p)
    idx, word = 0, []
    for m in range(len(p), 0, -1):
        j = p.index(m - 1)
        idx += j * FACTORIALS[m - 1]
        word.extend(range(j, m - 1))
        del p[j]
    return idx, tuple(word)


FACTORIALS = [1]
for _m in range(1, 40):
    FACTORIALS.append(FACTORIALS[-1] * _m)


class FastWords:
    """The normal words taking X to Y, in the order of `basisWords X Y`, from the permutations
    taking X to Y: each permutation has one normal word."""

    def __init__(self, n):
        self.n = n

    def basis(self, x, y):
        if sorted(x) != sorted(y):
            return []
        places = defaultdict(list)
        for j, d in enumerate(x):
            places[d].append(j)
        targets = defaultdict(list)
        for i, d in enumerate(y):
            targets[d].append(i)
        labels = sorted(targets)
        out = []
        for choice in itertools.product(*(itertools.permutations(places[d]) for d in labels)):
            p = [None] * self.n
            for d, js in zip(labels, choice):
                for i, j in zip(targets[d], js):
                    p[i] = j
            idx, w = word_of_permutation(p)
            if is_crossable(x, list(w)):
                out.append((idx, w))
        return [w for _, w in sorted(out)]


def lean_gens(ops):
    """Raw generators in Lean list order (head applied last): crossing k -> k, dot p ->
    -(p + 1)."""
    return [op[1] if op[0] == 'c' else -(op[1] + 1) for op in reversed(ops)]


# ---------------------------------------------------------------------------------------------
# Monomials
# ---------------------------------------------------------------------------------------------

def mono_add(e, f):
    return tuple(a + b for a, b in zip(e, f))


def mono_dots(e):
    """Dot positions of the monomial `e` (a position repeated for powers)."""
    return [p for p, k in enumerate(e) for _ in range(k)]


def monomials(black, n, deg):
    """All exponent vectors of length `n`, supported on the positions `black`, of degree `deg`."""
    out = []
    for combo in itertools.combinations_with_replacement(black, deg):
        e = [0] * n
        for p in combo:
            e[p] += 1
        out.append(tuple(e))
    return out


def unit(n, i):
    """The monomial of one dot at the position `i`."""
    return tuple(1 if p == i else 0 for p in range(n))


def conormal_word(w, e=()):
    """The time-order word of `y^e psi_w`: the dots of `e`, then the crossings `w`."""
    return tuple(('d', p) for p in mono_dots(e)) + tuple(('c', k) for k in w)


class Degrees:
    """The `q`-degrees of the generators, for a class with the reference algebra `A`."""

    def cross_degree(self, st, k):
        """The `q`-degree of the crossing of the strands `k`, `k + 1` of the state `st`."""
        a, b = st[k], st[k + 1]
        if a[0] == 'b' and b[0] == 'b':
            return -2 if a == b else (1 if self.A.is_adj(a[1], b[1]) else 0)
        if a[0] == 'r' and b[0] == 'r':
            return 0
        red, black = (a, b) if a[0] == 'r' else (b, a)
        return self.A.red[red[1]].get(black[1], 0)

    def word_degree(self, y, w):
        """`q`-degree of the crossings `w` read in time order from `y`."""
        deg, st = 0, y
        for k in w:
            deg += self.cross_degree(st, k)
            st = cross_state(st, k)
        return deg

    def ops_degree(self, st, ops):
        """`q`-degree of a time-order word `ops` from the state `st`."""
        deg = 0
        for kind, k in ops:
            if kind == 'd':
                deg += 2
            else:
                deg += self.cross_degree(st, k)
                st = cross_state(st, k)
        return deg
