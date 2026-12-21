"""Variant of the covering: two blocks (P+a | rest) in place of (P | a | rest).
Counts generators per summand and, for small cases, verifies by listing all states that the
families avoid the cup class and cover every other state."""
import itertools
import math
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count as C  # noqa: E402

def two_block(name, typ, n, k, verify=False):
    R = C.RootSystem(typ, n)
    lam, W, chain, kstar = C.cup_state(R, k)
    x0 = (('r', 0, k),) + tuple(('b', c) for c in chain) + (('r', 1, kstar),)
    cup = C.cup_class(R, x0)
    fams, _ = C.leaves(x0, cup)
    labels, m = fams[0][4], fams[0][5]
    two = {}
    for side, here, a, u, _, _ in fams:
        i = labels.index(a)
        q = tuple(x + (j == i) for j, x in enumerate(here))
        two[(side, q)] = math.prod(math.comb(mc, qc) for mc, qc in zip(m, q))
    rows3 = sum(f[3] for f in fams)
    rows2 = sum(two.values())
    print('%-6s three blocks: %d families %d rows/summand (max %d); '
          'two blocks: %d families %d rows/summand (max %d)'
          % (name, len(fams), rows3, max(f[3] for f in fams), len(two), rows2,
             max(two.values())))
    if verify:
        # list all states (reds distinct, in order) and test
        strands = list(x0)
        allst = set()
        for perm in set(itertools.permutations(strands)):
            reds = [s for s in perm if s[0] == 'r']
            if reds == [s for s in x0 if s[0] == 'r']:
                allst.add(perm)
        key = lambda cnt: tuple(cnt[c] for c in labels)
        covered = set()
        for (side, q) in two:
            L = sum(q)
            for y in allst:
                part = y[:L] if side == 'front' else y[len(y) - L:]
                if key(Counter(part)) == q:
                    covered.add(y)
        print('   states %d, cup class %d, covered %d, cup states covered %d, '
              'missing non-cup %d'
              % (len(allst), len(cup), len(covered), len(covered & cup),
                 len(allst - cup - covered)))

if __name__ == '__main__':
    for c in C.CASES:
        if c[0] in sys.argv[1:]:
            two_block(*c, verify=c[0] in ('sl4w2', 'sl5w2', 'so8w1'))
