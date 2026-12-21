"""List all states of a case and test both coverings: three blocks (P | a | rest) and two
blocks (P+a | rest); a state is in a family if its prefix (or suffix) has the content."""
import itertools
import math
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count as C  # noqa: E402

def states_of(x0):
    reds = [s for s in x0 if s[0] == 'r']
    blacks = [s for s in x0 if s[0] == 'b']
    n = len(x0)
    out = []
    for rpos in itertools.combinations(range(n), len(reds)):
        rest = [i for i in range(n) if i not in rpos]
        for perm in set(itertools.permutations(blacks)):
            y = [None] * n
            for i, r in zip(rpos, reds):
                y[i] = r
            for i, b in zip(rest, perm):
                y[i] = b
            out.append(tuple(y))
    return out

def main(name):
    c = [c for c in C.CASES if c[0] == name][0]
    R = C.RootSystem(c[1], c[2])
    lam, W, chain, kstar = C.cup_state(R, c[3])
    x0 = (('r', 0, c[3]),) + tuple(('b', x) for x in chain) + (('r', 1, kstar),)
    cup = C.cup_class(R, x0)
    fams, _ = C.leaves(x0, cup)
    labels = fams[0][4]
    key = lambda seq: tuple(Counter(seq)[l] for l in labels)
    three, two = set(), set()
    for side, here, a, u, _, _ in fams:
        i = labels.index(a)
        q = tuple(x + (j == i) for j, x in enumerate(here))
        three.add((side, here, a)); two.add((side, q))
    allst = states_of(x0)
    n = len(x0)
    bad3 = bad2 = cup3 = cup2 = 0
    for y in allst:
        def pre(side, L):
            return y[:L] if side == 'front' else y[n - L:]
        def nxt(side, L):
            return y[L] if side == 'front' else y[n - L - 1]
        in3 = any(key(pre(s, sum(h))) == h and nxt(s, sum(h)) == a for s, h, a in three)
        in2 = any(key(pre(s, sum(q))) == q for s, q in two)
        if y in cup:
            cup3 += in3; cup2 += in2
        else:
            bad3 += not in3; bad2 += not in2
    print(name, 'states', len(allst), 'cup', len(cup), '| three blocks: uncovered', bad3,
          'cup states inside', cup3, '| two blocks: uncovered', bad2, 'cup states inside', cup2)

for nm in sys.argv[1:]:
    main(nm)
