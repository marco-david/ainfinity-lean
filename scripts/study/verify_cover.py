"""List all states of a case and test both coverings: three blocks (P | a | rest) and two
blocks (P+a | rest); a state is in a family if its prefix (or suffix) has the content.

Usage: python3 -I verify_cover.py sl4w2 sl5w2 (names of `count.CASES`).  Reads no files.  The
exit status is 1 if a covering misses a state outside the cup class or holds a state of it.
"""
import itertools
import os
import sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count as C  # noqa: E402


def states_of(x0):
    """All states with the strands of `x0`, the red strands in their order."""
    reds = [s for s in x0 if s[0] == 'r']
    blacks = [s for s in x0 if s[0] == 'b']
    n = len(x0)
    perms = set(itertools.permutations(blacks))
    out = []
    for rpos in itertools.combinations(range(n), len(reds)):
        rest = [i for i in range(n) if i not in rpos]
        for perm in perms:
            y = [None] * n
            for i, r in zip(rpos, reds):
                y[i] = r
            for i, b in zip(rest, perm):
                y[i] = b
            out.append(tuple(y))
    return out


def main(name):
    """Print the numbers of states that each covering misses or wrongly holds; returns whether
    they are all zero."""
    _, typ, rank, k = C.find_case(name)
    x0, cup, fams, _ = C.covering(typ, rank, k)
    labels = fams[0][4]
    key = lambda seq: tuple(Counter(seq)[l] for l in labels)
    three = {(side, here, a) for side, here, a, *_ in fams}
    two = C.two_block_contents(fams)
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
            cup3 += in3
            cup2 += in2
        else:
            bad3 += not in3
            bad2 += not in2
    print(name, 'states', len(allst), 'cup', len(cup), '| three blocks: uncovered', bad3,
          'cup states inside', cup3, '| two blocks: uncovered', bad2, 'cup states inside', cup2)
    return not (bad3 or bad2 or cup3 or cup2)


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    for nm in sys.argv[1:]:
        C.find_case(nm)
    results = [main(nm) for nm in sys.argv[1:]]
    sys.exit(0 if all(results) else 1)
