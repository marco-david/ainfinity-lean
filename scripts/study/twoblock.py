"""Variant of the covering of `count.py`: two blocks (P+a | rest) in place of (P | a | rest).
Counts the families and the generators per summand of both.  `verify_cover.py` tests both
coverings by listing all states.

Usage: python3 -I twoblock.py sl6w3 E6w1 (names of `count.CASES`).  Reads no files.
"""
import math
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count as C  # noqa: E402


def two_block(name, typ, n, k):
    """Print the sizes of the two coverings of a case."""
    _, _, fams, _ = C.covering(typ, n, k)
    m = fams[0][5]
    two = [math.prod(math.comb(mc, qc) for mc, qc in zip(m, q))
           for _, q in C.two_block_contents(fams)]
    print('%-6s three blocks: %d families %d rows/summand (max %d); '
          'two blocks: %d families %d rows/summand (max %d)'
          % (name, len(fams), sum(f[3] for f in fams), max(f[3] for f in fams), len(two),
             sum(two), max(two)))


if __name__ == '__main__':
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    names = {C.find_case(name)[0] for name in sys.argv[1:]}
    for c in C.CASES:
        if c[0] in names:
            two_block(*c)
