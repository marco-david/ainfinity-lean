"""The shape of the stored minimal resolutions, compared with the minuscule representation.

For a stored minimal resolution `P_. -> L` of a cup module (files `data/kosz26*.json`) this
script counts

* the summands of each homological degree, and
* the summands of each homological degree whose state lies in the far class of the cup state
  (the states reached from the cup state by crossings of two adjacent strands that cross
  freely: two black strands with distinct labels that are not joined in the diagram, or a
  black strand and a red strand with pairing 0).

The cup module is free of rank one at each state of the far class and zero at every other
state.  So for a minimal resolution the second count is the rank of `Ext^k(L, L)`.  The script
compares it with `P_V(t^2)`, where `P_V(t)` counts the weights of the minuscule representation
`V` by their depth below the highest weight, and it compares the first count with
`P_V(t) (1 + t)^b` for the number `b` of black strands.

Run: `python3 -I ext_shape.py FILE...`.  It reads the files as data and runs nothing from them.
An argument that is not a file name, such as `E6_w1`, prints `P_V` for that case.  The exit
status is 1 if the second count is not `P_V(t^2)` for some file.
"""
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.dirname(HERE)]
import klrw_brane as kb  # noqa: E402
import shuffle_character as sc  # noqa: E402


def minuscule_weight(case):
    """The weights of the representation of a case `E6_w1`; stops if it is not minuscule."""
    name, weight = case.split("_")
    try:
        rank, k = int(name[1:]), int(weight[1:])
        if not 1 <= k <= rank:
            raise ValueError(f"no fundamental weight {k} of rank {rank}")
        return kb.MinusculeWeight(name[0], rank, k)
    except (kb.BraneError, ValueError) as e:
        sys.exit(f"{case}: {e}")


def depth_counts(wt):
    """The number of weights at each depth."""
    counts = Counter(wt.weights.values())
    return [counts[d] for d in range(max(counts) + 1)]


def times(p, q):
    """The product of two polynomials given as lists of coefficients."""
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def far_class(state, edges):
    """The states reached from `state` by crossings of adjacent strands that cross freely."""
    def free(a, b):
        if a[0] == "W" and b[0] == "W":
            return False
        i, j = int(a[1:]), int(b[1:])
        if a[0] == "W" or b[0] == "W":
            return i != j
        return i != j and frozenset((i, j)) not in edges
    return sc.crossing_class(state, free)


def study(path):
    """Print the two counts for one stored resolution; returns whether the second is
    `P_V(t^2)`."""
    data = json.load(open(path, encoding="utf8"))
    wt = minuscule_weight(data["case"])
    summands = data["summands"]
    cup = tuple(next(s for s in summands if s["h"] == 0)["state"].split())
    assert sum(1 for s in summands if s["h"] == 0) == 1
    black = sum(1 for x in cup if x[0] == "V")
    far = far_class(cup, wt.edges)
    top = max(s["h"] for s in summands)
    by_h, far_h = [0] * (top + 1), [0] * (top + 1)
    for s in summands:
        by_h[s["h"]] += 1
        if tuple(s["state"].split()) in far:
            assert len(s["idempotent"]) == 1 and s["idempotent"][0]["word"] == []
            far_h[s["h"]] += 1
    weights = depth_counts(wt)
    doubled = [0] * (2 * len(weights) - 1)
    doubled[::2] = weights
    product = weights
    for _ in range(black):
        product = times(product, [1, 1])
    print(f"{data['case']}: {len(summands)} summands, length {top}, {black} black strands, "
          f"far class of the cup state: {len(far)} states, dim V = {sum(weights)}")
    print(f"  summands by degree            {by_h}")
    print(f"  P_V(t) (1 + t)^b              {product}")
    print(f"  difference                    {[a - b for a, b in zip(by_h, product)]}")
    print(f"  summands at the far class     {far_h}")
    print(f"  P_V(t^2)                      {doubled}")
    print(f"  equal: {far_h == doubled}")
    return far_h == doubled


if __name__ == "__main__":
    failed = False
    for arg in sys.argv[1:]:
        if arg.endswith(".json"):
            failed |= not study(arg)
        else:
            counts = depth_counts(minuscule_weight(arg))
            print(f"{arg}: dim V = {sum(counts)}, weights by depth {counts}")
    sys.exit(1 if failed else 0)
