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
An argument that is not a file name, such as `E6_w1`, prints `P_V` for that case.
"""
import json
import sys
from collections import Counter


def edges(kind, rank):
    """The edges of the Dynkin diagram, vertices 1..rank, Bourbaki labels."""
    if kind == "A":
        return {(i, i + 1) for i in range(1, rank)}
    if kind == "D":
        return {(i, i + 1) for i in range(1, rank - 1)} | {(rank - 2, rank)}
    return {(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)} | {(i, i + 1) for i in range(6, rank)}


def depth_counts(kind, rank, k):
    """The number of weights of the minuscule representation `k` at each depth."""
    adj = edges(kind, rank)
    cartan = lambda i, j: 2 if i == j else -1 if (i, j) in adj or (j, i) in adj else 0
    top = tuple(int(i == k) for i in range(1, rank + 1))
    depth, layer, counts = {top: 0}, [top], Counter({0: 1})
    while layer:
        nxt = []
        for mu in layer:
            for i in range(1, rank + 1):
                if mu[i - 1] == 1:
                    nu = tuple(mu[j - 1] - cartan(i, j) for j in range(1, rank + 1))
                    if nu not in depth:
                        depth[nu] = depth[mu] + 1
                        counts[depth[nu]] += 1
                        nxt.append(nu)
        layer = nxt
    return [counts[d] for d in range(max(counts) + 1)]


def times(p, q):
    """The product of two polynomials given as lists of coefficients."""
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def far_class(state, adj):
    """The states reached from `state` by crossings of adjacent strands that cross freely."""
    def free(a, b):
        if a[0] == "W" and b[0] == "W":
            return False
        i, j = int(a[1:]), int(b[1:])
        if a[0] == "W" or b[0] == "W":
            return i != j
        return i != j and (i, j) not in adj and (j, i) not in adj
    seen, todo = {state}, [state]
    while todo:
        s = todo.pop()
        for p in range(len(s) - 1):
            if free(s[p], s[p + 1]):
                t = s[:p] + (s[p + 1], s[p]) + s[p + 2:]
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    return seen


def study(path):
    """Print the two counts for one stored resolution."""
    data = json.load(open(path, encoding="utf8"))
    name, weight = data["case"].split("_")
    kind, rank, k = name[0], int(name[1:]), int(weight[1:])
    summands = data["summands"]
    cup = tuple(next(s for s in summands if s["h"] == 0)["state"].split())
    assert sum(1 for s in summands if s["h"] == 0) == 1
    black = sum(1 for x in cup if x[0] == "V")
    far = far_class(cup, edges(kind, rank))
    top = max(s["h"] for s in summands)
    by_h, far_h = [0] * (top + 1), [0] * (top + 1)
    for s in summands:
        by_h[s["h"]] += 1
        if tuple(s["state"].split()) in far:
            assert len(s["idempotent"]) == 1 and s["idempotent"][0]["word"] == []
            far_h[s["h"]] += 1
    weights = depth_counts(kind, rank, k)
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


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        if arg.endswith(".json"):
            study(arg)
        else:
            name, weight = arg.split("_")
            counts = depth_counts(name[0], int(name[1:]), int(weight[1:]))
            print(f"{arg}: dim V = {sum(counts)}, weights by depth {counts}")
