"""A character identity for the cup module: an alternating sum of shuffle products.

Setting.  A simply-laced Dynkin diagram, a minuscule weight `lam` with dual `lam*`, and the
states with red strands `f` (label `lam`) and `g` (label `lam*`), `f` left of `g`, and the
black strands of `lam + lam*`.  The cup module `L` is free of rank one at each state of the
far class of the cup state and zero at every other state.

For a weight `mu` of the minuscule representation `V(lam)`, of depth `d(mu)` below `lam`:

* a *left word* is `i_m ... i_1 f`, where `lam, lam - a_{i_1}, ..., mu` is a chain of weights
  of `V(lam)` (the black strands stand left of the red strand `f`);
* a *right word* is `j_r ... j_1 g`, where `lam*, lam* - a_{j_1}, ..., -mu` is a chain of
  weights of `V(lam*)`.

`N_mu(Y)` is the number of ways to cut the state `Y` into a left word and a right word (a
set of positions of `Y` that reads a left word, whose complement reads a right word).  This
is the rank at `Y` of the module induced from the two one-dimensional-per-state modules of
the two blocks.  The script tests, state by state,

    sum over mu of (-1)^d(mu) N_mu(Y)  =  1 if Y is in the far class of the cup state, else 0,

the rank count of the complex `... -> (+) Delta_mu -> ... -> Delta_lam -> L -> 0` of these
modules.  The identity has a short proof (docs/plan-type-e.md, §10.3), and the complex of
standard modules is exact in Lean (`KLRW.standardComplex_exact`); the script guards the
formulation.  It tests all states of a small case, or a sample of a large one (the far class
of the cup state, and random shuffles of a left and a right word).

Run: `python3 -I shuffle_character.py A3_w2`, `python3 -I shuffle_character.py E6_w1 2000`
(the number is the size of the sample).  It reads no files.  The exit status is 1 if the
identity fails at a state.

`python3 -I shuffle_character.py A3_w2 heads` answers a second question.  For each weight, take
the state `u f v g` of a left and a right word and close it under the crossings that are
invertible: two black strands with distinct labels that are not adjacent, and a black strand
with a red strand of another label.  Does some state of this class contain neighbouring strands
`i i`, or `i j i` with `i` and `j` adjacent, or `i R i` with a red strand `R` of label `i`?  If
it does, the class carries no homogeneous representation in the sense of Kleshchev and Ram.  It
does for 1 of the 6 weights of `A3_w2` and for 18 of the 27 of `E6_w1` (§10.6), so homogeneous
representations do not give the linear independence of the cuts.
"""
import itertools
import random
import sys
from collections import Counter
from functools import lru_cache


def edges(kind, rank):
    """The edges of the Dynkin diagram, vertices 1..rank, Bourbaki labels."""
    if kind == "A":
        return {(i, i + 1) for i in range(1, rank)}
    if kind == "D":
        return {(i, i + 1) for i in range(1, rank - 1)} | {(rank - 2, rank)}
    return {(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)} | {(i, i + 1) for i in range(6, rank)}


def dual(kind, rank, k):
    """The vertex of the dual of the fundamental weight `k`."""
    if kind == "A":
        return rank + 1 - k
    if kind == "D":
        if k in (rank - 1, rank) and rank % 2 == 1:
            return 2 * rank - 1 - k
        return k
    return {1: 6, 6: 1}[k] if rank == 6 else k


def chains(kind, rank, k):
    """For each weight of `V(omega_k)`: its depth and all chains of labels leading to it."""
    adj = edges(kind, rank)
    cartan = lambda i, j: 2 if i == j else -1 if (i, j) in adj or (j, i) in adj else 0
    top = tuple(int(i == k) for i in range(1, rank + 1))
    words, layer = {top: [()]}, [top]
    while layer:
        nxt = []
        for mu in layer:
            for i in range(1, rank + 1):
                if mu[i - 1] == 1:
                    nu = tuple(mu[j - 1] - cartan(i, j) for j in range(1, rank + 1))
                    if nu not in words:
                        words[nu] = []
                        nxt.append(nu)
                    words[nu].extend(w + (i,) for w in words[mu])
        layer = nxt
    return words


def cuts(state, lefts, rights):
    """The number of ways to cut `state` into a word of `lefts` and a word of `rights`."""
    total = 0
    for u in lefts:
        for v in rights:
            if len(u) + len(v) != len(state):
                continue

            @lru_cache(maxsize=None)
            def ways(i, j):
                if i + j == len(state):
                    return 1
                out = 0
                if i < len(u) and u[i] == state[i + j]:
                    out += ways(i + 1, j)
                if j < len(v) and v[j] == state[i + j]:
                    out += ways(i, j + 1)
                return out
            total += ways(0, 0)
    return total


def crossing_class(state, free):
    """The states reached from `state` by crossings of adjacent strands `a b` with `free(a, b)`."""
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


def far_class(state, adj):
    """The states reached from `state` by crossings of black strands that cross freely."""
    def free(a, b):
        if isinstance(a, str) or isinstance(b, str):
            return False
        return a != b and (a, b) not in adj and (b, a) not in adj
    return crossing_class(state, free)


def main(case, sample):
    name, weight = case.split("_")
    kind, rank, k = name[0], int(name[1:]), int(weight[1:])
    adj = edges(kind, rank)
    left_chains = chains(kind, rank, k)
    right_chains = chains(kind, rank, dual(kind, rank, k))
    pieces = []
    for mu, words in left_chains.items():
        minus = tuple(-x for x in mu)
        lefts = [tuple(reversed(w)) + ("f",) for w in words]
        rights = [tuple(reversed(w)) + ("g",) for w in right_chains[minus]]
        pieces.append((len(words[0]), lefts, rights))
    top = next(p for p in pieces if p[0] == 0)
    cup = ("f",) + top[2][0]
    far = far_class(cup, adj)
    black = [x for x in cup if not isinstance(x, str)]
    print(f"{case}: {len(pieces)} weights, {len(black)} black strands, cup state "
          f"{' '.join(map(str, cup))}, far class {len(far)}")

    def states():
        if sample is None:
            for perm in set(itertools.permutations(black + ["f", "g"])):
                if perm.index("f") < perm.index("g"):
                    yield perm
        else:
            # The far class, then random shuffles of a left word and a right word of a random
            # weight: states at which at least one induced module is not zero.  Each state is
            # tested once, so there are fewer states than shuffles.
            rng = random.Random(0)
            seen = set(far)
            yield from far
            for _ in range(sample):
                _, lefts, rights = rng.choice(pieces)
                u, v = list(rng.choice(lefts)), list(rng.choice(rights))
                marks = [0] * len(u) + [1] * len(v)
                rng.shuffle(marks)
                s = tuple(u.pop(0) if m == 0 else v.pop(0) for m in marks)
                if s.index("f") < s.index("g") and s not in seen:
                    seen.add(s)
                    yield s

    count, bad, ranks = 0, [], Counter()
    for y in states():
        count += 1
        alt = 0
        for depth, lefts, rights in pieces:
            n = cuts(y, lefts, rights)
            ranks[depth] += n
            alt += (-1) ** depth * n
        if alt != (1 if y in far else 0):
            bad.append((y, alt))
    print(f"  states tested: {count}; states where the identity fails: {len(bad)}")
    print(f"  total rank of the induced modules by depth, over the tested states: "
          f"{[ranks[d] for d in sorted(ranks)]}")
    for y, alt in bad[:5]:
        print("   fails at", " ".join(map(str, y)), "alternating sum", alt)
    if bad:
        sys.exit(1)


def heads(case):
    """Count the weights whose generator state lies in a class with a forbidden pattern."""
    name, weight = case.split("_")
    kind, rank, k = name[0], int(name[1:]), int(weight[1:])
    adj = edges(kind, rank)
    red = {"f": k, "g": dual(kind, rank, k)}
    near = lambda a, b: (a, b) in adj or (b, a) in adj

    def free(a, b):
        if a in red and b in red:
            return False
        if a in red or b in red:
            return red.get(a, a) != red.get(b, b)
        return a != b and not near(a, b)

    def pattern(s):
        for p in range(len(s) - 1):
            if s[p] not in red and s[p] == s[p + 1]:
                return "i i"
        for p in range(len(s) - 2):
            a, b, c = s[p:p + 3]
            if a == c and a not in red:
                if b in red and red[b] == a:
                    return "i R i"
                if b not in red and near(a, b):
                    return "i j i"
        return None

    left_chains = chains(kind, rank, k)
    right_chains = chains(kind, rank, red["g"])
    largest, found = 0, []
    for mu, words in left_chains.items():
        v = right_chains[tuple(-x for x in mu)][0]
        y = tuple(reversed(words[0])) + ("f",) + tuple(reversed(v)) + ("g",)
        seen = crossing_class(y, free)
        largest = max(largest, len(seen))
        hit = min(filter(None, map(pattern, seen)), default=None)
        if hit:
            found.append((len(words[0]), hit))
    print(f"{case}: {len(left_chains)} weights, largest class {largest}, classes with a "
          f"forbidden pattern: {len(found)}; (depth, pattern): {sorted(found)[:8]}")


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[2] == "heads":
        heads(sys.argv[1])
    elif len(sys.argv) > 2 and not sys.argv[2].isdigit():
        raise SystemExit(f"unknown second argument {sys.argv[2]}; known: heads, or a number")
    else:
        main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else None)
