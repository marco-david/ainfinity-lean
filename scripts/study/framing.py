"""The cup state of a minuscule weight as an element of a root lattice.

For a simply-laced Dynkin diagram and a minuscule weight `w`, the cup state has the red
strands `w` and `w*` and the black strands of `w + w*` (written in the simple roots).  A red
strand behaves like a black strand of a new label that occurs once and carries no dots.  So
add two vertices to the diagram, one joined to the vertex of `w` and one to the vertex of
`w*`, and let `beta` be the vector with the multiplicities of the black strands and `1` at the
two new vertices.  This script prints, for each case, `beta`, its norm `(beta, beta)` for the
Cartan matrix of the extended diagram, and whether that matrix is positive definite (finite
type), positive semidefinite (affine type) or indefinite.

Run: `python3 -I framing.py`.  It reads no files.
"""
from fractions import Fraction


def diagram(kind, rank):
    """The edges of the Dynkin diagram, vertices 1..rank, Bourbaki labels."""
    if kind == "A":
        return [(i, i + 1) for i in range(1, rank)]
    if kind == "D":
        return [(i, i + 1) for i in range(1, rank - 1)] + [(rank - 2, rank)]
    edges = [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)]
    return edges + [(i, i + 1) for i in range(6, rank)]


def dual(kind, rank, k):
    """The vertex of the dual of the fundamental weight `k`."""
    if kind == "A":
        return rank + 1 - k
    if kind == "D":
        if k in (rank - 1, rank) and rank % 2 == 1:
            return 2 * rank - 1 - k
        return k
    if rank == 6:
        return {1: 6, 6: 1}[k]
    return k


def cartan(vertices, edges):
    """The Cartan matrix of a simply-laced diagram, as a dictionary."""
    c = {(a, b): Fraction(0) for a in vertices for b in vertices}
    for a in vertices:
        c[a, a] = Fraction(2)
    for a, b in edges:
        c[a, b] = c[b, a] = Fraction(-1)
    return c


def solve(vertices, c, rhs):
    """Solve `c x = rhs` by Gauss elimination over the rationals."""
    rows = [[c[a, b] for b in vertices] + [rhs[a]] for a in vertices]
    size = len(vertices)
    for col in range(size):
        piv = next(r for r in range(col, size) if rows[r][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        rows[col] = [x / rows[col][col] for x in rows[col]]
        for r in range(size):
            if r != col and rows[r][col] != 0:
                rows[r] = [x - rows[r][col] * y for x, y in zip(rows[r], rows[col])]
    return {a: rows[i][size] for i, a in enumerate(vertices)}


def signature(vertices, c):
    """The numbers of positive, zero and negative squares of the form `c`."""
    rows = [[c[a, b] for b in vertices] for a in vertices]
    size = len(vertices)
    pos = zero = neg = 0
    done = [False] * size
    for _ in range(size):
        piv = next((i for i in range(size) if not done[i] and rows[i][i] != 0), None)
        if piv is None:
            # A simply-laced form here never needs an off-diagonal pivot unless it is zero.
            rest = [i for i in range(size) if not done[i]]
            assert all(rows[i][j] == 0 for i in rest for j in rest)
            zero += len(rest)
            break
        done[piv] = True
        d = rows[piv][piv]
        pos, neg = pos + (d > 0), neg + (d < 0)
        for i in range(size):
            if not done[i] and rows[i][piv] != 0:
                f = rows[i][piv] / d
                for j in range(size):
                    rows[i][j] -= f * rows[piv][j]
    return pos, zero, neg


def case(kind, rank, k):
    """One line of the table for the diagram `kind_rank` and the weight `k`."""
    vertices = list(range(1, rank + 1))
    edges = diagram(kind, rank)
    c = cartan(vertices, edges)
    kd = dual(kind, rank, k)
    unit = lambda v: {a: Fraction(int(a == v)) for a in vertices}
    w, wd = solve(vertices, c, unit(k)), solve(vertices, c, unit(kd))
    black = {a: w[a] + wd[a] for a in vertices}
    assert all(x.denominator == 1 for x in black.values())
    ext = [0] + vertices + [rank + 1]
    cext = cartan(ext, edges + [(0, k), (kd, rank + 1)])
    beta = {a: black.get(a, Fraction(1)) for a in ext}
    norm = sum(beta[a] * cext[a, b] * beta[b] for a in ext for b in ext)
    null = all(sum(cext[a, b] * beta[b] for b in ext) == 0 for a in ext)
    pos, zero, neg = signature(ext, cext)
    shape = "finite" if zero == neg == 0 else "affine" if neg == 0 else "indefinite"
    marks = " ".join(str(black[a]) for a in vertices)
    name = f"{kind}{rank} w{k}"
    print(f"{name:8} black {marks:22} norm {str(norm):3} extended diagram {shape:10}"
          f" signature (+{pos}, 0:{zero}, -{neg}) beta in the radical: {null}")


if __name__ == "__main__":
    for rank in range(1, 8):
        for k in range(1, rank // 2 + 2):
            if k <= rank:
                case("A", rank, k)
    for rank in range(4, 8):
        for k in (1, rank - 1, rank):
            case("D", rank, k)
    case("E", 6, 1)
    case("E", 7, 7)
