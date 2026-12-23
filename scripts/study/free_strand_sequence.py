"""Test of the short exact sequence that binds one strand (docs/plan-type-e.md, §10.13).

The algebra has one red strand `R` of label `k`.  A block is `R` and the black strands to its
right, as in Lean.  Let `a' i` be a word of a weight of `V(omega_k)` (`shuffle_character.chains`)
and

    Y_F = R a' i,    Ybar = i R a',

with the strands of `a'` bound and the strand `i` free.  The three modules are quotients of
`A e_Y` by left ideals, generated at the states `X` reached by far crossings of bound strands by
the dots of the bound strands and the crossings inside `R X` that are not far:

    F      = A e_(Y_F) / N_F       (bound: a')
    Fbar   = A e_(Ybar) / Nbar     (bound: a')
    FLambda = A e_(Y_F) / N_Delta  (bound: a' i)

Words are in time order, so a left ideal is the span of `g ++ a` for generators `g`.  The map
`P : Fbar -> F` is `x -> mb ++ x`, where `mb : Y_F -> Ybar` moves `i` to the left across `a'`
and `R`; `mf : Ybar -> Y_F` moves it back.  Tested over the rational numbers, with a different
prime for each parameter, at one end state `Z` and degree `d` at a time (exactly: a reduced word
for every permutation, times the monomials in the dots, spans `A`):

T1  `mb ++ g` lies in `N_F` for every generator `g` of `Nbar` (the map is well defined).
T2  every generator of `N_Delta` lies in `N_F + A mb`, and `mb` lies in `N_Delta` (exact in the
    middle).
T3  `P` is injective at `(Z, d)`: the rank of the images in `F` equals the rank of `Fbar`.
T4  `mf ++ mb = c z` modulo `Nbar`, where `z` is the dot of the free strand; `c` is printed as a
    product of parameters.
T5  `z` is injective on `Fbar` at `(Z, d)`.
T6  rank `F (Z, d)` = rank `FLambda (Z, d)` + rank `Fbar (Z, d - deg mb)`.

T3, T5 and T6 run at all end states if there are at most `STATES` of them, and at a random
sample otherwise, in the degrees `-2 .. DEGREE`.

With the fourth argument `inter` the script tests the map back through intertwiners instead.
For two strands with the same label the intertwiner is `psi (x_L - x_R) - r`, for other pairs
it is the crossing; `mi : Ybar -> Y_F` moves `i` to the right through intertwiners.

I1  every dot slides through `mi` with no correction term.
I2  `mi ++ g` lies in `Nbar` for every generator `g` of `N_F`.
I3  `mi ++ mb = c z^d` modulo `Nbar`, with `d` = 1 + the number of strands of `a'` with the
    label `i`.

Run: `python3 -I scripts/study/free_strand_sequence.py A3_w2`; optional second and third
arguments are the largest degree and the number of sampled end states (0: only T1, T2, T4);
`python3 -I scripts/study/free_strand_sequence.py A3_w2 0 0 inter` for I1 to I3.
Reads no data files.  Uses `klrw_reference_check.py` for the arithmetic.
"""
import itertools
import os
import random
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.dirname(HERE)]
import klrw_reference_check as ref  # noqa: E402
import shuffle_character as sc  # noqa: E402
import standard_modules as sm  # noqa: E402

RED = ("r", 0)
STATES = 130
DEGREE = 3


def primes():
    n = 2
    while True:
        if all(n % p for p in range(2, int(n ** .5) + 1)):
            yield n
        n += 1


def algebra(kind, rank, k):
    """The algebra with one red strand of label `k`, and the names of the parameters."""
    adj, gen, names = ref.dynkin_edges(kind, rank), primes(), {}

    def value(name):
        p = next(gen)
        names[p] = name
        return Fraction(p)
    colours = range(1, rank + 1)
    r = {i: value(f"r{i}") for i in colours}
    u = {i: value(f"u{i}") for i in colours}
    t = {(i, j): value(f"t{i}{j}") for i in colours for j in colours
         if frozenset((i, j)) in adj}
    return ref.Alg(adj, [{k: 1}], r, t, u), names


def factor(c, names):
    """The rational number `c` as a product of parameters."""
    out, sign = [], "-" if c < 0 else ""
    for part, e in ((abs(c.numerator), 1), (c.denominator, -1)):
        for p, name in names.items():
            while part % p == 0:
                part //= p
                out.append(name if e == 1 else name + "^-1")
        if part != 1:
            out.append(str(part) if e == 1 else f"{part}^-1")
    return sign + (" ".join(out) or "1")


def degree(alg, st, op):
    if op[0] == "d":
        return 2
    a, b = st[op[1]], st[op[1] + 1]
    if a[0] == b[0] == "b":
        return -2 if a == b else 1 if alg.is_adj(a[1], b[1]) else 0
    red, black = (a, b) if a[0] == "r" else (b, a)
    return alg.red[red[1]].get(black[1], 0)


def word_degree(alg, st, word):
    total = 0
    for op in word:
        total += degree(alg, st, op)
        st = alg.after(st, op)
    return total


def words_between(alg, x, z):
    """A reduced word from `x` to `z` for every permutation that keeps the labels."""
    here, there = {}, {}
    for p, s in enumerate(x):
        here.setdefault(s, []).append(p)
    for p, s in enumerate(z):
        there.setdefault(s, []).append(p)
    labels = list(here)
    for choice in itertools.product(*(itertools.permutations(here[s]) for s in labels)):
        row = [None] * len(x)
        for s, perm in zip(labels, choice):
            for p, q in zip(there[s], perm):
                row[p] = q
        word = sm.sorting_word(row, 0)
        assert alg.end(x, word) == z
        yield word


def monomials(z, count):
    black = [p for p, s in enumerate(z) if s[0] == "b"]
    for dots in itertools.combinations_with_replacement(black, count):
        yield tuple(("d", p) for p in dots)


def spanning(alg, x, z, d):
    """Words from `x` to `z` of degree `d` that are a basis of that part of `A e_x`."""
    for w in words_between(alg, x, z):
        rest = d - word_degree(alg, x, w)
        if rest >= 0 and rest % 2 == 0:
            for dots in monomials(z, rest // 2):
                yield w + dots


def ideal_part(alg, src, gens, z, d):
    """The part of the left ideal generated by `gens` at the end state `z` in degree `d`."""
    ech = sm.Echelon()
    for g, x, dg in gens:
        for a in spanning(alg, x, z, d - dg):
            ech.insert(alg.normalize({(src, g + a): 1}))
    return ech


def reduce(ech, x):
    x, out = dict(x), {}
    while x:
        lead = max(x)
        if lead in ech.rows:
            sm.add(x, ech.rows[lead], -x[lead])
        else:
            out[lead] = x.pop(lead)
    return out


def generators(alg, prefix, bound, suffix):
    """The generators of the ideal of the state `prefix R bound suffix`: (word, end, degree)."""
    src, off, out = prefix + (RED,) + bound + suffix, len(prefix), []
    for far, w in sm.far_words(alg, bound).items():
        st = prefix + (RED,) + far + suffix
        word = tuple(("c", q + off + 1) for _, q in w)
        assert alg.end(src, word) == st
        out.extend(word + (("d", off + 1 + p),) for p in range(len(far)))
        out.extend(word + (("c", off + q),) for q in range(len(far))
                   if not sm.is_far(alg, st[off + q], st[off + q + 1]))
    return src, [(g, alg.end(src, g), word_degree(alg, src, g)) for g in out]


def rank_of_images(alg, ech, src, words):
    """The rank of the span of `words` modulo the subspace `ech`."""
    return sum(ech.insert(reduce(ech, alg.normalize({(src, w): 1}))) for w in words)


def test(alg, names, rest, i, top, limit, rng):
    """The tests T1 to T6 for the word `rest + (i,)`; returns the list of failures."""
    bad, black = [], lambda w: tuple(("b", x) for x in w)
    ybar, gens_bar = generators(alg, black((i,)), black(rest), ())
    y_f, gens_f = generators(alg, (), black(rest), black((i,)))
    _, gens_d = generators(alg, (), black(rest + (i,)), ())
    n = len(rest)
    mb = tuple(("c", q) for q in range(n, -1, -1))
    mf = tuple(("c", q) for q in range(n + 1))
    assert alg.end(y_f, mb) == ybar and alg.end(ybar, mf) == y_f
    deg_mb = word_degree(alg, y_f, mb)
    principal = gens_f + [(mb, ybar, deg_mb)]
    # T1
    for g, x, dg in gens_bar:
        ech = ideal_part(alg, y_f, gens_f, x, dg + deg_mb)
        if reduce(ech, alg.normalize({(y_f, mb + g): 1})):
            bad.append(("T1", g))
    # T2
    for g, x, dg in gens_d:
        ech = ideal_part(alg, y_f, principal, x, dg)
        if reduce(ech, alg.normalize({(y_f, g): 1})):
            bad.append(("T2", g))
    if reduce(ideal_part(alg, y_f, gens_d, ybar, deg_mb), alg.normalize({(y_f, mb): 1})):
        bad.append(("T2", "mb"))
    # T4
    total = word_degree(alg, ybar, mf + mb)
    ech = ideal_part(alg, ybar, gens_bar, ybar, total)
    loop = reduce(ech, alg.normalize({(ybar, mf + mb): 1}))
    dot = reduce(ech, {(ybar, (("d", 0),)): Fraction(1)}) if total == 2 else {}
    scalar = proportional(loop, dot)
    if scalar is None:
        bad.append(("T4", total, loop))
    # T3, T5, T6
    strands = sorted(y_f)
    states = set(itertools.permutations(strands)) if len(strands) <= 5 else {y_f, ybar}
    states = sorted(states)
    if len(states) > limit:
        states = ([y_f, ybar] + rng.sample(states, max(limit - 2, 0)))[:limit]
    while len(strands) > 5 and len(states) < limit:
        z = strands[:]
        rng.shuffle(z)
        if tuple(z) not in states:
            states.append(tuple(z))
    count = 0
    for z in states:
        for d in range(-2, top + 1):
            basis = list(spanning(alg, ybar, z, d))
            rank_bar = len(basis) - len(ideal_part(alg, ybar, gens_bar, z, d).rows)
            image = rank_of_images(alg, ideal_part(alg, y_f, gens_f, z, d + deg_mb), y_f,
                                   [mb + x for x in basis])
            dotted = rank_of_images(alg, ideal_part(alg, ybar, gens_bar, z, d + 2), ybar,
                                    [(("d", 0),) + x for x in basis])
            e = d + deg_mb
            rank_f = (len(list(spanning(alg, y_f, z, e)))
                      - len(ideal_part(alg, y_f, gens_f, z, e).rows))
            rank_d = (len(list(spanning(alg, y_f, z, e)))
                      - len(ideal_part(alg, y_f, gens_d, z, e).rows))
            count += 1
            if image != rank_bar:
                bad.append(("T3", z, d, image, rank_bar))
            if dotted != rank_bar:
                bad.append(("T5", z, d, dotted, rank_bar))
            if rank_f != rank_d + rank_bar:
                bad.append(("T6", z, e, rank_f, rank_d, rank_bar))
    word = " ".join(map(str, rest))
    print(f"  R {word} | {i}: deg mb = {deg_mb}; mf mb = "
          f"{'?' if scalar is None else '(' + factor(scalar, names) + ') z'}; generators "
          f"{len(gens_bar)}, {len(gens_f)}, {len(gens_d)}; {len(states)} states, {count} "
          f"parts; failures: {len(bad)}", flush=True)
    return bad


def intertwiner_path(alg, ybar, n):
    """`i` moves from position 0 to `n + 1` through intertwiners: `{word: coefficient}`."""
    out, st, same = {(): Fraction(1)}, ybar, 0
    for q in range(n + 1):
        new = {}
        if st[q] == st[q + 1]:
            same += 1
            terms = (((("d", q), ("c", q)), 1), ((("d", q + 1), ("c", q)), -1),
                     ((), -alg.r[st[q][1]]))
        else:
            terms, st = (((("c", q),), 1),), alg.after(st, ("c", q))
        for w, c in out.items():
            for extra, sign in terms:
                new[w + extra] = new.get(w + extra, 0) + sign * c
        out = new
    return out, st, same


def proportional(loop, dot):
    """The scalar `c` with `loop = c dot`, or `None`."""
    if not (loop and dot):
        return None
    scalar, diff = loop[max(loop)] / dot[max(dot)], dict(loop)
    sm.add(diff, dot, -scalar)
    return None if diff else scalar


def test_intertwiners(alg, names, rest, i):
    """The tests I1 to I3 for the word `rest + (i,)`; returns the list of failures."""
    bad, black = [], lambda w: tuple(("b", x) for x in w)
    ybar, gens_bar = generators(alg, black((i,)), black(rest), ())
    y_f, gens_f = generators(alg, (), black(rest), black((i,)))
    n = len(rest)
    mb = tuple(("c", q) for q in range(n, -1, -1))
    mi, end, same = intertwiner_path(alg, ybar, n)
    assert end == y_f
    deg_mi = word_degree(alg, ybar, tuple(("c", q) for q in range(n + 1))) + 2 * same
    # I1
    for p in (p for p in range(n + 2) if ybar[p][0] == "b"):
        diff = alg.normalize({(ybar, (("d", p),) + w): c for w, c in mi.items()})
        target = n + 1 if p == 0 else p - 1
        sm.add(diff, alg.normalize({(ybar, w + (("d", target),)): c for w, c in mi.items()}), -1)
        if diff:
            bad.append(("I1", p))
    # I2
    for g, x, dg in gens_f:
        ech = ideal_part(alg, ybar, gens_bar, x, dg + deg_mi)
        if reduce(ech, alg.normalize({(ybar, w + g): c for w, c in mi.items()})):
            bad.append(("I2", g))
    # I3
    total = deg_mi + word_degree(alg, y_f, mb)
    ech = ideal_part(alg, ybar, gens_bar, ybar, total)
    loop = reduce(ech, alg.normalize({(ybar, w + mb): c for w, c in mi.items()}))
    scalar = proportional(loop, reduce(ech, {(ybar, (("d", 0),) * (total // 2)): Fraction(1)}))
    if scalar is None or total != 2 * (same + 1):
        bad.append(("I3", total, loop))
    word = " ".join(map(str, rest))
    print(f"  R {word} | {i}: mi mb = "
          f"{'?' if scalar is None else '(' + factor(scalar, names) + ')'} z^{total // 2}; "
          f"generators {len(gens_bar)}, {len(gens_f)}; failures: {len(bad)}", flush=True)
    return bad


def main(case, top=DEGREE, limit=STATES, mode=""):
    start = time.process_time()
    name, weight = case.split("_")
    kind, rank, k = name[0], int(name[1:]), int(weight[1:])
    alg, names = algebra(kind, rank, k)
    rng, bad, steps = random.Random(0), [], 0
    print(f"{case}: one red strand of label {k}; degrees up to {top}")
    for mu, words in sc.chains(kind, rank, k).items():
        if set(sm.far_words(alg, tuple(("b", x) for x in words[0]))) != {
                tuple(("b", x) for x in w) for w in words}:
            raise SystemExit("the words of a weight are not one far class")
        for i in sorted({w[-1] for w in words if w}):
            rest = next(w[:-1] for w in words if w[-1] == i)
            if mode == "inter":
                bad += test_intertwiners(alg, names, rest, i)
            else:
                bad += test(alg, names, rest, i, int(top), int(limit), rng)
            steps += 1
    print(f"  {steps} steps, {len(bad)} failures; CPU time {time.process_time() - start:.1f} s")
    for x in bad[:5]:
        print("    ", x)


if __name__ == "__main__":
    main(*sys.argv[1:5])
