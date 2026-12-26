"""Factorizations through states, for `scripts/klrw_homotopy.py`: of the entries of the
differential into summand 0 through violated states (`factorizations`), and of the identities of
states through others (`Reducer`), with the selection of the base states, at which alone
witnesses are computed (`Selection`, `choose_base`).  Standard library only."""
import heapq
import os
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_reference_check as ref  # noqa: E402
from klrw_linalg import IntSolver, exact  # noqa: E402
from klrw_state_complex import Degrees  # noqa: E402
from klrw_words import (  # noqa: E402
    FastWords, all_states, conormal_word, cross_state, is_free_crossing, is_violated, monomials,
    passes_violated, state_str)


# ---------------------------------------------------------------------------------------------
# Factorizations of the differential into hdeg 0 through violated states
# (`isViolatedElt` in KLRW/Certificate/Violated.lean)
# ---------------------------------------------------------------------------------------------

def elt_to_int(x, rational=False):
    """The coefficients of an element as ints; over Q (`rational`) the coefficients that are not
    integers stay Fractions."""
    out = {}
    for k, c in x.items():
        if not rational and Fraction(c).denominator != 1:
            raise ValueError('non-integer coefficient %s' % c)
        if c:
            out[k] = exact(Fraction(c)) if rational else int(c)
    return out


def factor_by_bigon(cert, a, x):
    """`(psi_k psi_k) ; x` for a crossing k from X_a to a violated state with psi_k psi_k = 1
    at X_a (checked by normalizing), or None."""
    A, src = cert.A, cert.states[a]
    for k in range(len(src) - 1):
        if not is_violated(cross_state(src, k)) or cross_state(src, k) == src:
            continue
        y = {(s, (('c', k), ('c', k)) + tuple(ops)): c for (s, ops), c in x.items()}
        if not ref.sub(A.normalize(y), A.normalize(x)):
            return elt_to_int(y, cert.rational), 'bigon at crossing %d' % k
    return None


def factor_by_identity(cert, a, x):
    """`(sum_i c_i v_i ; u_i) ; x` for a factorization of the identity of X_a through violated
    states near X_a (`Reducer.factor`), or None."""
    src = cert.states[a]
    f = Reducer(cert).factor(src, {z for z in all_states(src) if is_violated(z)}, 2, False)
    if f is None:
        return None
    y = defaultdict(int)
    for c, v, u, _ in f[0]:
        for (s, ops), cx in x.items():
            y[(s, v + u + tuple(ops))] += c * cx
    return elt_to_int(y, cert.rational), 'identity through violated states (%s)' % f[1]


def hom_basis(cert, x_st, z_st, max_deg):
    """Time-order words `y^e psi_w` from `x_st` to `z_st` (conormal basis) of degree at most
    `max_deg`, with their degrees."""
    black = [p for p, d in enumerate(x_st) if d[0] == 'b']
    out = []
    for w in cert.words.basis(z_st, x_st):
        dw = cert.word_degree(x_st, w)
        for k in range(0, (max_deg - dw) // 2 + 1):
            for e in monomials(black, len(x_st), k):
                out.append((conormal_word(w, e), dw + 2 * k))
    return out


def factor_general(cert, a, x, deg):
    """Integer (over Q: rational) solve of `x = sum c (u ; v)` over violated states Z and basis
    words u : X_a -> Z, v : Z -> X_0 with deg u + deg v = deg x.  Returns (element, method) or
    (None, failure)."""
    A, xa, x0 = cert.A, cert.states[a], cert.states[0]
    lo = -len(xa) * (len(xa) - 1)          # every crossing word has degree >= -2 per crossing
    prods = []
    for z in all_states(xa):
        if not is_violated(z):
            continue
        us = hom_basis(cert, xa, z, deg - lo)
        vs = hom_basis(cert, z, x0, deg - lo)
        for u, du in us:
            for v, dv in vs:
                if du + dv == deg:
                    prods.append(u + v)
    # a word that passes through several of the states Z occurs for each of them
    prods = list(dict.fromkeys(prods))
    cols = [elt_to_int(A.normalize({(xa, w): Fraction(1)})) for w in prods]
    rhs = elt_to_int(A.normalize(x), cert.rational)
    solver = cert.Solver(cols)
    sol = solver.solve(rhs)
    if sol is None:
        return None, dict(rational=solver.only_rational(rhs), products=len(prods))
    return {(xa, prods[j]): c for j, c in sol.items()}, 'general solve (%d products)' % len(prods)


def factorizations(cert, force_general=False):
    """For every summand of hdeg 1 at a non-violated state: (a, element, method) or
    (a, None, failure).  Tried in this order: a double crossing through a violated state that
    is the identity, a factorization of the identity of the state through violated states
    nearby, the entry itself if its words pass through violated states already, and a general
    solve (which is only feasible for few strands).  Every element is verified: same normal form
    as the entry of the differential to summand 0, and every word passes through a violated
    state."""
    out = []
    for a in range(cert.size):
        if cert.hdeg[a] != 1 or is_violated(cert.states[a]):
            continue
        x = {}
        for b, elt in cert.out[a]:
            if b == 0:
                for k, c in elt.items():
                    x[k] = x.get(k, 0) + c
        degs = {cert.ops_degree(s, ops) for (s, ops) in x}
        assert len(degs) <= 1, 'inhomogeneous entry'
        found = None if force_general else factor_by_bigon(cert, a, x)
        if found is None and x and not force_general:
            found = factor_by_identity(cert, a, x)
        if found is None:
            if not x:
                found = ({}, 'zero entry')
            elif not force_general and all(passes_violated(s, ops) for (s, ops) in x):
                found = elt_to_int(x, cert.rational), 'the entry itself'
            else:
                found = factor_general(cert, a, x, degs.pop())
        y, method = found
        if y is not None:
            assert not ref.sub(cert.A.normalize(y), cert.A.normalize(x)), 'wrong factorization'
            assert all(passes_violated(s, ops) for (s, ops) in y), 'word avoids violated states'
        out.append((a, y, method))
    return out


# ---------------------------------------------------------------------------------------------
# Reduction of states: factorizations of identities through base states (`--reduce`)
# ---------------------------------------------------------------------------------------------

class Algebra(Degrees):
    """The KLRW algebra of a certificate file alone (parameters 1), without the complex: the
    reference algebra with the Dynkin diagram of the `case` field (type A, D or E), the first
    state, normal words and degrees.  Without a file: the same from a case name such as
    `A3_w2` and a first state in the syntax of the data (`scripts/klrw_complex.py`)."""

    def __init__(self, path, case=None, state=None):
        data = ref.read_json(path) if path else {'case': case, 'summands': [{'state': state}]}
        if 'case' not in data:
            raise SystemExit('%s has no field "case", the type and the rank' % path)
        typ, rank = data['case'][0], int(data['case'][1:].split('_')[0])
        adj = ref.dynkin_edges(typ, rank)
        one = Fraction(1)
        tokens = data['summands'][0]['state'].split()
        red_labels = [{int(tok[1:]): 1} for tok in tokens if tok[0] == 'W']
        t = {}
        for e in adj:
            i, j = sorted(e)
            t[(i, j)] = t[(j, i)] = one
        self.A = ref.Alg(adj, red_labels, {i: one for i in range(1, rank + 1)}, t,
                         {i: one for i in range(1, rank + 1)})
        self.states = [ref.parse_state(data['summands'][0]['state'])]
        self.words = FastWords(len(self.states[0]))


class Reducer:
    """Factorizations `e_Y = sum_i c_i (v_i ; u_i)` through given states Z, by integer linear
    algebra in degree 0 of `e_Y A e_Y` (normal forms of the reference normalizer).  A
    factorization is a list of terms `(c, v, u, z)`: time-order words `v` from Y to Z and `u`
    from Z back to Y."""

    def __init__(self, alg):
        self.alg, self.A = alg, alg.A
        self.nf_cache, self.near_cache, self.factor_cache = {}, {}, {}

    def nf(self, y, ops):
        """The normal form `{word: coeff}` of the word `ops` from `y` (cached)."""
        key = (y, ops)
        if key not in self.nf_cache:
            self.nf_cache[key] = {o: c for (_, o), c in
                                  elt_to_int(self.A.normalize({(y, ops): Fraction(1)})).items()}
        return self.nf_cache[key]

    def words_with_dots(self, x, z, k):
        """Time-order words from `x` to `z`: `k` dots at `x`, then a conormal crossing word;
        with their degrees."""
        black = [p for p, d in enumerate(x) if d[0] == 'b']
        out = []
        for w in self.alg.words.basis(z, x):
            dw = self.alg.word_degree(x, w) + 2 * k
            for e in monomials(black, len(x), k):
                out.append((conormal_word(w, e), dw))
        return out

    def products(self, y, z):
        """All pairs `(v, u)` (v : y -> z, u : z -> y, basis elements with dots) with
        `deg v + deg u = 0`.  The number of dots is bounded by the degrees of the words."""
        vw = self.alg.words.basis(z, y)
        uw = self.alg.words.basis(y, z)
        if not vw or not uw:
            return []
        dmin = (min(self.alg.word_degree(y, w) for w in vw)
                + min(self.alg.word_degree(z, w) for w in uw))
        out = []
        for kv in range(max(0, -dmin // 2) + 1):
            for ku in range(max(0, -dmin // 2) + 1 - kv):
                us = self.words_with_dots(z, y, ku)
                for v, dv in self.words_with_dots(y, z, kv):
                    out += [(v, u) for u, du in us if dv + du == 0]
        return out

    def free_double_crossing(self, y, allowed):
        """`psi_k psi_k = e_y` through an allowed neighbour, or None."""
        for k in range(len(y) - 1):
            z = cross_state(y, k)
            if z != y and z in allowed and self.nf(y, (('c', k), ('c', k))) == {(): 1}:
                return [(1, (('c', k),), (('c', k),), z)]
        return None

    def solve(self, y, zs):
        """A factorization of e_y through the states `zs`, as a sorted list of terms, or
        None."""
        prods = [(v, u, z) for z in zs for v, u in self.products(y, z)]
        if not prods:
            return None
        solver = IntSolver([self.nf(y, v + u) for v, u, _ in prods])
        sol = solver.solve({(): 1})
        if sol is None:
            return None
        return sorted((c,) + prods[j] for j, c in sol.items())

    def near_states(self, y, near):
        """The states at distance 1 to `near` from y (adjacent swaps; cached)."""
        key = (y, near)
        if key not in self.near_cache:
            seen, layer = {y}, {y}
            for _ in range(near):
                layer = {cross_state(x, k) for x in layer for k in range(len(x) - 1)} - seen
                seen |= layer
            self.near_cache[key] = frozenset(seen - {y})
        return self.near_cache[key]

    def factor(self, y, allowed, near=2, full=True):
        """A factorization of e_y through the set `allowed`: a free double crossing, else a
        solve over the allowed states at distance <= `near`, else (if `full`) over all of them.
        Returns (terms, method) or None.  The first two stages are cached.  (`allowed` may
        have hundreds of thousands of states: it is never copied.)"""
        others = len(allowed) - (y in allowed)
        if not others:
            return None
        close = frozenset(z for z in self.near_states(y, near) if z in allowed)
        key = (y, close)
        if key not in self.factor_cache:
            f = self.free_double_crossing(y, close)
            if f:
                f = (f, 'free double crossing')
            elif close:
                f = self.solve(y, sorted(close))
                f = f and (f, 'solve, %d states at distance <= %d' % (len(close), near))
            self.factor_cache[key] = f or None
        f = self.factor_cache[key]
        if f is None and full and len(close) < others:
            zs = sorted(z for z in allowed if z != y)
            f = self.solve(y, zs)
            f = f and (f, 'solve, %d states' % len(zs))
        return f or None

    def verify(self, y, terms, allowed):
        """Normal form of the sum is e_y; every word returns to y and passes through an allowed
        state.  `terms` are pairs (c, time-order word)."""
        acc = {}
        for c, ops in terms:
            assert self.A.end(y, ops) == y, 'word does not return'
            st, seen = y, False
            for op in ops:
                st = self.A.after(st, op)
                seen = seen or st in allowed
            assert seen, 'word avoids the allowed states'
            for o, c2 in self.nf(y, ops).items():
                acc[o] = acc.get(o, 0) + c * c2
        assert {o: c for o, c in acc.items() if c} == {(): 1}, 'not a factorization of e_y'


def state_orders(states, seeds=(0, 1, 2)):
    """Orderings of the states, in which candidates for new base states are taken."""
    def adjacent_equal(y):
        return sum(1 for a, b in zip(y, y[1:]) if a[0] == 'b' and a == b)

    def black_run(y):
        best = run = 0
        for d in y:
            run = run + 1 if d[0] == 'b' else 0
            best = max(best, run)
        return best

    orders = {'sorted': list(states),
              'equal-adjacent-first': sorted(states, key=lambda y: -adjacent_equal(y)),
              'one-side-first': sorted(states, key=lambda y: -black_run(y)),
              'non-violated-first': sorted(states, key=is_violated)}
    for seed in seeds:
        sh = list(states)
        random.Random(seed).shuffle(sh)
        orders['random%d' % seed] = sh
    return orders


class Selection:
    """Selection of base states.  A state is *resolved* if it is a base state, or if its identity
    factors through resolved states (its *step*; steps are not composed, and the Lean check
    follows them in the order of `chain`).  Kind A: the step goes through acyclic states only
    (base states with a homotopy, or states of kind A), so the state is acyclic.  Kind E: the
    state is not violated, and its step goes through any resolved states; it can later be
    upgraded to kind A.  The steps are short (often one double crossing); composed into
    factorizations through base states alone they would have many more terms.

    The selection needs to know for each base state whether its witness is a homotopy or a
    comparison: `kind_of(y)` is `'homotopy'` or `'comparison'`.

    The passes over the states visit them in the order of `states`.  A pass with the near solves
    looks only at the *dirty* states, those at distance at most `near` from a state that was
    resolved or upgraded since they were last looked at; for the others the result would be the
    same."""

    def __init__(self, reducer, states, kind_of, near=2, full=True, log=None):
        self.reducer, self.states, self.kind_of = reducer, states, kind_of
        self.near, self.full, self.log = near, full, log
        self.index = {y: i for i, y in enumerate(states)}
        self.base = {}
        self.acyc, self.exact, self.resolved = set(), set(), set()
        self.steps = {}
        self.dirty, self.heap, self.at = set(), None, -1

    def touch(self, y):
        """`y` was resolved or upgraded: the states near it have to be looked at again, in
        the running pass if it has not reached them yet."""
        for x in self.reducer.near_states(y, self.near):
            i = self.index.get(x)
            if i is None or x in self.acyc or i in self.dirty:
                continue
            self.dirty.add(i)
            if self.heap is not None and i > self.at:
                heapq.heappush(self.heap, i)

    def add_base(self, y):
        k = self.kind_of(y)
        if k not in ('homotopy', 'comparison'):
            raise SystemExit('no witness at the base state %s' % state_str(y))
        self.base[y] = k
        self.steps.pop(y, None)
        if k == 'homotopy':
            self.acyc.add(y)
            self.exact.discard(y)
        else:
            self.exact.add(y)
        self.resolved.add(y)
        self.touch(y)

    def look_at(self, y, full):
        """Try to resolve `y`, or to upgrade it.  Returns whether something changed."""
        if y in self.acyc or y in self.base:
            return False
        f = self.reducer.factor(y, self.acyc, self.near, full)
        if f is not None:
            self.steps[y] = ('A',) + f
            self.acyc.add(y)
            self.exact.discard(y)
        elif y not in self.exact and not is_violated(y):
            f = self.reducer.factor(y, self.resolved, self.near, full)
            if f is not None:
                self.steps[y] = ('E',) + f
                self.exact.add(y)
        if f is None:
            return False
        self.resolved.add(y)
        self.touch(y)
        return True

    def close_pass(self, full, deadline):
        """One pass over the unresolved states.  Returns (changed, in time)."""
        changed = False
        if full:
            for y in self.states:
                if deadline is not None and time.time() > deadline:
                    return changed, False
                changed = self.look_at(y, True) or changed
            return changed, True
        self.heap, self.at = sorted(self.dirty), -1
        while self.heap:
            if deadline is not None and time.time() > deadline:
                self.heap = None
                return changed, False
            self.at = heapq.heappop(self.heap)
            self.dirty.discard(self.at)
            changed = self.look_at(self.states[self.at], False) or changed
        self.heap = None
        return changed, True

    def close(self, deadline=None):
        """Resolve states until nothing changes: passes with the cached near solves, then a
        pass with full solves (if enabled), repeated.  Returns False if the deadline passed."""
        while True:
            changed, ok = self.close_pass(False, deadline)
            if not ok:
                return False
            if changed:
                continue
            if not self.full:
                return True
            changed, ok = self.close_pass(True, deadline)
            if not ok:
                return False
            if not changed:
                return True

    def reset(self, base):
        """Start again from the base states `base`, with new objects for the sets."""
        self.base, self.acyc, self.exact, self.steps = {}, set(), set(), {}
        self.resolved = set()
        for y in base:
            self.add_base(y)
        self.dirty = set(range(len(self.states)))

    def covers(self):
        """Whether every state is resolved."""
        return len(self.resolved) == len(self.states)

    def prune(self, deadline=None):
        """Drop base states (latest first) while the closure of the others still resolves every
        state.  When the deadline passes, the last base that resolves every state is kept."""
        # `reset` makes new objects, so the old ones are the selection before an attempt
        closed = False
        for b in list(self.base)[::-1]:
            before = self.base, self.acyc, self.exact, self.resolved, self.steps
            self.reset([z for z in before[0] if z != b])
            in_time = self.close(deadline)
            if in_time and self.covers():
                if self.log:
                    self.log('pruned %s (%d base states)' % (state_str(b), len(self.base)))
                closed = True
                continue
            if in_time and not closed:
                # the steps that `run` found depend on the order in which it added the base
                # states: replace them once by those of one closure of the whole base
                self.reset(list(before[0]))
                closed = in_time = self.close(deadline)
                if closed:
                    continue
            self.base, self.acyc, self.exact, self.resolved, self.steps = before
            self.dirty = set()
            if not in_time:
                return

    def run(self, order, time_limit=None):
        """Add base states from `order` until every state is resolved.  Returns whether it
        finished within the time limit."""
        deadline = None if time_limit is None else time.time() + time_limit
        t0 = time.time()
        for y in order:
            if y in self.resolved:
                continue
            self.add_base(y)
            ok = self.close(deadline)
            if self.log:
                self.log('base %d: %-55s %-10s resolved %d/%d (%.0fs)' % (
                    len(self.base), state_str(y), self.base[y],
                    len(self.resolved), len(self.states), time.time() - t0))
            if not ok:
                return False
        return True

    def chain(self):
        """The states that are not base states, in an order in which the step of every state
        goes through base states and earlier states only (depth first along the steps)."""
        order, mark = [], {}

        def through(y):
            return iter(sorted({z for _, _, _, z in self.steps[y][1]}))

        for y0 in self.states:
            if y0 in self.base or y0 in mark:
                continue
            mark[y0], stack = 0, [(y0, through(y0))]
            while stack:
                y, it = stack[-1]
                for z in it:
                    if z in self.base or mark.get(z) == 1:
                        continue
                    assert z not in mark, 'the steps of the reductions form a cycle'
                    mark[z] = 0
                    stack.append((z, through(z)))
                    break
                else:
                    mark[y] = 1
                    order.append(y)
                    stack.pop()
        return order

    def reductions(self):
        """state -> (kind, terms (c, word), method) for every state that is not a base state,
        in the order of `chain`, verified: the step of a state of kind A goes through base
        states with a homotopy and earlier states of kind A, the step of a state of kind E
        through any base states and earlier states."""
        out = {}
        acyc = {z for z, k in self.base.items() if k == 'homotopy'}
        done = set(self.base)
        for y in self.chain():
            kind = self.steps[y][0]
            acc = defaultdict(int)
            for c, v, u, _ in self.steps[y][1]:
                acc[v + u] += c
            terms = sorted((c, w) for w, c in acc.items() if c)
            self.reducer.verify(y, terms, acyc if kind == 'A' else done)
            out[y] = (kind, terms, self.steps[y][2])
            done.add(y)
            if kind == 'A':
                acyc.add(y)
        return out


def choose_base(reducer, states, kind_of, orders, near=2, full=True, prune=True,
                time_limit=None, log=print):
    """Run the selection for each ordering; keep the smallest base (then the fewest terms).
    `time_limit` is in seconds, for each ordering.  Returns (selection, reductions, table of
    (name, size before pruning, size, seconds, finished))."""
    best, table = None, []
    for name, order in orders.items():
        t0 = time.time()
        sel = Selection(reducer, states, kind_of, near, full)
        done = sel.run(order, time_limit)
        n0 = len(sel.base)
        if done and prune:
            sel.prune(None if time_limit is None else t0 + time_limit)
        table.append((name, n0, len(sel.base), round(time.time() - t0, 1), done))
        log('ordering %-22s base %3d -> %3d  %6.1fs%s' % (
            name, n0, len(sel.base), time.time() - t0, '' if done else
            '  (time limit: %d of %d states resolved)' % (len(sel.resolved),
                                                          len(states))))
        if not done:
            continue
        reds = sel.reductions()
        key = (len(sel.base), sum(len(r[1]) for r in reds.values()))
        if best is None or key < best[0]:
            best = (key, sel, reds)
    if best is None:
        return None, None, table
    return best[1], best[2], table


def cup_class(alg, y0):
    """The states reachable from `y0` by crossings `k` with `psi_k psi_k = 1` (the free-crossing
    class of `y0`)."""
    A = alg.A
    seen, todo = {y0}, [y0]
    while todo:
        y = todo.pop()
        for k in range(len(y) - 1):
            z = cross_state(y, k)
            if z not in seen and z != y and is_free_crossing(A, y, k):
                seen.add(z)
                todo.append(z)
    return seen
