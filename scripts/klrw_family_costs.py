#!/usr/bin/env python3
"""What a family witness costs: the measuring tools behind the options `--start` to
`--summary` of `scripts/klrw_families.py` (a module without a command line).

`run_experiment` solves families of the covering, validates each at some of its states and
prints one line of JSON for each (rows, terms, time of the solve, work of a check);
`summarize` prints tables from such lines.  `check_family_rows` and `check_state_rows` re-check
a family witness and a witness at one state row by row with normal forms alone, as Lean would,
and count the rule applications of the normalizer.
"""
import glob
import json
import os
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_homotopy as hm  # noqa: E402
import klrw_reference_check as ref  # noqa: E402
from klrw_family_solver import (  # noqa: E402
    FamilySolver, cross_ops, dot_ops, from_strands, state_name)


def _acc(acc, tgt, key, c):
    d = acc[tgt]
    d[key] = d.get(key, 0) + c


def _zero_nf(A, acc):
    """Whether all elements of `acc` (`{summand: element}`) have the normal form 0."""
    for tgt, elt in acc.items():
        if A.normalize({k: Fraction(v) for k, v in elt.items() if v}):
            return False
    return True


def _add_composites(acc, y, pre, parts, c0):
    """`acc += c0 * pre ; x` for the parts `(b, x)`, where `pre` are operations from `y`."""
    for b, x in parts:
        for (_, ops), c in x.items():
            _acc(acc, b, (y, pre + ops), c0 * c)


def _add_differential(cert, acc, y, value):
    """`acc += D x` for an element `x = {(b, v, e): c}` at `y`."""
    for (b, v, e), c in value.items():
        _add_composites(acc, y, dot_ops(e) + cross_ops(v), cert.out[b], c)


def check_family_rows(fs):
    """Check, on every generator g, the claimed B-coordinates of D g and
    D h(g) + h(D g) = G g, by normalizing.  Returns (failures, rule steps, seconds)."""
    cert, A = fs.cert, fs.cert.A
    t0, s0, bad = time.time(), A.steps, 0
    for (a, S), hg in fs.h.items():
        ys, sw = fs.gen_info[(a, S)]
        psi = cross_ops(sw)
        bnd = fs.boundary[(a, S)]
        # the boundary claim, per target summand
        claim = defaultdict(dict)
        for (b, S2, u, e), c in bnd.items():
            _, sw2 = fs.gen_info[(b, S2)]
            _acc(claim, b, (ys, dot_ops(e) + cross_ops(u) + cross_ops(sw2)), c)
        _add_composites(claim, ys, psi, cert.out[a], -1)
        ok = _zero_nf(A, claim)
        # D h(g) + h(D g) - G g
        acc = defaultdict(dict)
        _add_differential(cert, acc, ys, hg)
        for (b, S2, u, e), c in bnd.items():
            pre = dot_ops(e) + cross_ops(u)
            for (c2, v, e2), cc in fs.h.get((b, S2), {}).items():
                _acc(acc, c2, (ys, pre + dot_ops(e2) + cross_ops(v)), c * cc)
        _add_composites(acc, ys, psi, [(a, cert.idem[a])], -1)
        ok &= _zero_nf(A, acc)
        bad += not ok
    return bad, A.steps - s0, round(time.time() - t0, 2)


def check_state_rows(sc, h):
    """The same check for a witness h at the one state sc.y, row by row: the boundary
    D b (conormal expansion) against psi_v ; d, and D h(b) + h(D b) = G b."""
    cert, A, y = sc.cert, sc.cert.A, sc.y
    t0, s0, bad = time.time(), A.steps, 0
    for (a, v) in sc.basis:
        psi = cross_ops(v)
        claim = defaultdict(dict)
        for (b, w, e), c in sc.D[(a, v)].items():
            _acc(claim, b, (y, dot_ops(e) + cross_ops(w)), c)
        _add_composites(claim, y, psi, cert.out[a], -1)
        ok = _zero_nf(A, claim)
        acc = defaultdict(dict)
        _add_differential(cert, acc, y, h[(a, v)])
        for (b, w, e), c in sc.D[(a, v)].items():
            for (c2, w2, e2), cc in h[(b, w)].items():
                _acc(acc, c2, (y, dot_ops(hm.mono_add(e, e2)) + cross_ops(w2)), c * cc)
        _add_composites(acc, y, psi, [(a, cert.idem[a])], -1)
        ok &= _zero_nf(A, acc)
        bad += not ok
    return bad, A.steps - s0, round(time.time() - t0, 2)


def sizes(fs):
    """The numbers of rows and terms of the witness of the solver `fs`, and the largest number
    of unknowns of a system.  `h_terms_B` counts the values of `h` in `B`-coordinates."""
    return dict(rows=len(fs.gens),
                h_terms=sum(len(x) for x in fs.h.values()),
                boundary_terms=sum(len(x) for x in fs.boundary.values()),
                h_terms_B=sum(len(x) for x in fs.hB.values()),
                max_slice=fs.max_slice)


def family_record(fs, sts, validate, rnd):
    """Solve a family with the solver `fs`, check its rows and validate it at `validate` of its
    states `sts` (all for -1).  Returns the record, with the key `failure` if there is no
    homotopy, and a text on the failure of the solve or of a check, or None."""
    rec = fs.solve()
    if 'failure' in rec:
        return rec, rec['failure']
    rec.update(sizes(fs))
    rec['row_check'] = list(check_family_rows(fs))
    val = sts if (validate < 0 or len(sts) <= validate) else rnd.sample(sts, validate)
    vals = [fs.validate(y) for y in val]
    rec['validated'] = [v['state'] for v in vals]
    rec['validation_failures'] = sum(v['failures'] for v in vals)
    rec['round_trip_failures'] = sum(v['round_trip_failures'] for v in vals)
    rec['validation_seconds'] = round(sum(v['seconds'] for v in vals), 2)
    bad = (rec['row_check'][0], rec['validation_failures'], rec['round_trip_failures'])
    if any(bad):
        return rec, 'failed checks: %d rows, %d in the validation, %d round trips' % bad
    return rec, None


def time_stored_states(cert, stored, count, rnd, emit):
    """`--present`: compute the witnesses of `scripts/klrw_homotopy.py` at `count` of the states
    with a homotopy in the files that match `stored`, and check them row by row.  Returns the
    texts on the failures."""
    st, failures = [], []
    for f in sorted(glob.glob(stored)):
        st += [s['strands'] for s in ref.read_json(f)['states'] if s['kind'] == 'homotopy']
    for strands in rnd.sample(st, min(count, len(st))):
        y = from_strands(strands)
        t0 = time.time()
        sc = hm.StateComplex(cert, y)
        h, fail = sc.homotopy_series()
        assert fail is None
        sc.verify_homotopy(h)
        secs = time.time() - t0
        chk = check_state_rows(sc, h)
        emit(dict(kind='present', state=state_name(y), rows=len(sc.basis),
                  h_terms=sum(len(x) for x in h.values()),
                  boundary_terms=sum(len(x) for x in sc.D.values()),
                  seconds=round(secs, 2), row_check=list(chk)))
        if chk[0]:
            failures.append('state %s: %d rows failed the check' % (state_name(y), chk[0]))
    return failures


def run_experiment(args, cert, allst, cup, fams):
    """The forms of `scripts/klrw_families.py` without `--json-dir`, for the options `args`, all
    states `allst`, the cup class `cup` and the covering `fams`.  Ends with an error if a family
    has no homotopy or a check fails."""
    def emit(rec):
        line = json.dumps(rec)
        print(line, flush=True)
        if args.out:
            with open(args.out, 'a') as out:
                out.write(line + '\n')

    memb = [set(f.states(allst)) for _, f, _ in fams]
    covered = set().union(*memb)
    emit(dict(kind='covering', summands=cert.size, states=len(allst), cup=len(cup),
              families=len(fams), units=sum(u for _, _, u in fams),
              rows=sum(u for _, _, u in fams) * cert.size,
              covered=len(covered), cup_in_families=len(covered & cup),
              uncovered_noncup=len(set(allst) - cup - covered),
              family_states=[len(s) for s in memb]))
    if args.list:
        for i, (side, f, u) in enumerate(fams):
            print(i, side, f.name(), u, len(memb[i]))
        return
    rnd = random.Random(7)
    witnesses, failures = [], []
    for i, (side, fam, u) in enumerate(fams):
        if i < args.start or (args.stop is not None and i >= args.stop):
            continue
        fs = FamilySolver(cert, fam, args.full_slices, args.progress)
        assert len(fs.gens) == u * cert.size, (len(fs.gens), u)
        rec, bad = family_record(fs, sorted(memb[i]), args.validate, rnd)
        emit(dict(kind='family', index=i, family=fam.name(), side=side, states=len(memb[i]),
                  units=u, distinct_generator_states=len({g[2] for g in fs.gens}), **rec))
        if bad:
            failures.append('family %d (%s): %s' % (i, fam.name(), bad))
        elif args.certificate:
            witnesses.append(fs.witness_json())
    if args.present:
        failures += time_stored_states(cert, args.stored, args.present, rnd, emit)
    if args.certificate and not failures:
        with open(args.certificate, 'w') as f:
            json.dump(dict(source=os.path.basename(args.complex), families=witnesses), f,
                      separators=(',', ':'))
            f.write('\n')
    if failures:
        raise SystemExit('%d failures%s:\n%s' % (
            len(failures), ', %s is not written' % args.certificate if args.certificate else '',
            '\n'.join(failures)))


def summarize(path, stored):
    """Tables from the lines of JSON that `run_experiment` wrote to `path`, and, if `stored`
    is given, the totals of the stored witnesses in the files that match it, with the ratios."""
    with open(path) as f:
        recs = [json.loads(line) for line in f]
    cov = [r for r in recs if r['kind'] == 'covering'][0]
    fams = {r['index']: r for r in recs if r['kind'] == 'family'}
    print('covering: %d families, %d units, %d rows; families solved: %d' %
          (cov['families'], cov['units'], cov['rows'], len(fams)))
    print('| # | family | states | units | rows | gen. states | solve s | s/row | h terms | '
          'boundary terms (B) | max slice | check steps/row | validated (fail) |')
    tot = dict(rows=0, h=0, b=0, s=0, steps=0, chk=0, val=0, fail=0)
    for i in sorted(fams):
        r = fams[i]
        if 'failure' in r:
            print('|', i, '|', r['family'], '| FAILURE', r['failure'])
            continue
        print('| %d | %s | %d | %d | %d | %d | %.0f | %.3f | %d | %d | %d | %.0f | '
              '%d (%d, round trip %d) |' % (
                  i, r['family'], r['states'], r['units'], r['rows'],
                  r['distinct_generator_states'], r['seconds'], r['seconds'] / r['rows'],
                  r['h_terms'], r['boundary_terms'], r['max_slice'],
                  r['row_check'][1] / r['rows'], len(r['validated']),
                  r['validation_failures'], r['round_trip_failures']))
        tot['rows'] += r['rows']
        tot['h'] += r['h_terms']
        tot['b'] += r['boundary_terms']
        tot['s'] += r['seconds']
        tot['steps'] += r['row_check'][1]
        tot['chk'] += r['row_check'][2]
        tot['val'] += len(r['validated'])
        tot['fail'] += r['validation_failures'] + r['round_trip_failures'] + r['row_check'][0]
    rows = max(tot['rows'], 1)
    print('family totals:', tot, 'terms', tot['h'] + tot['b'],
          'terms/row %.2f' % ((tot['h'] + tot['b']) / rows),
          's/row %.3f' % (tot['s'] / rows), 'check steps/row %.0f' % (tot['steps'] / rows))
    if stored:
        summarize_stored(stored, tot)
    for r in recs:
        if r['kind'] == 'present':
            print('present timed:', r['state'], 'rows', r['rows'],
                  'terms', r['h_terms'] + r['boundary_terms'],
                  's %.1f, s/row %.4f, check steps/row %.0f' % (
                      r['seconds'], r['seconds'] / r['rows'], r['row_check'][1] / r['rows']))


def summarize_stored(stored, tot):
    """The totals of the stored witnesses in the files that match `stored`, and their ratios to
    the totals `tot` of the families (`summarize`)."""
    files = sorted(glob.glob(stored))
    if not files:
        raise SystemExit('no file matches --stored %s' % stored)
    n = nh = stored_rows = h = b = hr = hh = 0
    for f in files:
        for st in ref.read_json(f)['states']:
            n += 1
            r = len(st['entries'])
            th = sum(len(e[2]) for e in st['entries'])
            tb = sum(len(e[3]) for e in st['entries'] if len(e) > 3)
            stored_rows, h, b = stored_rows + r, h + th, b + tb
            if st['kind'] == 'homotopy':
                nh, hr, hh = nh + 1, hr + r, hh + th + tb
    print('present: %d base states (%d homotopies, %d comparisons), rows %d, h terms %d, '
          'boundary terms %d, total %d, terms/row %.2f' % (
              n, nh, n - nh, stored_rows, h, b, h + b, (h + b) / max(stored_rows, 1)))
    print('present homotopies only: rows %d, terms %d' % (hr, hh))
    if tot['rows']:
        print('ratios (present homotopies / family covering): rows %.1f, terms %.1f' % (
            hr / tot['rows'], hh / (tot['h'] + tot['b'])))
