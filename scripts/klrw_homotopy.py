#!/usr/bin/env python3
"""Compute witnesses of exactness of a KLRW certificate complex, state by state.

A witness is a contracting homotopy or, at a cup state, a comparison with the Koszul complex of
the dots.  Nothing here is trusted: Lean checks every entry (`KLRW/Certificate/Homotopy.lean`,
`HomotopyModDots.lean`, `Koszul.lean`).

Usage (`--help` lists all options):
    python3 scripts/klrw_homotopy.py INPUT.json[.gz] \
        --state "red 0, black 1, black 0, black 2, black 1, red 1" [--json-out OUT.json]
    python3 scripts/klrw_homotopy.py INPUT.json --all [--json-out OUT.json] \
        [--summary OUT.json] [--jobs N]
    python3 scripts/klrw_homotopy.py INPUT.json --all --reduce --json-dir DIR [--jobs N]

A state is given in Lean syntax (`red m`, `black i`) or in the syntax of the exports
(`W2 V2 V1 V3 V2 W2`).

`--json-dir DIR` writes all that the command `klrw_resolve` (`KLRW/Certificate/Command.lean`)
reads: the witnesses (`states_NNN.json`), factorizations of the entries of the differential into
summand 0 through violated states (`factorizations.json`), and factorizations of the identities
of the states without a witness through other states (`reductions.json`; the list is empty
without `--reduce`).  The formats are described in `klrw_data_files.py`.  If a witness or a
factorization is missing, the script names it and ends with a non-zero exit code, and writes no
data files into DIR.

`--reduce` computes witnesses at some base states only, chosen greedily for several orderings of
the states (`Selection` in `klrw_reduction.py`).  With `--jobs 1` the witness of a base state is
computed when the state is chosen.  With more jobs its kind is predicted as with
`--reduce-estimate`, the witnesses are computed after the selection, and the script stops if a
prediction was wrong; otherwise the files are the same.  With 1000 states or more, the default
is `--orders non-violated-first --near-only --no-prune` (`large_case_options`).

`--mod-dots` and `--mod-dots-images` write the homotopies modulo the dots, in smaller files
(`mod_dots_state`).  With `--modules-only` they first rewrite the files that DIR holds.

`--lean-prefix MODULE` also writes into DIR one Lean module for each file of witnesses and
`Resolution.lean`, which Lake can check in parallel.  DIR must be the folder of the modules
`MODULE.*`, and `MODULE` must define the certificate with a proof `check_cert` of its check.
`--modules-only` computes nothing and writes these modules for the data that DIR holds.

Method.  Fix a state `Y`.  The complex at `Y` has, in the summand `a` (state `X_a`), the
morphisms `Y -> X_a`, with the conormal basis `y^e psi_v`: dots on the black strands of `Y`, then
the crossings of a normal word `v`.  It is free over the polynomial ring of the dots, and the
differential `D` and the idempotents `G` are linear over that ring and preserve the internal
degree.  So a contraction modulo the dots, found by small integer solves
(`DotComplex.contraction0`), lifts by a finite perturbation series
(`StateComplex.homotopy_series`, `KoszulComparison.build_series`).  `--echelon` solves with dots
instead, which is slow beyond 6 strands, as is `--homology`.  If some coefficient of the complex
is not an integer, or with `--rational`, the linear algebra is over Q (`RatSolver`), else over Z
(`IntSolver`); the reductions are always over Z.

Conventions.
* All parameters are 1, as in the Lean data.
* Python words are in time order (first generator first): `('d', p)`, `('c', k)`.  Lean words are
  in list order (head applied last).  The words `v` above are written as in `basisWords`, with no
  conversion.
* States are tuples of `('r', m)` and `('b', colour)`, colours from 1 (Lean label + 1).
* Summands are numbered by their position in the JSON list, as in `cert.summands`.

This file has the command line.  The rest is in modules of its own, whose names other scripts
import from here: `klrw_words.py` (states and words), `klrw_linalg.py` (`IntSolver`,
`RatSolver`), `klrw_state_complex.py` (`Certificate`, the complex at a state and its witnesses),
`klrw_reduction.py` (factorizations and the selection of base states), `klrw_data_files.py` and
`klrw_case_modules.py` (what is written)."""
import argparse
import json
import os
import re
import sys
import tempfile
import time
from collections import defaultdict
from contextlib import closing

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_lean_module as lm  # noqa: E402
import klrw_reference_check as ref  # noqa: E402
from klrw_case_modules import (  # noqa: E402,F401
    STALE_MODULES, lean_modules, lean_names, lean_resolution_module, lean_short_name, lean_state,
    lean_states_module, lean_title, lean_witness_module, write_lean_modules)
from klrw_data_files import (  # noqa: E402,F401
    DATA_KEYS, check_factorizations, coeff_json, data_state, entries, factorizations_json,
    koszul_terms, mod_dots_state, num_data_files, raw_elt_json, reductions_json, terms,
    write_data_folder, write_factorizations, write_json, write_json_file, write_reductions)
from klrw_linalg import (  # noqa: E402,F401
    IntSolver, RatSolver, annihilator, exact, prime_factors, qdiv, rank_mod, torsion_primes)
from klrw_reduction import (  # noqa: E402,F401
    Algebra, Reducer, Selection, choose_base, cup_class, elt_to_int, factor_by_bigon,
    factor_by_identity, factor_general, factorizations, hom_basis, state_orders)
from klrw_state_complex import (  # noqa: E402,F401
    Certificate, Conormal, Degrees, DotComplex, ImageComplex, KoszulComparison, StateComplex,
    add_into, conormal_elt, eliminate, koszul_add, koszul_d, koszul_sign, leading_term,
    normal_terms, validate_conversion)
from klrw_words import (  # noqa: E402,F401
    FACTORIALS, FastWords, all_states, conormal_word, cross_state, end_state_list, is_crossable,
    is_free_crossing, is_red, is_violated, lean_gens, mono_add, mono_dots, monomials,
    normal_words, parse_state_arg, passes_violated, state_str, strands_json, unit,
    word_of_permutation)


# ---------------------------------------------------------------------------------------------
# Witnesses
# ---------------------------------------------------------------------------------------------

def degree_range(sc, extra=6):
    """The internal degrees in which `--homology` looks: those of the basis without dots, and
    `extra` more for the dots."""
    zero = (0,) * sc.n
    degs = [sc.degree(a, v, zero) for a, v in sc.basis]
    return range(min(degs), max(degs) + extra + 1)


def run_state(cert, y, validate=False, homology=False, echelon=False):
    """The witness at the state `y`, as a JSON-able dict in the format of `klrw_data_files.py`:
    a homotopy, else a comparison if `y` is not violated, else the kind `"error"`, without data.
    The homotopies are found by perturbation from the complex modulo the dots, or with
    `echelon` by echelon forms of the slices of the differential (slow beyond 6 strands, as is
    `homology`, the ranks of the homology of a complex that is not contractible)."""
    t0 = time.time()
    sc = StateComplex(cert, y)
    sc.check_degrees()
    if validate:
        validate_conversion(sc)
    h, fail = sc.homotopy() if echelon else sc.homotopy_series()
    if fail is None:
        sc.verify_homotopy(h)
    res = dict(state=state_str(y), strands=strands_json(y), basis=len(sc.basis))
    if fail is None:
        ents = entries(sc, h)
        res.update(kind='homotopy', status='contractible', entries=ents,
                   num_terms=sum(len(e[2]) + len(e[3]) for e in ents))
    else:
        res.update(failure=fail)
        if homology:
            degs = degree_range(sc)
            res['degree_range'] = [degs.start, degs.stop - 1]
            res['homology'] = {}
            for hd in sorted(set(cert.hdeg)):
                hom = sc.homology_ranks(hd, degs)
                if hom:
                    res['homology'][str(hd)] = {str(d): list(v) for d, v in hom.items()}
        if is_violated(y):
            res.update(kind='error', status='violated state, not contractible')
        else:
            kc = KoszulComparison(sc)
            g, p, h2, fail2 = kc.build(echelon)
            if fail2 is not None:
                res.update(kind='error', status='comparison failed', comparison_failure=fail2)
            else:
                kc.verify(g, p, h2)
                ents = entries(sc, h2)
                lift = [[list(J), terms(g[J])] for J in kc.subsets]
                proj = [[a, list(v), koszul_terms(p[(a, v)])] for a, v in sc.basis]
                res.update(kind='comparison', status='comparison', entries=ents, lift=lift,
                           proj=proj,
                           num_terms=sum(len(e[2]) + len(e[3]) for e in ents),
                           lift_terms=sum(len(t[1]) for t in lift),
                           proj_terms=sum(len(f) for t in proj for _, f in t[2]))
    res['seconds'] = round(time.time() - t0, 2)
    return res


def run_tasks(worker, tasks, jobs):
    """The results of `worker` on `tasks`, in their order, each when it and those before it are
    done.  With more than one job every task runs in a process of its own, `jobs` of them at a
    time, so that the memory of a task is returned when it ends (a solver process at 10 strands
    grows by gigabytes with each task).  If one of the processes dies, say for lack of memory,
    the run ends with an error; a `multiprocessing.Pool` would wait for ever.  A caller that may
    stop before the last result closes the generator (`contextlib.closing`), which ends the
    processes at once.  (Python 3.11 or later, for `max_tasks_per_child`.)"""
    if jobs <= 1 or len(tasks) <= 1:
        for t in tasks:
            yield worker(t)
        return
    from concurrent.futures import ProcessPoolExecutor
    from concurrent.futures.process import BrokenProcessPool
    with ProcessPoolExecutor(jobs, max_tasks_per_child=1) as pool:
        try:
            yield from pool.map(worker, tasks)
        except BrokenProcessPool:
            raise SystemExit('a process of the solver died (out of memory?): use fewer '
                             'processes') from None
        except BaseException:
            running = list((pool._processes or {}).values())
            pool.shutdown(wait=False, cancel_futures=True)
            for process in running:
                process.terminate()
            raise


def _worker(args):
    """The result of `run_state` for one task `(path, state, homology, echelon, rational)`, with
    an optional sixth entry `validate`; also used by `klrw_families.py`."""
    path, y, homology, echelon, rational, *validate = args
    return run_state(Certificate(path, rational), y, any(validate), homology, echelon)


def spill_result(res, out):
    """Write the result `res` of `run_state` to the file `out`; returns it without the data."""
    with open(out, 'w') as f:
        json.dump(res, f, separators=(',', ':'))
    return {k: v for k, v in res.items() if k not in DATA_KEYS}


def _spill_worker(args):
    """`spill_result` for one task: a task of `_worker` and the name of the file."""
    task, out = args
    return spill_result(_worker(task), out)


def state_tasks(args, cert, states):
    """The tasks of `_worker` for `states`, with the options `args`."""
    return [(args.json, y, args.homology, args.echelon, cert.rational, args.validate)
            for y in states]


class WitnessStore:
    """The witnesses at the base states of a run with `--reduce`.  Their data is large (megabytes
    at 8 strands): it is kept in files of `folder`, and in memory only the rest."""

    def __init__(self, args, cert, folder):
        self.args, self.cert, self.folder = args, cert, folder
        self.results = {}           # state -> (result without the data, file)

    def add(self, y, res, path):
        """Record and print a result; stop if it is not a witness."""
        self.results[y] = res, path
        print('witness %d: %-55s %-10s %6.1fs' % (len(self.results), res['state'], res['kind'],
                                                 res['seconds']), flush=True)
        if res['kind'] == 'error':
            raise SystemExit('no witness at the state %s (%s): %s' % (
                res['state'], res['status'], res.get('comparison_failure', res['failure'])))

    def kind(self, y):
        """The kind of the witness at `y`, which is computed if it is not there."""
        if y not in self.results:
            path = os.path.join(self.folder, '%d.json' % len(self.results))
            res = run_state(self.cert, y, self.args.validate, self.args.homology,
                            self.args.echelon)
            self.add(y, spill_result(res, path), path)
        return self.results[y][0]['kind']

    def compute_all(self, kinds):
        """Compute the witnesses at the states of `kinds` in parallel; stop at the first one
        whose kind is not the one that `kinds` predicts."""
        paths = [os.path.join(self.folder, '%d.json' % j) for j in range(len(kinds))]
        tasks = list(zip(state_tasks(self.args, self.cert, kinds), paths))
        with closing(run_tasks(_spill_worker, tasks, self.args.jobs)) as found:
            for (y, kind), path, res in zip(kinds.items(), paths, found):
                self.add(y, res, path)
                if res['kind'] != kind:
                    raise SystemExit('the witness at %s is not a %s as predicted: run again '
                                     'with --jobs 1' % (res['state'], kind))

    def summary(self, y):
        """The result at `y` without the data."""
        return self.results[y][0]

    def data(self, y):
        """The result at `y` with the data."""
        with open(self.results[y][1]) as f:
            return json.load(f)


# ---------------------------------------------------------------------------------------------
# Lean modules for the data
# ---------------------------------------------------------------------------------------------

def lean_case(args, cert):
    """The name of the module, the title and the number of vertices of the case, from the
    options."""
    return (args.lean_prefix, args.lean_title or args.lean_prefix.split('.')[-1],
            args.lean_vertices or cert.num_vertices)


def check_lean_modules(args, cert):
    """Stop before the solve if the Lean modules for the data could not be written: the names are
    too long, or a file written by hand is in the way.  The modules are made up, with no data."""
    digest = lm.no_digest(None)
    lm.check_modules(args.json_dir, lean_modules(*lean_case(args, cert), cert, 0, 0,
                                                 [digest], (digest, digest)))


def check_no_families(directory):
    """Stop if the data folder holds witnesses of `scripts/klrw_families.py`: `klrw_resolve`
    would read them together with the data of this script, and they may be hours of work."""
    if os.path.isdir(directory) and any(re.fullmatch(r'families_\d{3,}\.json', name)
                                        for name in os.listdir(directory)):
        raise SystemExit('%s holds family witnesses (families_NNN.json) of '
                         'scripts/klrw_families.py: use another folder' % directory)


def lean_modules_from_args(args, cert, nbase, nstates):
    """`--lean-prefix`: write the Lean modules for the data in `--json-dir`."""
    write_lean_modules(args.json_dir, *lean_case(args, cert), cert,
                       num_data_files(nbase, args.chunk), nstates, nbase)


def lean_modules_only(args, cert):
    """`--modules-only`: write the Lean modules for the data that `--json-dir` already holds."""
    names = sorted(n for n in os.listdir(args.json_dir) if re.fullmatch(r'states_\d{3}\.json', n))
    missing = sorted({'states_%03d.json' % j for j in range(int(names[-1][7:10]) + 1)}
                     - set(names)) if names else ['states_000.json']
    missing += [n for n in ('factorizations.json', 'reductions.json')
                if not os.path.exists(os.path.join(args.json_dir, n))]
    if missing:
        raise SystemExit('missing data files in %s: %s' % (args.json_dir, ', '.join(missing)))
    nbase = sum(len(ref.read_json(os.path.join(args.json_dir, n))['states']) for n in names)
    reds = ref.read_json(os.path.join(args.json_dir, 'reductions.json'))['reductions']
    nstates = len(all_states(cert.states[0]))
    if nbase + len(reds) != nstates:
        raise SystemExit('incomplete data in %s: %d witnesses and %d reductions for %d states'
                         % (args.json_dir, nbase, len(reds), nstates))
    if args.mod_dots:
        # after all tests, those of the modules included: this drops terms of the data, and a
        # folder that is refused stays as it is
        digest = lm.no_digest(None)
        lm.check_modules(args.json_dir, lean_modules(
            *lean_case(args, cert), cert, nstates, nbase, [digest] * len(names),
            (digest, digest)))
        for n in names:
            path = os.path.join(args.json_dir, n)
            d = ref.read_json(path)
            write_json(path, d['source'], d['states'], args.mod_dots)
    write_lean_modules(args.json_dir, *lean_case(args, cert), cert,
                       len(names), nbase + len(reds), nbase)
    print('modules for %d files of witnesses (%d base states of %d states)'
          % (len(names), nbase, nbase + len(reds)))


# ---------------------------------------------------------------------------------------------
# The mode `--reduce`
# ---------------------------------------------------------------------------------------------

LARGE_CASE_STATES = 1000


def large_case_options(args, states):
    """The defaults of `--reduce` (all orderings, solves over all base states, pruning) do not
    finish for a case with 8 strands (5040 states).  Unless one of these options is given, a
    large case gets the options that were used for `sl₅`, `ω₂` and `so₈`, `ω₁`: one ordering,
    reductions through nearby base states only, no pruning."""
    if len(states) >= LARGE_CASE_STATES and not (args.orders or args.near_only or args.no_prune):
        args.orders, args.near_only, args.no_prune = 'non-violated-first', True, True
        print('large case (%d states): --orders non-violated-first --near-only --no-prune'
              % len(states), flush=True)


def selected_orders(args, states):
    """The orderings that `--orders` names, by default all of `state_orders`."""
    large_case_options(args, states)
    orders = state_orders(states)
    if args.orders:
        names = args.orders.split(',')
        unknown = [k for k in names if k not in orders]
        if unknown:
            raise SystemExit('--orders: no ordering %s, only %s'
                             % (', '.join(map(repr, unknown)), ', '.join(orders)))
        orders = {k: orders[k] for k in names}
    return orders


def predicted_kind(cups):
    """The function that predicts the kind of the witness at a state: a comparison exactly in the
    free-crossing class `cups` of the first state."""
    return lambda y: 'comparison' if y in cups else 'homotopy'


def reduce_estimate(args):
    """`--reduce-estimate`: the selection of base states from the algebra alone."""
    t0 = time.time()
    alg = Algebra(args.json)
    states = all_states(alg.states[0])
    cups = cup_class(alg, alg.states[0])
    print('%d states; free-crossing class of the first state (counted as cup states): %d'
          % (len(states), len(cups)), flush=True)

    def log(msg):
        print('  [%.0fs] %s' % (time.time() - t0, msg), flush=True)

    reducer = Reducer(alg)
    for name, order in selected_orders(args, states).items():
        sel = Selection(reducer, states, predicted_kind(cups), args.near, not args.near_only,
                        log=log)
        done = sel.run(order, args.time_limit)
        print('ordering %s: %s, base %d, resolved %d of %d, %.0fs' % (
            name, 'finished' if done else 'time limit', len(sel.base),
            len(sel.resolved), len(states), time.time() - t0), flush=True)


def print_reductions(base, sel, reds, seconds):
    """Print the base states and the size of the reductions."""
    print('base (%d states):' % len(base))
    for y in base:
        print('  %-55s %s' % (state_str(y), sel.base[y]))
    kinds = defaultdict(int)
    for k, _, _ in reds.values():
        kinds[k] += 1
    print('reductions: %s; terms max %d, words max %d; total %.1fs' % (
        dict(kinds), max((len(r[1]) for r in reds.values()), default=0),
        max((len(o) for r in reds.values() for _, o in r[1]), default=0), seconds))


def write_summary(path, data):
    """Write a file of `--summary`."""
    with open(path, 'w') as f:
        json.dump(data, f, indent=1)


def reduce_summary(table, base, sel, reds, store):
    """The data of `--summary` for a run with `--reduce`."""
    return dict(orderings=[list(t) for t in table],
                base=[[state_str(y), sel.base[y]] for y in base],
                reductions=[[state_str(y), r[0], len(r[1]), r[2]] for y, r in reds.items()],
                witnesses=[store.summary(y) for y in base])


def reduce_main(args, cert):
    """`--reduce`: base states, their witnesses, and the reductions of all other states."""
    t0 = time.time()
    states = all_states(cert.states[0])
    orders = selected_orders(args, states)
    facs = None
    if args.json_dir:
        # first, so that a case without them fails before the long computation
        facs = factorizations(cert)
        check_factorizations(facs)
        os.makedirs(args.json_dir, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.klrw-solver-', dir=args.json_dir,
                                     ignore_cleanup_errors=True) as folder:
        store = WitnessStore(args, cert, folder)
        # The selection needs the kind of the witness at each base state.  With several jobs
        # the kinds are predicted as in `--reduce-estimate`, the witnesses are computed in
        # parallel after the selection, and the prediction is compared with them.
        parallel = args.jobs > 1
        kind_of = predicted_kind(cup_class(cert, cert.states[0])) if parallel else store.kind
        sel, reds, table = choose_base(Reducer(cert), states, kind_of, orders, args.near,
                                       not args.near_only, not args.no_prune, args.time_limit)
        if sel is None:
            raise SystemExit('no ordering finished')
        base = [y for y in states if y in sel.base]
        if args.json_dir:
            num_data_files(len(base), args.chunk)
        if parallel:
            store.compute_all({y: sel.base[y] for y in base})
        print_reductions(base, sel, reds, time.time() - t0)
        write_reduced_case(args, cert, base, reds, facs, store)
    if args.lean_prefix:
        lean_modules_from_args(args, cert, len(base), len(states))
    if args.summary:
        write_summary(args.summary, reduce_summary(table, base, sel, reds, store))


def write_reduced_case(args, cert, base, reds, facs, store):
    """The data files of `reduce_main`: the witnesses of `store` at the states `base`, the
    reductions `reds` and, for `--json-dir`, the factorizations `facs`."""
    source = os.path.basename(args.json)
    if args.reductions:
        write_reductions(args.reductions, reds)
    if args.json_out:
        write_json(args.json_out, source, [store.data(y) for y in base], args.mod_dots)
    if args.json_dir:
        chunks = ([store.data(y) for y in base[j:j + args.chunk]]
                  for j in range(0, len(base), args.chunk))
        write_data_folder(args.json_dir, source, chunks, facs, reds, args.mod_dots)


# ---------------------------------------------------------------------------------------------
# The mode without `--reduce`
# ---------------------------------------------------------------------------------------------

def selected_states(ap, args, cert):
    """The states of `--all` or `--state`."""
    if args.all:
        return all_states(cert.states[0])
    if not args.state:
        ap.error('give --state or --all')
    x, y = cert.states[0], parse_state_arg(args.state)
    if sorted(x) != sorted(y) or [d for d in x if d[0] == 'r'] != [d for d in y if d[0] == 'r']:
        ap.error('--state: [%s] does not have the strands of the complex, [%s]'
                 % (state_str(y), state_str(x)))
    if args.json_dir and os.path.exists(os.path.join(args.json_dir, 'reductions.json')):
        ap.error('--state: %s holds the data of a complete run' % args.json_dir)
    return [y]


def checked_factorizations(args, cert):
    """Compute and print the factorizations, stop if one is missing, and write the file of
    `--factorizations`."""
    facs = factorizations(cert, args.force_general)
    for a, y, method in facs:
        print('summand %d: %s' % (a, ('%d terms, %s' % (len(y), method)) if y is not None
                                  else 'NO factorization over Z: %s' % method))
    check_factorizations(facs)
    if args.factorizations:
        os.makedirs(os.path.dirname(os.path.abspath(args.factorizations)), exist_ok=True)
        write_factorizations(args.factorizations, facs)
    return facs


def result_line(res):
    """The line that is printed for a result of `run_state`."""
    line = '%-55s %-17s basis %3d  %6.1fs' % (res['state'], res['status'], res['basis'],
                                             res['seconds'])
    if res['kind'] in ('homotopy', 'comparison'):
        line += '  terms %d' % res['num_terms']
    if res['kind'] == 'comparison':
        line += '  lift terms %d  proj terms %d' % (res['lift_terms'], res['proj_terms'])
    if res['kind'] != 'homotopy':
        line += '  failure %s homology %s' % (res['failure'], res.get('homology'))
    if res['kind'] == 'error':
        line += '  %s' % res.get('comparison_failure')
    return line


def states_main(ap, args, cert):
    """The witnesses at the states of `--all` or `--state`."""
    facs = None
    if args.factorizations or args.json_dir:
        facs = checked_factorizations(args, cert)
        if not (args.all or args.state) and args.factorizations:
            return
    states = selected_states(ap, args, cert)
    if args.json_dir:
        num_data_files(len(states), args.chunk)
    t0 = time.time()
    if args.jobs > 1:
        results = list(run_tasks(_worker, state_tasks(args, cert, states), args.jobs))
    else:
        results = [run_state(cert, y, args.validate, args.homology, args.echelon)
                   for y in states]
    for res in results:
        print(result_line(res), flush=True)
    print('total %.1fs' % (time.time() - t0))
    source = os.path.basename(args.json)
    if args.json_out:
        write_json(args.json_out, source, results, args.mod_dots)
    if args.summary:
        write_summary(args.summary, [{k: v for k, v in r.items() if k not in DATA_KEYS}
                                     for r in results])
    bad = ['%s: %s' % (r['state'], r['status']) for r in results if r['kind'] == 'error']
    if bad:
        # `--json-out` and `--summary` hold what was found, but no data folder is written
        raise SystemExit('no witness at %d of %d states:\n%s'
                         % (len(bad), len(results), '\n'.join(bad)))
    if args.json_dir:
        chunks = [results[j:j + args.chunk] for j in range(0, len(results), args.chunk)]
        write_data_folder(args.json_dir, source, chunks, facs, {} if args.all else None,
                          args.mod_dots)
        if args.lean_prefix:
            lean_modules_from_args(args, cert, len(results), len(results))


# ---------------------------------------------------------------------------------------------
# The command line
# ---------------------------------------------------------------------------------------------

def build_parser():
    """The options."""
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('json')
    ap.add_argument('--state')
    ap.add_argument('--all', action='store_true')
    ap.add_argument('--json-out', '--out', dest='json_out', help='JSON output with the data')
    ap.add_argument('--json-dir', help='directory for chunked JSON files states_NNN.json')
    ap.add_argument('--chunk', type=int, default=15, help='states per chunked JSON file')
    ap.add_argument('--summary', help='JSON summary without the data')
    ap.add_argument('--factorizations', help='JSON file with the factorizations through violated '
                    'states of the entries of the differential from hdeg 1 to summand 0')
    ap.add_argument('--force-general', action='store_true',
                    help='factorizations: use the general solve only (for testing; not '
                    'with --reduce)')
    ap.add_argument('--lean-prefix', help='with --json-dir: also write there the Lean modules '
                    'StatesNNN.lean and Resolution.lean that check the data; the name of the '
                    'module of the certificate, e.g. KLRW.Certificate.Sl4Omega2 (the modules are '
                    'PREFIX.StatesNNN and PREFIX.Resolution, so the directory is its folder)')
    ap.add_argument('--modules-only', action='store_true', help='with --json-dir and '
                    '--lean-prefix: compute nothing, write the Lean modules for the data that '
                    'the directory already holds')
    ap.add_argument('--lean-title', help='the case, for the docstrings, e.g. "`sl₄`, `ω₂`"')
    ap.add_argument('--lean-vertices', type=int, help='number of vertices of the Dynkin diagram '
                    '(default: the rank in the field `case` of the input, else the largest '
                    'colour)')
    ap.add_argument('--reduce', action='store_true',
                    help='with --all: select base states, compute witnesses only there, and '
                    'write reductions.json (factorizations of the other identities)')
    ap.add_argument('--reduce-estimate', action='store_true',
                    help='only the selection of base states, without the complex: every state '
                    'outside the free-crossing class of the first state counts as acyclic')
    ap.add_argument('--orders', help='comma-separated orderings for --reduce (default: all of '
                    'sorted, equal-adjacent-first, one-side-first, non-violated-first, '
                    'random0, random1, random2; with 1000 states or more: '
                    'non-violated-first, with --near-only and --no-prune)')
    ap.add_argument('--near', type=int, default=2,
                    help='--reduce: first try base states within this crossing distance')
    ap.add_argument('--near-only', action='store_true',
                    help='--reduce: never solve over all base states at once')
    ap.add_argument('--no-prune', action='store_true', help='--reduce: skip pruning')
    ap.add_argument('--time-limit', type=float, help='--reduce: seconds per ordering')
    ap.add_argument('--reductions', help='JSON file for the reductions (also written as '
                    'reductions.json in --json-dir)')
    ap.add_argument('--validate', action='store_true', help='validate the basis conversion')
    ap.add_argument('--homology', action='store_true', help='also the ranks of the homology '
                    'at the states that are not contractible (slow beyond 6 strands)')
    ap.add_argument('--no-homology', action='store_true', help='the default; kept for old '
                    'command lines')
    ap.add_argument('--echelon', action='store_true', help='find the homotopies by echelon '
                    'forms of the slices of the differential instead of perturbation from the '
                    'complex modulo the dots (slow beyond 6 strands)')
    ap.add_argument('--mod-dots', action='store_const', const='boundaries', help='write the '
                    'contracting homotopies modulo the dots (kind "homotopy_mod_dots"); with '
                    '--modules-only, rewrite the data files of --json-dir in this form first')
    ap.add_argument('--mod-dots-images', dest='mod_dots', action='store_const', const='images',
                    help='as --mod-dots, without the boundaries: Lean computes them')
    ap.add_argument('--rational', action='store_true', help='all linear algebra over Q, even if '
                    'the coefficients of the certificate are integers (the default is over Q '
                    'exactly when some coefficient is not an integer)')
    ap.add_argument('--jobs', type=int, default=1,
                    help='processes for the witnesses (with --reduce: see the module '
                    'docstring)')
    return ap


def check_options(ap, args):
    """Stop, before anything is computed, if the options do not fit together."""
    if args.chunk < 1:
        ap.error('--chunk must be positive')
    if args.reduce_estimate:
        return
    if args.modules_only:
        if not (args.json_dir and args.lean_prefix):
            ap.error('--modules-only needs --json-dir and --lean-prefix')
        return
    if args.lean_prefix and not args.json_dir:
        ap.error('--lean-prefix needs --json-dir')
    if args.lean_prefix and not args.all:
        ap.error('--lean-prefix needs --all')
    if args.reduce:
        if not args.all:
            ap.error('--reduce needs --all')
        if args.factorizations or args.force_general:
            ap.error('--reduce does not use --factorizations and --force-general: '
                     'factorizations.json is written into --json-dir')


def main():
    ap = build_parser()
    args = ap.parse_args()
    check_options(ap, args)
    if not os.path.exists(args.json) or os.path.isdir(args.json):
        ap.error('%s is not a file' % args.json)
    if args.reduce_estimate:
        return reduce_estimate(args)
    cert = Certificate(args.json, True if args.rational else None)
    if args.modules_only:
        return lean_modules_only(args, cert)
    if args.json_dir:
        check_no_families(args.json_dir)
        if args.lean_prefix:
            check_lean_modules(args, cert)
    if cert.rational:
        print('coefficients not all integers: linear algebra over Q', flush=True)
    if args.reduce:
        return reduce_main(args, cert)
    states_main(ap, args, cert)


if __name__ == '__main__':
    main()
