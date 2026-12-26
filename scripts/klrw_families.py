#!/usr/bin/env python3
"""Witnesses of exactness for families of states: one contracting homotopy for many states.

`scripts/klrw_homotopy.py` finds a witness of exactness for one state at a time.  This script
finds one witness for a whole family of states, in the form that
`KLRW.Certificate.checkFamilyWitness` checks, and writes the data folder of a case
(`--json-dir`), which the Lean command `klrw_resolve` reads.  It is not trusted: Lean checks
what it writes.  Families, the bases and the solve are explained in
`scripts/klrw_family_solver.py`; measurements are in `docs/plan-ten-strands.md`, section 6.2.

Usage (`COMPLEX.json` is an export of a complex, e.g. the output of `scripts/klrw_complex.py`;
for the options see `--help`):

    python3 scripts/klrw_families.py COMPLEX.json --json-dir DIR [--jobs N] [--chunk K]
        [--family-time-limit SECONDS] [--keep-families FOLDER] [--states-only]
        [--lean-prefix MODULE [--lean-cert MODULE] [--lean-title T] [--modules-only]
         [--lean-namespace NAME] [--lean-check NAME] [--lean-state NAME]]
    python3 scripts/klrw_families.py COMPLEX.json --list
    python3 scripts/klrw_families.py COMPLEX.json [--start I] [--stop J] [--validate K]
        [--present K --stored GLOB] [--out FILE.jsonl] [--certificate FILE.json]
    python3 scripts/klrw_families.py --summary FILE.jsonl [--stored GLOB]

Covering.  `leaves` computes the families `(P | a | rest)` and `(rest | a | S)` of
`docs/plan-ten-strands.md`: walk from both ends of the states of the cup class; at a pair
(content of a beginning, content of an ending) choose the cheaper side; a strand that continues
a state of the cup class gives the next pair, and one that does not gives a family.

The data folder of a case (`--json-dir DIR`):
* `families_NNN.json`: the witnesses of the families of the covering, `K` in a file;
* `states_NNN.json`: a witness, computed as in `scripts/klrw_homotopy.py`, at every state that
  no solved family covers and that is not reduced;
* `factorizations.json`, as `scripts/klrw_homotopy.py` writes it;
* `reductions.json`, written last: the states of the cup class that are reduced to the first
  state of the complex, each by a double crossing that is the identity (`cup_reductions`), so
  that the cup class costs one comparison with the Koszul complex, which is expensive;
* with `--lean-prefix MODULE` (`DIR` is `KLRW/Certificate/Name` for `KLRW.Certificate.Name`)
  one Lean module for each file of witnesses, and `Resolution.lean`, so that Lake checks the
  files in parallel.  The Lean command `klrw_resolve ... with modules` calls the script in this
  way, with `--modules-only`.

With more than one job each family is solved in a process of its own, so that its memory is
returned when it is done (gigabytes at 10 strands).

Certificates.  A file `families_NNN.json` (and the file of `--certificate FILE.json`, which
holds all families that were solved) is `{"source": ..., "families": [...]}`.  A
family is `{"kind": "family", "blocks": [sizes], "strands": [reference state], "entries":
[...]}`: the states of the family are the states with the strands of the reference state in
each block.  An entry `[a, word, image, boundary]` is one generator: the summand `a`, Lean's
normal word of the shuffle into the state of `a` (the source of the word is a state of the
family), the value of the homotopy on it as terms `[b, coefficient, dots, word]`, and the
`B`-coordinates of its boundary as terms `[b, coefficient, dots, block word, shuffle word]`.

Without `--json-dir` the script measures what family witnesses cost
(`scripts/klrw_family_costs.py`): it solves the families number `I` to `J - 1` of the covering
(all of them by default), validates each at `K` of its states and prints one line of JSON for
each; `--present K` does the same for the witnesses of `scripts/klrw_homotopy.py` at `K` of the
states of the stored files that match `GLOB`; `--summary` prints tables from such lines.  If a
family has no homotopy or a check fails, the script ends with a non-zero exit code after the
last line, and does not write the file of `--certificate`.
"""
import argparse
import json
import os
import re
import sys
import textwrap
import time
from collections import Counter
from contextlib import closing
from fractions import Fraction
from functools import lru_cache
from math import comb, prod

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_family_costs as costs  # noqa: E402
import klrw_homotopy as hm  # noqa: E402
import klrw_lean_module as lm  # noqa: E402
import klrw_reference_check as ref  # noqa: E402
from klrw_family_solver import (  # noqa: E402
    Family, FamilySolver, family_header, from_strands, state_name, stored_family)


def leaf_blocks(x0, cup):
    """The covering of `leaves` in terms of contents, for the first state `x0` and its cup class
    `cup`.  Strands are tuples `('r', j, ...)` with `j` the index of the red strand, or
    `('b', ...)`.  Returns `(labels, m, blocks, nodes)`: the kinds of strands, how often each
    occurs, a sorted list of `(side, here, a, units)` and the number of pairs that the walk
    visits.  `here` is the content of the outer block `P` or `S`, as numbers for `labels`, `a`
    the middle strand and `units` the number of generators of the family for each summand whose
    state has the strands of `x0`."""
    n = len(x0)
    labels = sorted(set(x0))
    total = Counter(x0)
    m = tuple(total[c] for c in labels)
    key = lambda cnt: tuple(cnt[c] for c in labels)
    front, back = {}, {}
    for s in cup:
        for k in range(n):
            front.setdefault(key(Counter(s[:k])), set()).add(s[k])
            back.setdefault(key(Counter(s[n - k:])), set()).add(s[n - k - 1])

    def units(p, a):
        i = labels.index(a)
        return prod(comb(mc, pc) for mc, pc in zip(m, p)) * (m[i] - p[i])

    def possible(p, a, side):
        """Whether the strand `a` can come next to the block `p`: for a red strand, all red
        strands before it (side 'front') or after it (side 'back') must be in the block, since
        red strands do not cross."""
        if a[0] != 'r':
            return True
        j = a[1]
        other = [labels.index(r) for r in labels if r[0] == 'r' and
                 (r[1] < j if side == 'front' else r[1] > j)]
        return all(p[i] == m[i] for i in other)

    def steps(p, s, side):
        """The next pairs and the families `(here, a)` of the pair `(p, s)`, for the choice
        `side`."""
        here, table = (p, front) if side == 'front' else (s, back)
        pairs, found = [], []
        for i, a in enumerate(labels):
            if p[i] + s[i] == m[i]:
                continue
            if a in table.get(here, ()):
                nxt = tuple(x + (j == i) for j, x in enumerate(here))
                pairs.append((nxt, s) if side == 'front' else (p, nxt))
            elif possible(here, a, side):
                found.append((here, a))
        return pairs, found

    @lru_cache(maxsize=None)
    def cost(p, s):
        """The least number of units for the pair, and the side with it."""
        best = None
        for side in ('front', 'back'):
            pairs, found = steps(p, s, side)
            u = sum(units(*f) for f in found) + sum(cost(*q)[0] for q in pairs)
            if best is None or u < best[0]:
                best = (u, side)
        return best

    zero = tuple(0 for _ in labels)
    out, stack, visited = set(), [(zero, zero)], set()
    while stack:
        pair = stack.pop()
        if pair in visited:
            continue
        visited.add(pair)
        side = cost(*pair)[1]
        pairs, found = steps(*pair, side)
        stack += pairs
        out.update((side, here, a) for here, a in found)
    return labels, m, [(side, here, a, units(here, a)) for side, here, a in sorted(out)], \
        len(visited)


def leaves(cert, cup):
    """Families `(P | a | rest)` (side 'front') and `(rest | a | S)` (side 'back') that contain
    no state of the cup class `cup` and cover the states outside it, except possibly some, which
    `write_case` treats one by one: a list of `(side, family, units)`, for `units` see
    `leaf_blocks`."""
    x0 = cert.states[0]
    labels, _, found, _ = leaf_blocks(x0, cup)
    fams = []
    for side, here, a, units in found:
        P = tuple(c for c, k in zip(labels, here) for _ in range(k))
        rest = list(x0)
        for d in P + (a,):
            rest.remove(d)
        blocks = ([P] if P else []) + [(a,)] + ([tuple(rest)] if rest else [])
        if side == 'back':
            blocks = blocks[::-1]
        fams.append((side, Family(cert, blocks), units))
    return fams


def family_case(path):
    """The complex of `path`, all its states, its cup class and the covering by families."""
    cert = hm.Certificate(path)
    cup = hm.cup_class(cert, cert.states[0])
    return cert, hm.all_states(cert.states[0]), cup, leaves(cert, cup)


class TimeLimit(Exception):
    """The solve of a family took more time than `--family-time-limit`."""


def _time_limit(signum, frame):
    raise TimeLimit()


def _family_worker(args):
    """Solve the family number `i` of the covering, with the blocks `blocks`, and write its
    witness to the file `out`; `options` are the last arguments of `FamilySolver`.  Returns
    the record of the solve; it has the key `failure` if there is no homotopy, or if the solve
    took more than `limit` seconds (for a `limit` that is not 0)."""
    import signal
    path, i, blocks, out, limit, options = args
    cert = hm.Certificate(path)
    fam = Family(cert, blocks)
    rec = dict(index=i, family=fam.name())
    signal.signal(signal.SIGALRM, _time_limit)
    signal.alarm(limit)
    try:
        fs = FamilySolver(cert, fam, *options)
        rec['rows'] = len(fs.gens)
        rec.update(fs.solve())
        signal.alarm(0)
        if 'failure' not in rec:
            # written under another name first: an interrupted run must not leave a truncated
            # file, on which a later run with `--keep-families` would stop
            with open(out + '.tmp', 'w') as f:
                json.dump(fs.witness_json(), f, separators=(',', ':'))
            os.replace(out + '.tmp', out)
    except TimeLimit:
        rec.setdefault('rows', 0)
        rec['failure'] = 'not solved in %d seconds' % limit
    finally:
        signal.alarm(0)
    return rec


def cup_reductions(cert, cup, rest):
    """Reductions of states of the cup class to the first state of the complex: for every
    state of `rest` that free double crossings reach from that state inside `rest` and the
    cup class, the factorization `e_z = psi_k psi_k` through the state before it.  Returns
    `{state: (kind, terms, method)}` in the order of a chain, as `hm.write_reductions` takes
    it.  These states need no witness: a comparison with the Koszul complex at the first
    state is enough for them."""
    y0 = cert.states[0]
    inside = {y for y in rest if y in cup}
    reds, todo = {}, [y0] if y0 in inside else []
    seen = set(todo)
    for y in todo:                      # `todo` grows: breadth first
        for k in range(len(y) - 1):
            z = hm.cross_state(y, k)
            square = (('c', k), ('c', k))
            if z in inside and z not in seen and not ref.sub(
                    cert.A.normalize({(z, square): Fraction(1)}), {(z, ()): Fraction(1)}):
                seen.add(z)
                todo.append(z)
                reds[z] = ('E', [(1, square)], 'free double crossing')
    return reds


def solved_families(directory, fams):
    """`--states-only`: the indices of the families of the covering whose witnesses the files
    `families_NNN.json` of `directory` hold."""
    index = {json.dumps([list(x) for x in family_header(f)]): i
             for i, (_, f, _) in enumerate(fams)}
    solved = []
    for name in sorted(os.listdir(directory)):
        if re.fullmatch(r'families_\d{3}\.json', name):
            with open(os.path.join(directory, name)) as f:
                for w in json.load(f)['families']:
                    key = json.dumps([list(w['blocks']), list(w['strands'])])
                    if key not in index:
                        raise SystemExit('%s: a family that is not in the covering' % name)
                    solved.append(index[key])
    return solved


def write_case(path, directory, jobs=1, chunk=4, limit=0, states_only=False, keep=None,
               options=()):
    """`--json-dir`: the data folder of a case, from family witnesses.  A state that no solved
    family covers gets a witness of its own, or, in the cup class, a reduction to the first
    state of the complex (`cup_reductions`).  With `states_only` the families are not solved:
    the files `families_NNN.json` of the folder are kept, and the rest is written for them.
    For `keep` and `options` see `solve_families`.  The file `reductions.json` marks a complete
    folder: the one of an earlier run is removed before the solve, and the new one is written
    last."""
    t0 = time.time()
    cert, allst, cup, fams = family_case(path)
    source = os.path.basename(path)
    # first, so that a case without them fails before the long computation
    facs = hm.factorizations(cert)
    hm.check_factorizations(facs)
    solved = solved_families(directory, fams) if states_only else None
    mark = os.path.join(directory, 'reductions.json')
    if os.path.exists(mark):
        os.remove(mark)
    if states_only:
        print('%d of %d families in the files of %s' % (len(solved), len(fams), directory),
              flush=True)
    else:
        solved = solve_families(path, directory, fams, source, jobs, chunk, limit, keep,
                                options)
    covered = set()
    for i in solved:
        covered |= set(fams[i][1].states(allst))
    rest = [y for y in allst if y not in covered]
    reds = cup_reductions(cert, cup, rest)
    rest = [y for y in rest if y not in reds]
    print('%d of %d families solved: %d of %d states; of the other %d states (%d in the cup '
          'class), reductions for %d and witnesses at %d' % (
              len(solved), len(fams), len(covered), len(allst), len(rest) + len(reds),
              len([y for y in list(reds) + rest if y in cup]), len(reds), len(rest)),
          flush=True)
    work = [(path, y, False, False, cert.rational) for y in rest]
    results = []
    with closing(hm.run_tasks(hm._worker, work, jobs)) as found:
        for res in found:
            print('witness: %-55s %-10s %6.1fs' % (res['state'], res['kind'], res['seconds']),
                  flush=True)
            if res['kind'] == 'error':
                raise SystemExit('no witness at the state %s: use scripts/klrw_homotopy.py with '
                                 '--reduce for this case' % res['state'])
            results.append(res)
    chunks = [results[j:j + 15] for j in range(0, len(results), 15)]
    hm.write_data_folder(directory, source, chunks, facs, reds, 'boundaries')
    print('total %.1fs' % (time.time() - t0), flush=True)


def kept_family(name, fam):
    """`--keep-families`: whether the file `name` holds a witness of the family `fam`, from
    an earlier run."""
    if not os.path.exists(name):
        return False
    with open(name) as f:
        w = json.load(f)
    if [list(w['blocks']), list(w['strands'])] != [list(x) for x in family_header(fam)]:
        raise SystemExit('%s: the witness of another family' % name)
    return True


def solve_families(path, directory, fams, source, jobs, chunk, limit, keep=None, options=()):
    """Solve the families of the covering and write `families_NNN.json` for those that have a
    homotopy; returns their indices.  Files `families_NNN.json` of an earlier run with more
    files are removed.  The witness of each family is first written to a file of its own, since
    with more than one job each family is solved in a process of its own (`hm.run_tasks`).  With
    a folder `keep` these files are written there and stay, and a family whose file is there is
    not solved again: a run that was interrupted goes on from where it was.  `options` are the
    last arguments of `FamilySolver`."""
    import shutil
    import tempfile
    spill = keep or tempfile.mkdtemp(prefix='klrw_families_')
    try:
        os.makedirs(spill, exist_ok=True)
        files = [os.path.join(spill, 'family_%d.json' % i) for i in range(len(fams))]
        kept = [i for i, (_, fam, _) in enumerate(fams) if keep and kept_family(files[i], fam)]
        if kept:
            print('%d families kept from %s' % (len(kept), keep), flush=True)
        tasks = [(path, i, fam.blocks, files[i], limit, options)
                 for i, (_, fam, _) in enumerate(fams) if i not in kept]
        solved = list(kept)
        # a family is reported when it and those before it are solved
        with closing(hm.run_tasks(_family_worker, tasks, jobs)) as found:
            for rec in found:
                ok = 'failure' not in rec
                print('family %d: %-45s rows %5d  %s' % (
                    rec['index'], rec['family'], rec['rows'],
                    ('%7.1fs' % rec['seconds']) if ok else 'NO homotopy: %s' % rec['failure']),
                    flush=True)
                if ok:
                    solved.append(rec['index'])
        solved.sort()
        # the witnesses of the families are written before the single states are solved, so that
        # they are not lost if that step fails
        write_families(directory, source, [files[i] for i in solved], chunk)
    finally:
        if not keep:
            shutil.rmtree(spill, ignore_errors=True)
    return solved


def write_families(directory, source, files, chunk):
    """Write the witnesses of the files `files` (one family each) to `families_NNN.json`,
    `chunk` in a file, and remove such files of an earlier run with more files."""
    os.makedirs(directory, exist_ok=True)
    names = []
    for j in range(0, len(files), chunk):
        names.append('families_%03d.json' % len(names))
        with open(os.path.join(directory, names[-1]), 'w') as f:
            json.dump(dict(source=source, families=[ref.read_json(w) for w in files[j:j + chunk]]),
                      f, separators=(',', ':'))
            f.write('\n')
    lm.remove_stale(directory, r'families_\d{3,}\.json', set(names))


# ---------------------------------------------------------------------------------------------
# Lean modules that check the data (`--lean-prefix`)
# ---------------------------------------------------------------------------------------------

def lean_families_module(prefix, title, j, digest, cert=None, namespace=None, check=None):
    """The Lean module that reads `families_NNN.json` and checks its witnesses, with the
    command `klrw_families` of `KLRW/Certificate/Command.lean`.  For `cert`, `namespace` and
    `check` see `klrw_homotopy.lean_names`."""
    return hm.lean_witness_module(prefix, title, 'families', j, digest, """\
GENERATED FILE, do not edit: produced by `scripts/klrw_families.py`. The command
`klrw_families` (`KLRW/Certificate/Command.lean`) reads the family witnesses of the file
`{data}`, next to this file: one contracting homotopy for each family of states
(`KLRW/Certificate/Family.lean`). It lists the states of the families (`states`, `acyclic`) and
checks the witnesses in compiled code (`native_decide`): **the theorem `hasWitnessesAtStates`
of this file depends on an axiom that `native_decide` adds for it**, that is, on the
correctness of the Lean compiler.""", cert, namespace, check)


def witnesses_text(nstates, nfam, nsingle, nreduced):
    """The paragraph of `Resolution.lean` on the witnesses, from the numbers of all states, of
    the families, of the single states with a witness and of the reductions."""
    text = 'There are %d states.' % nstates
    if nfam:
        text += (' The modules `Families000`, ... check the family witnesses (number: %d), one '
                 'contracting homotopy for all states of a family '
                 '(`KLRW/Certificate/Family.lean`).' % nfam)
    if nsingle:
        text += (' The modules `States000`, ... check the witnesses at the single states '
                 '(number: %d): contracting homotopies, or comparisons with the Koszul complex.'
                 % nsingle)
    if nreduced:
        # true for the data of this script and of `klrw_homotopy.py --reduce`
        text += (' The file `reductions.json` gives, at the other states (number: %d), a '
                 'factorization of the identity through states that have a witness or come '
                 'earlier in the file (`KLRW/Certificate/StateReduction.lean`).' % nreduced)
    else:
        text += (' The file `reductions.json` is empty: every state is in a family or has a '
                 'witness.')
    return textwrap.fill(text, 97)


def lean_modules(prefix, title, nverts, cert, cert_module, namespace, check, state, counts,
                 file_digests, digests):
    """The Lean modules for a data folder: `FamiliesNNN.lean` and `StatesNNN.lean` for the hashes
    `file_digests` of the files of witnesses (`(kind, number) -> hash`), and `Resolution.lean`.
    `counts` are the numbers for `witnesses_text`."""
    where = (cert_module, namespace, check)
    module = dict(families=lean_families_module, states=hm.lean_states_module)
    texts = {'%s%03d.lean' % (kind.capitalize(), j): module[kind](prefix, title, j, digest, *where)
             for (kind, j), digest in file_digests.items()}
    nred = sum(1 for d in cert.states[0] if d[0] == 'r')
    texts['Resolution.lean'] = hm.lean_resolution_module(
        prefix, title, nverts, nred, cert.states[0], [name[:-5] for name in texts],
        witnesses_text(*counts), digests, ', from family witnesses', 'klrw_families.py', *where,
        state)
    return texts


def check_lean_modules(directory, *case):
    """Stop before the solve if the Lean modules for the data could not be written: the names of
    `--lean-prefix` and of the options after it are too long, or a file written by hand is in
    the way.  The modules are made up, with no data."""
    digest = lm.no_digest(None)
    lm.check_modules(directory, lean_modules(
        *case, (0, 1, 1, 1), {('families', 0): digest, ('states', 0): digest}, (digest, digest)))


def write_lean_modules(directory, *case):
    """`--lean-prefix`: write `FamiliesNNN.lean` and `StatesNNN.lean` for the data files of
    `directory`, and `Resolution.lean`, so that Lake checks the files in parallel.  `case` are
    the first arguments of `lean_modules`.  Nothing is written or removed if the data is not
    complete: a file is missing, or some state has no witness and no reduction."""
    cert = case[3]
    if not os.path.isdir(directory):
        raise SystemExit('no data folder %s' % directory)
    files, missing = {}, []
    for kind in ('families', 'states'):
        numbers = sorted(int(m.group(1)) for m in (
            re.fullmatch(kind + r'_(\d{3})\.json', name) for name in os.listdir(directory)) if m)
        files.update({(kind, j): '%s_%03d.json' % (kind, j) for j in numbers})
        missing += ['%s_%03d.json' % (kind, j)
                    for j in range(max(numbers, default=-1)) if j not in numbers]
    ends = ('factorizations.json', 'reductions.json')
    missing += [name for name in ends if not os.path.exists(os.path.join(directory, name))]
    if missing:
        raise SystemExit('missing data files in %s: %s' % (directory, ', '.join(missing)))
    allst = hm.all_states(cert.states[0])
    done, nfam, nsingle = set(), 0, 0
    for (kind, _), name in files.items():
        data = ref.read_json(os.path.join(directory, name))[kind]
        if kind == 'families':
            nfam += len(data)
            for w in data:
                done.update(stored_family(cert, w).states(allst))
        else:
            nsingle += len(data)
            done.update(from_strands(w['strands']) for w in data)
    reds = ref.read_json(os.path.join(directory, 'reductions.json'))['reductions']
    done.update(from_strands(r[0]) for r in reds)
    left = [y for y in allst if y not in done]
    if left:
        raise SystemExit('incomplete data in %s: %d of %d states have no witness and no '
                         'reduction, the first is %s'
                         % (directory, len(left), len(allst), state_name(left[0])))
    lm.write_modules(directory, lean_modules(
        *case, (len(allst), nfam, nsingle, len(reds)),
        {key: lm.file_digest(os.path.join(directory, name)) for key, name in files.items()},
        [lm.file_digest(os.path.join(directory, name)) for name in ends]), hm.STALE_MODULES)
    print('modules for %d files of family witnesses and of witnesses (%d families, %d states)'
          % (len(files), nfam, nsingle))


def build_parser():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('complex', nargs='?', help='the export of a complex')
    ap.add_argument('--full-slices', action='store_true',
                    help='solve on slices with all monomials in the dots among the unknowns, '
                         'not by the number of dots (slower; a cross-check)')
    ap.add_argument('--progress', type=int, default=0, metavar='N',
                    help='print a line to stderr every N generators of a solve')
    data = ap.add_argument_group('the data folder of a case (all with --json-dir)')
    data.add_argument('--json-dir', metavar='DIR', help='write the data folder of the case: '
                      'families_NNN.json, states_NNN.json, factorizations.json and '
                      'reductions.json')
    data.add_argument('--jobs', type=int, default=1, help='processes')
    data.add_argument('--chunk', type=int, default=4, help='families in a file')
    data.add_argument('--family-time-limit', type=int, default=0, metavar='SECONDS',
                      help='give up a family after this time, and compute witnesses at its '
                      'states instead (default: no limit)')
    data.add_argument('--keep-families', metavar='FOLDER', help='keep the witness of each solved '
                      'family in a file of this folder, and do not solve a family whose file is '
                      'there (to go on after an interrupted run)')
    data.add_argument('--lean-prefix', metavar='MODULE', help='also write there the Lean '
                      'modules that check the data, one for each file of witnesses and '
                      '`Resolution.lean`; MODULE is the module of the folder, e.g. '
                      'KLRW.Certificate.Sl5Omega2')
    data.add_argument('--lean-cert', metavar='MODULE', help='with --lean-prefix: the Lean '
                      'module of the certificate (`cert`, `check_cert`), if it is not the prefix')
    data.add_argument('--lean-namespace', metavar='NAME', help='with --lean-prefix: the '
                      'namespace of the declarations of the generated modules (default: the '
                      'prefix)')
    data.add_argument('--lean-check', metavar='NAME', help='with --lean-prefix: the proof of '
                      'the check of the certificate (default: `check_cert`, of the module of '
                      'the certificate)')
    data.add_argument('--lean-state', metavar='NAME', help='with --lean-prefix: a definition '
                      'of the first state in the module of the certificate (default: '
                      '`Resolution.lean` defines `cupState`)')
    data.add_argument('--states-only', action='store_true', help='keep the files '
                      'families_NNN.json of the folder, solve no family, and write the rest of '
                      'the folder for them')
    data.add_argument('--modules-only', action='store_true', help='with --lean-prefix: compute '
                      'nothing, write the Lean modules for the data that the folder already '
                      'holds')
    data.add_argument('--lean-title', help='the case, for the docstrings, e.g. "`sl₄`, `ω₂`"')
    data.add_argument('--lean-vertices', type=int, help='number of vertices of the Dynkin '
                      'diagram (default: the rank in the field `case` of the input, else '
                      'the largest colour)')
    cost = ap.add_argument_group('measurements (without --json-dir)')
    cost.add_argument('--list', action='store_true', help='list the families and solve none')
    cost.add_argument('--start', type=int, default=0, help='the first family to solve')
    cost.add_argument('--stop', type=int, default=None,
                      help='the number after the last family to solve (default: all)')
    cost.add_argument('--validate', type=int, default=2, metavar='K',
                      help='states of each family at which the homotopy is validated (default: '
                      '2; -1: all)')
    cost.add_argument('--present', type=int, default=0, metavar='K',
                      help='also compute the witnesses of scripts/klrw_homotopy.py at K states '
                      'of the files of --stored')
    cost.add_argument('--stored', default=None, metavar='GLOB',
                      help='files states_*.json of a stored case, for --present and --summary')
    cost.add_argument('--out', default=None, metavar='FILE.jsonl',
                      help='append the lines of JSON to this file')
    cost.add_argument('--certificate', default=None, metavar='FILE.json',
                      help='write the witnesses of the solved families for the Lean check')
    cost.add_argument('--summary', default=None, metavar='FILE.jsonl',
                      help='print tables from the lines of --out, and solve nothing')
    return ap


# options that only the forms with and without `--json-dir` use; `--progress` and
# `--full-slices` are for both
DATA_OPTIONS = ('jobs', 'chunk', 'family_time_limit', 'keep_families', 'states_only',
                'modules_only', 'lean_prefix', 'lean_cert', 'lean_namespace', 'lean_check',
                'lean_state', 'lean_title', 'lean_vertices')
COST_OPTIONS = ('list', 'start', 'stop', 'validate', 'present', 'stored', 'out', 'certificate',
                'summary')


def check_options(ap, args):
    """Stop if the options do not fit together or a number is out of range."""
    unused = [x for x in (COST_OPTIONS if args.json_dir else DATA_OPTIONS)
              if getattr(args, x) != ap.get_default(x)]
    if unused:
        ap.error('%s %s --json-dir' % (
            ', '.join('--' + x.replace('_', '-') for x in unused),
            'cannot be used with' if args.json_dir else 'can only be used with'))
    if not (args.complex or args.summary):
        ap.error('give the export of a complex, or --summary FILE.jsonl')
    if args.present and not args.stored:
        ap.error('--present needs --stored GLOB')
    lean = [x for x in DATA_OPTIONS if x.startswith('lean_') and getattr(args, x) is not None]
    if (args.modules_only or lean) and not args.lean_prefix:
        ap.error('--modules-only and the options --lean-... need --lean-prefix')
    if args.chunk < 1:
        ap.error('--chunk must be at least 1')
    if args.family_time_limit < 0:
        ap.error('--family-time-limit must not be negative')


def case_from_args(args):
    """`--json-dir`: write the data folder and, with `--lean-prefix`, the Lean modules."""
    if args.lean_prefix:
        cert = hm.Certificate(args.complex)
        nverts = args.lean_vertices or cert.num_vertices
        modules = (args.lean_prefix, args.lean_title or args.lean_prefix.split('.')[-1],
                   nverts, cert, args.lean_cert, args.lean_namespace, args.lean_check,
                   args.lean_state)
        check_lean_modules(args.json_dir, *modules)
    if not args.modules_only:
        write_case(args.complex, args.json_dir, args.jobs, args.chunk, args.family_time_limit,
                   args.states_only, args.keep_families, (args.full_slices, args.progress))
    if args.lean_prefix:
        write_lean_modules(args.json_dir, *modules)


def main():
    ap = build_parser()
    args = ap.parse_args()
    check_options(ap, args)
    if args.json_dir:
        case_from_args(args)
    elif args.summary:
        costs.summarize(args.summary, args.stored)
    else:
        costs.run_experiment(args, *family_case(args.complex))


if __name__ == '__main__':
    main()
