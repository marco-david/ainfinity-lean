#!/usr/bin/env python3
"""Measure `klrw_gen` on a fixed list of cones and slices, and print one table.

    python3 scripts/klrw_gen/benchmark.py WORK [--method lift|by-need] [--memory MB] [--large]
                                          [--small] [--gen PROGRAM]

The complete cones of sl3 w1, sl4 w2, D4 w1 and sl5 w2 come first, then slices of the cone of E6 w1
(its first three cubes; `--small` leaves them out): `(1, 0)` to `(1, 5)` and `(2, 0)` to `(2, 3)`,
with `--large` also `(2, 4)`.  A slice `(k, h)` has the components from the summands of degree `h`
of the cube `k` to the cubes before.  WORK is a folder for the slices, WORK/METHOD; its cubes are
computed once (some minutes), the slices each time.  The generator has one thread, and `--memory`
limits its addresses.  Nothing is written but the files of the slices.

The times are in seconds: all, and those of the parts `divide` (the search for unknowns by
division), `search` (the search for the words near those that are left, with `--by-need`),
`columns` (the products that give the columns), `solve`, `shorten` (the size reduction of
`--by-need`; that of `--lift` belongs to `solve`) and `later` (the products for the later targets).
`other` is the rest: the right sides, the rows of the systems, the files.  `peak` is the most
resident memory in megabytes, with the cubes and the slices that are read.  `largest` is the most
unknowns of one system when it was solved; the generator's own `largest system` also counts the
unknowns that it adds after that for the size reduction.  The complete cones have no number of
terms: the generator does not print it for them.

The numbers come from the lines that the generator prints with `KLRW_TRACE`; set this variable to a
number N to see a line for each system with at least N unknowns, too.
"""
import argparse
import os
import re
import resource
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

CONES = [
    ('sl3 w1', 'A 2 1', 'W1 V1 V2 W2'),
    ('sl4 w2', 'A 3 2', 'W2 V2 V1 V3 V2 W2'),
    ('D4 w1', 'D 4 1', 'W1 V1 V2 V4 V3 V2 V1 W1'),
    ('sl5 w2', 'A 4 2', 'W2 V2 V1 V3 V2 V4 V3 W3'),
]
E6 = ('E 6 6', 'W6 V6 V5 V4 V2 V3 V1 V4 V3 V5 V4 V2 V6 V5 V4 V3 V1 W1')
SLICES = [(1, h) for h in range(6)] + [(2, h) for h in range(4)]
PARTS = ['divide', 'search', 'columns', 'solve', 'shorten', 'later']
FORMAT = '{:12} {:>9} {:>10}' + ' {:>8}' * (len(PARTS) + 2) + ' {:>8} {:>6}'


def run(args, command):
    """The output of the generator, and the values of its lines `TRACE slice`."""
    limit = args.memory << 20
    trace = os.environ.get('KLRW_TRACE', '')
    env = dict(os.environ, KLRW_TRACE=trace if trace.isdigit() else '1000000000')
    done = subprocess.run(
        [args.gen] + command, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (limit, limit)))
    lines = done.stderr.splitlines()
    slices = [dict(re.findall(r'(\w+)=(\S+)', x)) for x in lines if x.startswith('TRACE slice')]
    for line in lines:
        if not line.startswith('TRACE slice'):
            print(line, file=sys.stderr)
    if done.returncode:
        sys.exit('klrw_gen %s: exit code %s' % (' '.join(command), done.returncode))
    return done.stdout, slices


def row(name, components, terms, slices):
    """A line of the table: sums of the times, and the largest of the other numbers."""
    times = [sum(float(s[p]) for s in slices) for p in ['seconds'] + PARTS]
    times.append(max(0.0, times[0] - sum(times[1:])))
    most = [max(int(s[p]) for s in slices) for p in ('largest', 'peak_mb')]
    shown = ['%.2f' % t for t in times]
    print(FORMAT.format(name, components, terms, *shown, *most), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('work')
    parser.add_argument('--method', choices=['lift', 'by-need'], default='by-need')
    parser.add_argument('--memory', type=int, default=6144)
    parser.add_argument('--large', action='store_true')
    parser.add_argument('--small', action='store_true')
    parser.add_argument('--gen', default=os.path.join(HERE, 'target', 'release', 'klrw_gen'))
    args = parser.parse_args()
    print(FORMAT.format('case', 'comps', 'terms', 'seconds', *PARTS, 'other', 'largest', 'peak'))
    for name, case, state in CONES:
        # the check of `d ∘ d = 0` is a part of the run, not of the times
        out, slices = run(args, ['cone', *case.split(), state, '--' + args.method])
        row(name, re.search(r'(\d+) of them between', out)[1], '', slices)
    if args.small:
        return
    folder = os.path.join(args.work, args.method)
    if not os.path.exists(folder + '/case.json'):
        run(args, ['slices', 'start', *E6[0].split(), E6[1], '--dir', folder, '--max-level', '2',
                   '--' + args.method])
    for k, h in SLICES + [(2, 4)] * args.large:
        out, slices = run(
            args, ['slices', 'attach', '--dir', folder, '--cube', str(k), '--degree', str(h)])
        found = re.search(r'(\d+) components to the cubes before, (\d+) terms', out)
        row('E6 (%d, %d)' % (k, h), *found.groups(), slices)


if __name__ == '__main__':
    main()
