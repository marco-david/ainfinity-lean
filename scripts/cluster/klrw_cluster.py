#!/usr/bin/env python3
"""A cone of cubes as many jobs: the generation, the Lean case and its checks, for a cluster or for
one machine.  `scripts/cluster/README.md` explains the stages and how to start a run.

    python3 scripts/cluster/klrw_cluster.py plan scripts/cluster/d4_omega1.json --work DIR
    python3 scripts/cluster/klrw_cluster.py local --work DIR --jobs 2
    python3 scripts/cluster/klrw_cluster.py status --work DIR
    python3 scripts/cluster/klrw_cluster.py collect --work DIR

`plan` writes `DIR/manifest.jsonl`, one line of JSON for each job: its name, stage and wave (the
jobs of a wave do not wait for each other), its commands, inputs and outputs, the jobs that it
waits for, and estimates of its CPU time and memory.  `run JOB` runs one job, unless it is done.
`local` runs all jobs on this machine.  `slurm.sh` runs them as array jobs.

A job is *done* if its record `DIR/records/JOB.json` says that it succeeded with the commands of
the manifest, its outputs are the files that it left (same size and time), and the jobs that it
waits for are done and did not run again since.  So after an output is lost or changed, its job
and the jobs after it run again, and no others.  The record has the times, the exit code and the
peak memory of the run.

The commands of the manifest use the names `{root}` (the repository), `{work}` (the folder `DIR`),
`{gen}` (the generator, from the environment variable `KLRW_GEN`, by default built by Cargo in
`scripts/klrw_gen/target/`) and `{lake}` (from `KLRW_LAKE`, by default `lake`).

Nothing here is trusted: the theorems are what Lean accepts, and the job `axioms` prints what they
depend on.  Standard library only.
"""
import argparse
import concurrent.futures
import fcntl
import glob
import hashlib
import json
import math
import os
import platform
import re
import resource
import shlex
import subprocess
import sys
import time
import uuid
from collections import Counter, defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import klrw_check_archive as ka  # noqa: E402
import klrw_lean_module as lm  # noqa: E402
import klrw_weights as kw  # noqa: E402

LAKEFILE = 'lakefile.compiled.toml'
GENERATOR = os.path.join(ROOT, 'scripts', 'klrw_gen', 'target', 'release', 'klrw_gen')

# The library modules that a case in chunks needs, besides the `imports` of the case.
LIBRARY = ['KLRW.Certificate.ConeChunks', 'KLRW.Certificate.ExportChunks',
           'KLRW.Certificate.ConeSoundness']

# The keys of a case file and their default values; `None`: the key is needed.
CASE_KEYS = dict(
    type=None, rank=None, weight=None, state=None, name=None, label=None, structure=None,
    params=None, vertices=None, imports=None, package='KLRW.Certificate', ring='ℤ', lift=True,
    by_need=False, check=True, chunk_bits=None, rows=0, data_group=8, parts_per_module=8,
    threads=1, estimate={})

# The estimates of a case file and their default values: CPU seconds and megabytes.
ESTIMATE_KEYS = dict(
    # the tables of the blocks; all slices of the cube 1
    start_cpu=1, cube1_cpu=1,
    # the cost of the cube k is that of the cube 1 times (1 + the level of k) ^ growth
    growth=2,
    # the check of the rows of the cube 1 in Lean, and the start of a part (its summands)
    lean_cube1_cpu=10, lean_part_cpu=8, lean_data_cpu=5,
    # memory: a slice, the export of a cube, a Lean process
    attach_mb=500, chunks_mb=500, lean_mb=4000)


class ClusterError(Exception):
    """A mistake in the call, or a job that cannot run."""


# ---------------------------------------------------------------------------------------------
# The case
# ---------------------------------------------------------------------------------------------

class Case:
    """A case file with the numbers that the plan needs: `levels` has the homological degrees of
    the first summands of the cubes, in their order, and `strands` is the number of black strands,
    so every cube has `2 ^ strands` summands."""

    def __init__(self, path):
        with open(path, encoding='utf8') as f:
            data = json.load(f)
        unknown = set(data) - set(CASE_KEYS)
        missing = {k for k, v in CASE_KEYS.items() if v is None} - {'chunk_bits'} - set(data)
        if unknown or missing:
            raise ClusterError('%s: unknown keys %s, missing keys %s'
                               % (path, sorted(unknown), sorted(missing)))
        self.data = {**CASE_KEYS, **data}
        self.estimate = {**ESTIMATE_KEYS, **self.data['estimate']}
        if set(self.estimate) != set(ESTIMATE_KEYS):
            raise ClusterError('%s: unknown estimates %s'
                               % (path, sorted(set(self.estimate) - set(ESTIMATE_KEYS))))
        lm.check_name(self['name'])
        wt, _ = kw.cup_data(self['type'], self['rank'], self['weight'], self['state'].split())
        self.levels = sorted(wt.weights.values())
        self.strands = max(self.levels)
        if len(self.levels) > 100:
            raise ClusterError('more than 100 cubes')

    def __getitem__(self, key):
        return self.data[key]

    @property
    def module(self):
        return '%s.%s' % (self['package'], self['name'])

    @property
    def folder(self):
        """The folder of the case, relative to the root of the repository."""
        return self.module.replace('.', '/')

    def row_groups(self):
        """The numbers of rows of the labels of a cube, as in `scripts/klrw_cone_chunks.py`."""
        n, bits = self.strands, self['chunk_bits']
        if bits is None:
            return [math.comb(n, h) for h in range(n + 1)]
        return [2 ** bits] * 2 ** (n - bits) if bits < n else [2 ** n]

    def part_modules(self):
        """The names of the modules of the parts, with the cubes of their parts."""
        step = self['rows'] or 2 ** self.strands
        one = 1 + sum(math.ceil(size / step) for size in self.row_groups())
        count, group = one * len(self.levels), self['parts_per_module']
        number = ('%%0%dd' % max(3, len(str(count - 1)))).__mod__
        out = []
        for i in range(0, count, group):
            last = min(i + group, count) - 1
            name = 'Part' + number(i) + ('To' + number(last) if last > i else '')
            out.append((name, sorted({j // one for j in range(i, last + 1)}), last + 1 - i))
        return out


# ---------------------------------------------------------------------------------------------
# The plan
# ---------------------------------------------------------------------------------------------

class Plan:
    """The jobs of a case, in an order in which every job comes after those that it waits for."""

    def __init__(self, case):
        self.case, self.jobs, self.names = case, [], {}

    def add(self, name, stage, commands, inputs, outputs, after, cpu, mem, threads=1):
        waves = [self.names[x]['wave'] for x in after]
        job = dict(job=name, stage=stage, wave=max(waves, default=-1) + 1, commands=commands,
                   inputs=inputs, outputs=outputs, after=after, threads=threads,
                   cpu_s=round(cpu, 1), mem_mb=round(mem))
        self.jobs.append(job)
        self.names[name] = job

    def growth(self, k):
        """The estimated cost of the cube `k`, relative to that of the cube 1."""
        return ((1 + self.case.levels[k]) / 2) ** self.case.estimate['growth'] if k else 0

    def setup(self):
        lib = LIBRARY + [m for m in self.case['imports'].split(',') if m]
        self.add('setup', 'setup', [
            ['cargo', 'build', '--release', '--locked', '--manifest-path',
             '{root}/scripts/klrw_gen/Cargo.toml'],
            ['{lake}', '-f', LAKEFILE, 'build'] + targets(lib)], [],
            ['{gen}'], [], 1800, 6000)

    def generator(self, max_degree):
        """The jobs of the generator: the cubes, then the slices by their degree in the cone."""
        case, est, slices = self.case, self.case.estimate, '{work}/slices'
        self.add('start', 'start', [
            ['{gen}', 'slices', 'start', case['type'], str(case['rank']), str(case['weight']),
             case['state'], '--dir', slices] + (
                 ['--by-need'] if case['by_need'] else ['--lift'] * bool(case['lift']))],
            ['{gen}'], [slices + '/case.json', slices + '/cube_*.bin'], ['setup'],
            est['start_cpu'], 2000)
        n, top = case.strands, 2 * case.strands
        # the share of the degree h in the cost of a cube
        share = [math.comb(n, h) / 2 ** n for h in range(n + 1)]
        for degree in range(1, 1 + (top if max_degree is None else min(top, max_degree))):
            for k, level in enumerate(case.levels):
                h = degree - level
                if level == 0 or not 0 <= h <= n:
                    continue
                need = [(j, degree - 1 - low) for j, low in enumerate(case.levels[:k])
                        if 0 < low < level and 0 <= degree - 1 - low <= n]
                need += [(k, h - 1)] if h else []
                stem = '%s/slice_%02d_%02d' % (slices, k, h)
                self.add('attach-%02d-%02d' % (k, h), 'attach', [
                    ['{gen}', 'slices', 'attach', '--dir', slices, '--cube', str(k), '--degree',
                     str(h), '--jobs', str(case['threads'])] + ['--check'] * bool(case['check'])],
                    [slices + '/case.json'] + ['%s/slice_%02d_%02d.bin' % (slices, *x)
                                               for x in need],
                    [stem + '.bin', stem + '.json'],
                    ['attach-%02d-%02d' % x for x in need] or ['start'],
                    est['cube1_cpu'] * self.growth(k) * share[h], est['attach_mb'],
                    case['threads'])

    def chunks(self):
        """The jobs that write the chunks, their index and the modules of the case."""
        case, est, slices = self.case, self.case.estimate, '{work}/slices'
        folder, bits = '{root}/' + case.folder, case['chunk_bits']
        bits = ['--chunk-bits', str(bits)] if bits is not None else []
        for k, level in enumerate(case.levels):
            own = ['attach-%02d-%02d' % (k, h) for h in range(case.strands + 1)] if level else []
            self.add('chunks-%02d' % k, 'chunks', [
                ['{gen}', 'slices', 'chunks', '--dir', slices, '--cube', str(k), '--out', folder]
                + bits],
                [slices + '/case.json', '%s/slice_%02d_*.bin' % (slices, k)][:1 + bool(level)],
                ['%s/chunks_%02d.json' % (slices, k), '%s/block%02d_*.json' % (folder, k)],
                own or ['start'], est['start_cpu'] / 4 + est['cube1_cpu'] * self.growth(k) / 20,
                est['chunks_mb'])
        self.add('index', 'case', [
            ['{gen}', 'slices', 'index', '--dir', slices, '--out', folder] + bits],
            [slices + '/chunks_*.json'], [folder + '/index.json', folder + '/summands.json'],
            ['chunks-%02d' % k for k in range(len(case.levels))], est['start_cpu'], 2000)
        options = [('--case', case['name']), ('--package', case['package']),
                   ('--label', case['label']), ('--structure', case['structure']),
                   ('--params', case['params']), ('--vertices', case['vertices']),
                   ('--ring', case['ring']), ('--imports', case['imports']),
                   ('--rows', case['rows']), ('--data-group', case['data_group']),
                   ('--parts-per-module', case['parts_per_module'])]
        self.add('case', 'case', [
            ['python3', '{root}/scripts/klrw_cone_chunks.py', folder, '--block-setup']
            + [str(x) for option in options for x in option],
            ['python3', '{root}/scripts/cluster/klrw_cluster.py', 'modules', '--work', '{work}']],
            [folder + '/index.json', folder + '/block*.json'],
            [folder + '/*.lean', folder + '.lean'], ['index'], est['start_cpu'], 4000)

    def lean(self):
        """The Lean jobs, in an order that respects the imports of the modules."""
        case, est, folder = self.case, self.case.estimate, '{root}/' + self.case.folder
        built = '{root}/.lake/build-compiled/lib/lean/' + case.folder
        count = range(len(case.levels))

        def add(name, stage, modules, after, cpu, data=()):
            check = [['python3', '{root}/scripts/cluster/klrw_cluster.py', 'hashes', '--work',
                      '{work}', *data]] if data else []
            self.add(name, stage,
                     check + [['{lake}', '-f', LAKEFILE, 'build', '{modules:%s}' % m]
                              for m in modules],
                     ['%s/%s.lean' % (folder, m) if m else folder + '.lean' for m in modules],
                     ['%s/%s.olean' % (built, m) if m else built + '.olean' for m in modules],
                     after, cpu, est['lean_mb'])

        add('lean-setup', 'lean-setup', ['Setup', 'Setup[0-9]*', 'Parts'], ['case'],
            3 * est['lean_part_cpu'], ['Setup'])
        add('lean-summands', 'lean-summands', ['Summands'], ['lean-setup'],
            2 * est['lean_part_cpu'])
        for k in count:
            add('lean-data-%02d' % k, 'lean-data', ['Data%02d*' % k], ['case'],
                est['lean_data_cpu'], ['Data%02d*' % k])
        data = ['lean-data-%02d' % k for k in count]
        parts = case.part_modules()
        per_cube = Counter(k for _, cubes, _ in parts for k in cubes)
        for name, cubes, number in parts:
            # the rows of a cube are divided evenly among its modules, which they are not
            rows = sum(max(self.growth(k), 0.1) / per_cube[k] for k in cubes)
            # a part loads chunks of its cube and of the cubes before
            add('lean-' + name.lower().replace('to', '-to-'), 'lean-parts', [name],
                ['lean-setup'] + data[:max(cubes) + 1],
                est['lean_cube1_cpu'] * rows + est['lean_part_cpu'] * number)
        add('lean-comps', 'lean-final', ['Comps'], data, est['lean_part_cpu'])
        for k in count:
            add('lean-checks-%02d' % k, 'lean-final', ['Checks%02d' % k],
                ['lean-comps', 'lean-setup'] + [
                    'lean-' + name.lower().replace('to', '-to-')
                    for name, cubes, _ in parts if k in cubes], est['lean_part_cpu'])
        add('lean-case', 'lean-final', [''],
            ['lean-summands'] + ['lean-checks-%02d' % k for k in count], est['lean_part_cpu'])
        self.add('axioms', 'lean-final', [
            ['python3', '{root}/scripts/cluster/klrw_cluster.py', 'axioms', '--work', '{work}']],
            [built + '.olean'], ['{work}/axioms.txt'], ['lean-case'], est['lean_part_cpu'],
            est['lean_mb'])


def targets(modules):
    """The Lake targets of modules: the module, and the shared library with its compiled code.
    Lake would otherwise build the library in the first job that imports it, or in two at once."""
    return [t for m in modules for t in ('+' + m, '+%s:dynlib' % m)]


def plan(args):
    case = Case(args.case)
    out = Plan(case)
    out.setup()
    out.generator(args.max_degree)
    if args.max_degree is None:
        out.chunks()
        if not args.no_lean:
            out.lean()
    out.jobs.sort(key=lambda job: job['wave'])
    os.makedirs(os.path.join(args.work, 'records'), exist_ok=True)
    write_text(os.path.join(args.work, 'case.json'),
               json.dumps(case.data, ensure_ascii=False, indent=1) + '\n')
    write_text(os.path.join(args.work, 'manifest.jsonl'),
               ''.join(json.dumps(job, ensure_ascii=False) + '\n' for job in out.jobs))
    print('%d jobs in %d waves, estimated %.1f CPU-hours'
          % (len(out.jobs), 1 + max(job['wave'] for job in out.jobs),
             sum(job['cpu_s'] for job in out.jobs) / 3600))


# ---------------------------------------------------------------------------------------------
# Running the jobs
# ---------------------------------------------------------------------------------------------

def write_text(path, text):
    """Write a file under another name first, so that a file with its final name is complete."""
    tmp = '%s.%d.tmp' % (path, os.getpid())
    with open(tmp, 'w', encoding='utf8') as f:
        f.write(text)
    os.replace(tmp, path)


class Run:
    """The manifest of a folder `work`, and the records of its jobs."""

    def __init__(self, work):
        self.work = os.path.abspath(work)
        path = os.path.join(self.work, 'manifest.jsonl')
        if not os.path.exists(path):
            raise ClusterError('%s does not exist: run `plan` first' % path)
        with open(path, encoding='utf8') as f:
            self.jobs = {job['job']: job for job in map(json.loads, f)}
        self.case = Case(os.path.join(self.work, 'case.json'))
        self.states = {}

    def expand(self, text):
        """A word of a command or a file of the manifest, with the names in braces replaced."""
        return (text.replace('{root}', ROOT).replace('{work}', self.work)
                .replace('{gen}', os.environ.get('KLRW_GEN', GENERATOR)))

    def command(self, words):
        """The words of a command.  `{modules:PATTERN}` stands for the targets of the modules of
        the case whose names match the pattern, and for the empty pattern for the case itself."""
        out = []
        for word in words:
            pattern = re.fullmatch(r'\{modules:(.*)\}', word)
            if word == '{lake}':
                out += shlex.split(os.environ.get('KLRW_LAKE', 'lake'))
            elif pattern:
                modules = [self.case.module]
                if pattern[1]:
                    modules = ['%s.%s' % (self.case.module, m) for m in self.modules(pattern[1])]
                out += targets(modules)
            else:
                out.append(self.expand(word))
        return out

    def modules(self, pattern):
        """The names of the modules in the folder of the case that match a pattern."""
        paths = glob.glob(os.path.join(ROOT, self.case.folder, pattern + '.lean'))
        if not paths:
            raise ClusterError('the case has no module %s' % pattern)
        return sorted(os.path.basename(p)[:-len('.lean')] for p in paths)

    def path(self, name, kind):
        return os.path.join(self.work, 'records', '%s.%s' % (name, kind))

    def record(self, name):
        """The record of the last run of a job that ended, or `None`."""
        try:
            with open(self.path(name, 'json'), encoding='utf8') as f:
                return json.load(f)
        except FileNotFoundError:
            return None

    def files(self, patterns):
        """The files that match the patterns, each with its size and time."""
        out = {}
        for pattern in patterns:
            paths = glob.glob(self.expand(pattern))
            if not paths:
                raise ClusterError('there is no file %s' % self.expand(pattern))
            for path in paths:
                stat = os.stat(path)
                out[path] = [stat.st_size, stat.st_mtime_ns]
        return out

    def state(self, name):
        """The state of a job, `done`, `failed`, `ready` or `waiting`, and the reason."""
        if name not in self.states:
            self.states[name] = self.find_state(self.jobs[name])
        return self.states[name]

    def find_state(self, job):
        for other in job['after']:
            if self.state(other)[0] != 'done':
                return 'waiting', 'waits for %s' % other
        record = self.record(job['job'])
        if record is None:
            return 'ready', 'never ended'
        if record['commands'] != job['commands']:
            return 'ready', 'the manifest has changed'
        if record['after'] != {x: self.record(x)['run'] for x in job['after']}:
            return 'ready', 'a job before it has run again'
        if record['status'] != 'done':
            return 'failed', record['reason']
        try:
            same = self.files(job['outputs']) == record['outputs']
        except ClusterError as error:
            return 'ready', str(error)
        return ('done', '') if same else ('ready', 'an output has changed')

    def run(self, name, force=False):
        """Run a job unless it is done; the result says whether it is done now."""
        if name not in self.jobs:
            raise ClusterError('there is no job %s' % name)
        with open(self.path(name, 'lock'), 'w', encoding='utf8') as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                raise ClusterError('the job %s is running' % name) from None
            self.states = {}
            state, reason = self.state(name)
            if state == 'done' and not force:
                print('%s: done before' % name)
                return True
            if state == 'waiting':
                raise ClusterError('%s %s' % (name, reason))
            return self.execute(self.jobs[name])

    def execute(self, job):
        """Run the commands of a job, with their output in `records/JOB.log`, and write its
        record.  The record of an earlier run is removed first."""
        name, start = job['job'], time.time()
        if os.path.exists(self.path(name, 'json')):
            os.remove(self.path(name, 'json'))
        record = dict(job=name, stage=job['stage'], run=uuid.uuid4().hex, status='failed',
                      reason='', commands=job['commands'], threads=job['threads'],
                      after={x: self.record(x)['run'] for x in job['after']},
                      host=platform.node(), started=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
        code, before = 0, usage()
        try:
            self.files(job['inputs'])
            with open(self.path(name, 'log'), 'w', encoding='utf8') as log:
                for line in job['commands']:
                    words = self.command(line)
                    print('$ ' + shlex.join(words), file=log, flush=True)
                    code = subprocess.run(words, cwd=ROOT, stdin=subprocess.DEVNULL, stdout=log,
                                          stderr=subprocess.STDOUT,
                                          preexec_fn=guard(line[0] == '{gen}')).returncode
                    if code:
                        raise ClusterError('exit code %d, see %s' % (code, log.name))
            record.update(outputs=self.files(job['outputs']), status='done')
        except (ClusterError, OSError) as error:
            record['reason'] = str(error)
        after = usage()
        record.update(exit_code=code, wall_s=round(time.time() - start, 2),
                      cpu_s=round(after[0] - before[0], 2), peak_mb=round(after[1]))
        write_text(self.path(name, 'json'), json.dumps(record, ensure_ascii=False) + '\n')
        self.states = {}
        print('%s: %s, %.1f s, %.1f s of CPU, %d MB%s' % (
            name, record['status'], record['wall_s'], record['cpu_s'], record['peak_mb'],
            ' (%s)' % record['reason'] if record['reason'] else ''), flush=True)
        return record['status'] == 'done'


def guard(generator):
    """What a command does before it starts: if the memory of the machine runs out, the system
    should stop the command and not another program, and the generator gets the limit of
    `KLRW_GEN_MEMORY` megabytes, if this variable is set.  (Lean reserves far more addresses than
    it uses, so such a limit does not suit it.)"""
    limit = int(os.environ.get('KLRW_GEN_MEMORY', 0)) << 20 if generator else 0

    def start():
        try:
            with open('/proc/self/oom_score_adj', 'w', encoding='ascii') as f:
                f.write('1000')
        except OSError:
            pass
        if limit:
            resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    return start


def usage():
    """The CPU time of the processes that ended so far, and the largest peak of their memory."""
    use = resource.getrusage(resource.RUSAGE_CHILDREN)
    return use.ru_utime + use.ru_stime, use.ru_maxrss / 1024


def run(args):
    the_run = Run(args.work)
    name = args.job
    if args.wave is not None:
        jobs = [j['job'] for j in the_run.jobs.values() if j['wave'] == args.wave]
        if not 0 <= args.index < len(jobs):
            raise ClusterError('the wave %d has %d jobs' % (args.wave, len(jobs)))
        name = jobs[args.index]
    if name is None:
        raise ClusterError('the name of a job is needed, or --wave and --index')
    return the_run.run(name, args.force)


def local(args):
    """Run all jobs on this machine, `--jobs` at a time, each in a process of its own.  After a
    failure no new job starts."""
    the_run = Run(args.work)
    todo = [name for name in the_run.jobs if the_run.state(name)[0] != 'done']
    if args.until:
        needed, stack = set(), [args.until]
        while stack:
            name = stack.pop()
            if name not in the_run.jobs:
                raise ClusterError('there is no job %s' % name)
            if name not in needed:
                needed.add(name)
                stack += the_run.jobs[name]['after']
        todo = [name for name in todo if name in needed]
    print('%d jobs to run' % len(todo), flush=True)
    done = set(the_run.jobs) - set(todo)
    failed, running = [], {}
    command = [sys.executable, os.path.abspath(__file__), 'run', '--work', the_run.work]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        while running or (todo and not failed):
            ready = [] if failed else [
                x for x in todo if done.issuperset(the_run.jobs[x]['after'])]
            for name in ready[:args.jobs - len(running)]:
                todo.remove(name)
                running[pool.submit(subprocess.run, command + [name])] = name
            ended, _ = concurrent.futures.wait(
                running, return_when=concurrent.futures.FIRST_COMPLETED)
            for future in ended:
                name = running.pop(future)
                (done.add if future.result().returncode == 0 else failed.append)(name)
    if failed:
        print('failed: %s; %d jobs did not start' % (', '.join(failed), len(todo)))
    return not failed


# ---------------------------------------------------------------------------------------------
# Reports
# ---------------------------------------------------------------------------------------------

def status(args):
    the_run = Run(args.work)
    states = {name: the_run.state(name) for name in the_run.jobs}
    count = Counter(state for state, _ in states.values())
    print(', '.join('%s: %d' % (x, count[x]) for x in ('done', 'failed', 'ready', 'waiting')))
    stages = defaultdict(Counter)
    for name, (state, _) in states.items():
        stages[the_run.jobs[name]['stage']][state] += 1
    for stage, some in stages.items():
        print('  %-14s %s' % (stage, ', '.join('%s %d' % x for x in sorted(some.items()))))
    for name, (state, reason) in states.items():
        if state == 'failed' or args.all or (state == 'ready' and args.ready):
            print('%s: %s%s' % (name, state, ' (%s)' % reason if reason else ''))


def waves(args):
    """For the script of a scheduler: a line for each wave, with its number, the number of its
    jobs, the threads and the megabytes of a job, and the largest estimate of the CPU time."""
    table = defaultdict(list)
    for job in Run(args.work).jobs.values():
        table[job['wave']].append(job)
    for wave, jobs in sorted(table.items()):
        print(wave, len(jobs), *(max(j[x] for j in jobs) for x in ('threads', 'mem_mb')),
              math.ceil(max(j['cpu_s'] / j['threads'] for j in jobs)))


def slice_stats(work):
    """The statistics that the generator wrote for the slices in `work`."""
    out = []
    for path in sorted(glob.glob(os.path.join(work, 'slices', 'slice_*.json'))):
        with open(path, encoding='utf8') as f:
            out.append(json.load(f))
    return out


def stats(args):
    """How the cone grows from cube to cube, from the statistics of the slices that are there."""
    case, by_cube = Run(args.work).case, defaultdict(lambda: defaultdict(float))
    slices = slice_stats(args.work)
    base = {x['degree']: x for x in slices if x['cube'] == 1}
    for x in slices:
        row = by_cube[x['cube']]
        row['slices'] += 1
        row['components'] += sum(y['components'] for y in x['between'])
        row['terms'] += sum(y['terms'] for y in x['between'])
        row['products'] += x['products']
        row['seconds'] += x['seconds'] * x['threads']
        row['largest'] = max(row['largest'], x['largest'])
        if x['degree'] in base:
            for key in ('seconds', 'products'):
                row['base ' + key] += base[x['degree']][key]
    print('cube level slices   components        terms      products  CPU s    | times the cube 1 '
          'in the same degrees: CPU, products')
    for k, row in sorted(by_cube.items()):
        ratio = [row[x] / row['base ' + x] if row['base ' + x] else math.nan
                 for x in ('seconds', 'products')]
        print('%4d %5d %3d/%-3d %11d %12d %13d %9.1f  | %7.2f %7.2f' % (
            k, case.levels[k], row['slices'], case.strands + 1, row['components'], row['terms'],
            row['products'], row['seconds'], *ratio))
    total = {x: sum(row[x] for row in by_cube.values())
             for x in ('components', 'terms', 'products', 'seconds')}
    print('all: %d components and %d terms between the cubes, %d products for d ; d = 0, %.1f s '
          'of CPU' % (total['components'], total['terms'], total['products'], total['seconds']))


def modules(args):
    """Test that the case has the modules of the parts that the manifest expects."""
    the_run = Run(args.work)
    expected = [name for name, _, _ in the_run.case.part_modules()]
    found = [m for m in the_run.modules('Part*') if m != 'Parts']
    if found != expected:
        raise ClusterError('the case has %d modules of parts, not the %d of the plan'
                           % (len(found), len(expected)))
    print('%d modules of parts, as planned' % len(found))


def hashes(args):
    """Test that the data files that modules of the case read have the hashes that the modules
    record.  Lake does not track these files, and would not see a change."""
    the_run, count = Run(args.work), 0
    folder = os.path.join(ROOT, the_run.case.folder)
    for name in the_run.modules(args.pattern):
        with open(os.path.join(folder, name + '.lean'), encoding='utf8') as f:
            text = f.read()
        files = re.findall(r'include_str "([^"/]+)"', text)
        recorded = re.findall(r'^`([0-9a-f]{64})`$', text, re.MULTILINE)
        if len(files) != len(recorded) or not files:
            raise ClusterError('%s: %d files and %d hashes' % (name, len(files), len(recorded)))
        for file, value in zip(files, recorded):
            if digest(os.path.join(folder, file)) != value:
                raise ClusterError('%s does not have the hash that %s.lean records' % (file, name))
            count += 1
    print('%d files have their hashes' % count)


def digest(path):
    """The SHA-256 hash of a file that need not fit into memory."""
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def axioms(args):
    """Ask Lean for the axioms of the theorems of the case, and test them as
    `scripts/klrw_check_archive.py` does."""
    the_run = Run(args.work)
    # the Lake command of this run in place of that of `klrw_check_archive.py`
    ka.lake = lambda lakefile: shlex.split(os.environ.get('KLRW_LAKE', 'lake')) + ['-f', lakefile]
    try:
        found, main_name = ka.axioms(the_run.case.module, the_run.case['name'], LAKEFILE)
    except ka.CheckError as error:
        raise ClusterError(str(error)) from None
    if main_name != 'resolution':
        raise ClusterError('the case has no `resolution`')
    lines = []
    for theorem, used in sorted(found.items()):
        lines.append('%s: %d axioms' % (theorem, len(used)))
        lines += ['  ' + axiom for axiom in sorted(used)]
    write_text(os.path.join(the_run.work, 'axioms.txt'), '\n'.join(lines) + '\n')
    print('\n'.join(line for line in lines if not line.startswith(' ')))


def collect(args):
    """Refuse unless every job is done; then write `summary.json` and print a summary."""
    the_run = Run(args.work)
    bad = [name for name in the_run.jobs if the_run.state(name)[0] != 'done']
    if bad:
        raise ClusterError('%d of %d jobs are not done, the first is %s (%s)' % (
            len(bad), len(the_run.jobs), bad[0], ', '.join(the_run.state(bad[0]))))
    records = [the_run.record(name) for name in the_run.jobs]
    stages = {}
    for r in records:
        row = stages.setdefault(r['stage'], dict(jobs=0, cpu_s=0, longest_s=0, peak_mb=0, bytes=0))
        row['jobs'] += 1
        row['cpu_s'] = round(row['cpu_s'] + r['cpu_s'], 1)
        row['longest_s'] = max(row['longest_s'], r['wall_s'])
        row['peak_mb'] = max(row['peak_mb'], r['peak_mb'])
        row['bytes'] += sum(size for size, _ in r['outputs'].values())
    slices = slice_stats(the_run.work)
    cone = dict(components_between=sum(y['components'] for x in slices for y in x['between']),
                terms_between=sum(y['terms'] for x in slices for y in x['between']),
                products=sum(x['products'] for x in slices),
                coefficient=max((x['coefficient'] for x in slices), default=0),
                checked=all(x['checked'] for x in slices))
    summary = dict(case=the_run.case.data, stages=stages, cone=cone,
                   cpu_s=round(sum(r['cpu_s'] for r in records), 1))
    print('%-14s %5s %10s %10s %9s %9s' % ('stage', 'jobs', 'CPU s', 'longest s', 'peak MB',
                                           'MB'))
    for stage, row in stages.items():
        print('%-14s %5d %10.1f %10.1f %9d %9.1f' % (
            stage, row['jobs'], row['cpu_s'], row['longest_s'], row['peak_mb'],
            row['bytes'] / 1e6))
    print('all: %.2f CPU-hours' % (summary['cpu_s'] / 3600))
    if 'axioms' in the_run.jobs:
        summary['archive'] = archive(the_run)
    write_text(os.path.join(the_run.work, 'summary.json'),
               json.dumps(summary, ensure_ascii=False, indent=1) + '\n')


def archive(the_run):
    """What an archive of the case in `data/` would hold, for `scripts/klrw_check_archive.py`: the
    module of the case, and its folder with the Lean modules and the data files."""
    name, top = the_run.case['name'], os.path.join(ROOT, the_run.case.folder)
    files = [top + '.lean'] + sorted(
        p for p in glob.glob(top + '/*') if os.path.basename(p) != 'index.json')
    size = sum(map(os.path.getsize, files))
    base = os.path.dirname(top)
    print('An archive of the case would hold %s.lean and %s/ without index.json: %d files, '
          '%.1f MB before compression.' % (name, name, len(files), size / 1e6))
    print('To write it (its folder and its name are a choice; nothing was written to data/):\n'
          '  tar -C %s --exclude=%s/index.json -cJf %s %s.lean %s' % (
              shlex.quote(base), name,
              shlex.quote(os.path.join(the_run.work, name + '.tar.xz')), name, name))
    return dict(files=len(files), bytes=size)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    sub = parser.add_subparsers(dest='command', required=True)

    def command(name, function, text):
        p = sub.add_parser(name, help=text)
        p.set_defaults(function=function)
        p.add_argument('--work', required=True, metavar='DIR',
                       help='the folder of the run, on a file system that all nodes share')
        return p

    p = command('plan', plan, 'write the manifest of a case')
    p.add_argument('case', help='the case file, such as scripts/cluster/d4_omega1.json')
    p.add_argument('--max-degree', type=int, metavar='D',
                   help='only the generator, up to the degree D of the cone')
    p.add_argument('--no-lean', action='store_true', help='stop after the modules are written')
    p = command('run', run, 'run one job, unless it is done')
    p.add_argument('job', nargs='?', help='the name of the job')
    p.add_argument('--wave', type=int, help='with --index: the job with this number in the wave')
    p.add_argument('--index', type=int, default=0, help='see --wave')
    p.add_argument('--force', action='store_true', help='run the job although it is done')
    p = command('local', local, 'run all jobs on this machine')
    p.add_argument('--jobs', type=int, default=1, help='the number of jobs at a time')
    p.add_argument('--until', metavar='JOB', help='only this job and those that it waits for')
    p = command('status', status, 'the numbers of jobs that are done, failed, ready and waiting')
    p.add_argument('--all', action='store_true', help='list all jobs')
    p.add_argument('--ready', action='store_true', help='list the jobs that are ready')
    command('waves', waves, 'the waves, for the script of a scheduler')
    command('stats', stats, 'the growth of the cone, from the slices computed so far')
    command('collect', collect, 'the summary of a complete run')
    # steps of jobs
    command('modules', modules, 'test the names of the modules of the parts')
    p = command('hashes', hashes, 'test the data files of modules')
    p.add_argument('pattern', help='the names of the modules')
    command('axioms', axioms, 'the axioms of the theorems of the case')
    args = parser.parse_args()
    try:
        return 1 if args.function(args) is False else 0
    except (ClusterError, kw.BraneError) as error:
        print('klrw_cluster: %s' % error, file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(main())
