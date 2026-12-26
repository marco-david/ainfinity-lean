#!/usr/bin/env python3
"""Check an archived case of `data/` again with the Lean code as it is now.

An archive `data/NAME.tar.xz` holds the folder `Case/` of a case, with its data and the Lean
modules that check it, and for some cases the case file `Case.lean` (the other archives have
a module `Case/Resolution.lean` that imports a case file of the repository). This script

1. unpacks the archive into `KLRW/Certificate/` (it refuses to overwrite a file that differs),
2. builds the case, `KLRW.Certificate.Case.Resolution` if the folder has that module and
   `KLRW.Certificate.Case` otherwise, with the compiled Lake file `lakefile.compiled.toml`,
3. asks Lean for the axioms of the main theorems of the case (`THEOREMS` for a resolution,
   `PRESENTATION` for a case of `klrw_presentation`, `CUBE` for a cube or a cone of cubes),
   which must all be there, and accepts `propext`, `Classical.choice`, `Quot.sound` and the
   axioms that `native_decide` adds for certificate checks, that is for declarations of the
   namespace `KLRW.Certificate`,
4. removes the files that it unpacked (unless `--keep`).

It exits with status 0 if every archive passes. The script proves nothing: it starts the build
and reads its result. Lake reuses modules that are already built and does not see a change of the
data alone; delete `.lake/build-compiled/` for a check from scratch.

    python3 scripts/klrw_check_archive.py data/sl8_omega1_families.tar.xz
    python3 scripts/klrw_check_archive.py --list data/*.tar.xz

See `data/README.md` for the archives, their sizes and the times of their checks.
"""
import argparse
import filecmp
import lzma
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT = os.path.join(ROOT, 'KLRW', 'Certificate')
STANDARD_AXIOMS = ('propext', 'Classical.choice', 'Quot.sound')
THEOREMS = ('exists_projectiveResolution', 'exists_projectiveResolution_baseChange')
PRESENTATION = ('cokernelEquiv', 'exists_sub_mem_span_violatedIdem',
                'mem_span_violatedIdem_of_forall_ne')
CUBE = ('resolution', 'resolution_complex')
NAME = re.compile(r'^[A-Z][A-Za-z0-9]*$')
PRIVATE = re.compile(r'^_private\.[A-Za-z0-9_.]+?\.0\.')


class CheckError(Exception):
    """An archive that cannot be checked, or that fails its check."""


def case_of(members):
    """The name of the case of an archive, from the names of its members."""
    tops = {m.name.split('/')[0] for m in members}
    folders = {t for t in tops if not t.endswith('.lean')}
    files = {t[:-len('.lean')] for t in tops if t.endswith('.lean')}
    if len(folders) != 1 or not files <= folders:
        raise CheckError(f'expected one folder Case/ and at most Case.lean, found {sorted(tops)}')
    case = folders.pop()
    if not NAME.match(case):
        raise CheckError(f'unexpected name of the case: {case!r}')
    for m in members:
        parts = m.name.split('/')
        if m.name.startswith('/') or '..' in parts or not (m.isfile() or m.isdir()):
            raise CheckError(f'unexpected member of the archive: {m.name!r}')
    return case


def read_archive(path):
    """The case of the archive at `path`, whether it has a module `Resolution`, its files."""
    with tarfile.open(path, 'r:xz') as tar:
        members = tar.getmembers()
    case = case_of(members)
    names = sorted(m.name for m in members if m.isfile())
    return case, f'{case}/Resolution.lean' in names, names


def unpack(path, names, created):
    """Unpack the archive at `path` into `KLRW/Certificate`; append the new files to `created`."""
    with tempfile.TemporaryDirectory() as tmp:
        with tarfile.open(path, 'r:xz') as tar:
            tar.extractall(tmp, filter='data')
        new = []
        for name in names:
            src, dst = os.path.join(tmp, name), os.path.join(CERT, name)
            if not os.path.exists(dst):
                new.append((src, dst))
            elif not filecmp.cmp(src, dst, shallow=False):
                raise CheckError(f'{dst} exists and differs from the archive')
        for src, dst in new:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            created.append(dst)
            shutil.move(src, dst)


def remove(created, case):
    """Remove the unpacked files, and the folder of the case if it is empty then."""
    for path in created:
        if os.path.exists(path):
            os.remove(path)
    folder = os.path.join(CERT, case)
    if os.path.isdir(folder) and not os.listdir(folder):
        os.rmdir(folder)


def lake(lakefile):
    """The Lake command, with the Lake file of the compiled build unless it is empty."""
    return ['lake'] + (['-f', lakefile] if lakefile else [])


def build(module, lakefile):
    """Build `module`; the output of Lake goes to the terminal."""
    result = subprocess.run(lake(lakefile) + ['build', module], cwd=ROOT)
    if result.returncode != 0:
        raise CheckError(f'the build of {module} failed')


AXIOM_FILE = '''import {module}
open Lean Elab Command in
run_cmd do
  for n in [{names}] do
    if (← getEnv).contains n then
      let axioms ← Lean.collectAxioms n
      IO.println s!"AXIOMS {{n}} {{String.intercalate " " (axioms.toList.map toString)}}"
    else
      IO.println s!"MISSING {{n}}"
'''


def allowed(axiom):
    """Whether `axiom` is a standard axiom or a `native_decide` certificate check.

    The check of a case is a declaration of the namespace `KLRW.Certificate` (of the case
    itself, or of the case file of the repository that its modules import). The axiom of a
    private check is printed as `_private.<module>.0.<name>`."""
    if axiom in STANDARD_AXIOMS:
        return True
    name = PRIVATE.sub('', axiom)
    return name.startswith('KLRW.Certificate.') and '._native.native_decide.' in name


def axioms(module, case, lakefile):
    """The axioms of the theorems of the case, checked.

    Returns `{theorem: [axioms]}` and the name of the main theorem of the case: the first of
    `THEOREMS`, or the first of `PRESENTATION` for a case that has no resolution, or the first
    of `CUBE` for a cube or a cone of cubes. The other theorems of this group must exist too."""
    names = ', '.join(f'`KLRW.Certificate.{case}.{t}' for t in THEOREMS + PRESENTATION + CUBE)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, 'Axioms.lean')
        with open(path, 'w', encoding='utf8') as file:
            file.write(AXIOM_FILE.format(module=module, names=names))
        command = lake(lakefile) + ['env', 'lean', '-DmaxSynthPendingDepth=3', path]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    if result.returncode != 0:
        raise CheckError(f'the axioms could not be read:\n{result.stdout}{result.stderr}')
    found = {}
    for line in result.stdout.splitlines():
        words = line.split()
        if words[:1] == ['AXIOMS']:
            found[words[1].split('.')[-1]] = words[2:]
    group = next((g for g in (THEOREMS, PRESENTATION, CUBE) if g[0] in found), None)
    if group is None:
        raise CheckError(f'{case}.{THEOREMS[0]}, {case}.{PRESENTATION[0]} and {case}.{CUBE[0]} '
                         f'are missing:\n{result.stdout}')
    missing = [t for t in group if t not in found]
    if missing:
        raise CheckError(f'{case}: the theorems {missing} are missing')
    for theorem, used in found.items():
        bad = [a for a in used if not allowed(a)]
        if bad:
            raise CheckError(f'{case}.{theorem} depends on {bad}')
    return found, group[0]


def check(path, args):
    """Check the archive at `path`; returns a line for the summary."""
    case, has_resolution, names = read_archive(path)
    module = f'KLRW.Certificate.{case}' + ('.Resolution' if has_resolution else '')
    if args.list:
        return f'{os.path.basename(path)}: {len(names)} files, builds {module}'
    start = time.time()
    created = []
    try:
        unpack(path, names, created)
        if not has_resolution and not os.path.exists(os.path.join(CERT, case + '.lean')):
            raise CheckError(f'KLRW/Certificate/{case}.lean is neither in the archive nor here')
        build(module, args.lakefile)
        found, main = axioms(module, case, args.lakefile)
    finally:
        if not args.keep:
            remove(created, case)
    native = sum(1 for a in found[main] if a not in STANDARD_AXIOMS)
    return (f'{os.path.basename(path)}: accepted, {module}, {len(found)} theorems '
            f'({main}), {native} checks by native_decide, {time.time() - start:.0f} s')


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('archives', nargs='+', help='archives data/NAME.tar.xz')
    parser.add_argument('--list', action='store_true',
                        help='say what would be built, and build nothing')
    parser.add_argument('--keep', action='store_true', help='keep the unpacked files')
    parser.add_argument('--lakefile', default='lakefile.compiled.toml',
                        help='Lake file of the build; empty for the default build, in which '
                             'the checks are interpreted (slow from 8 strands on)')
    args = parser.parse_args()
    lines, failed = [], False
    for path in args.archives:
        try:
            lines.append(check(path, args))
        except (CheckError, OSError, EOFError, lzma.LZMAError, tarfile.TarError) as error:
            failed = True
            lines.append(f'{os.path.basename(path)}: FAILED: {error}')
        print(lines[-1], flush=True)
    if len(lines) > 1 and not args.list:
        print('\nSummary:\n' + '\n'.join(lines))
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
