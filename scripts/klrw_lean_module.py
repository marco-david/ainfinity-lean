"""What the generators of Lean modules in `scripts/` share: the header and the imports of a module,
hashes of data files, tests of names and texts that come from the input, and the writer
`write_modules`, which tests all modules of a case before it writes one of them.

Used by `klrw_certificate_to_lean.py`, `klrw_homotopy.py`, `klrw_families.py`, `klrw_cube.py`
with `klrw_cube_case.py`, `klrw_cone.py`, `klrw_cone_chunks.py` and `klrw_retract.py`.  Standard
library only.
"""
import argparse
import hashlib
import os
import re
import textwrap

HEADER = """/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

"""

# The mark of a module that a script may replace or remove.
GENERATED = 'GENERATED FILE'

# The Lean package of the cases: the folder and the prefix of the modules. Large cases are written
# there, stored in an archive, and unpacked there again.
PACKAGE = 'KLRW.Certificate'

# The length of a line of Lean.
WIDTH = 100

# The resolution of a cone of cubes, in the templates of `klrw_cone.py` and
# `klrw_cone_chunks.py`: the certificate `cert` with the states `states` passed its checks.
CONE_RESOLUTION = """\
/-- **The projective resolution of the cup module of the first named state** that the
certificate describes. It depends on the `native_decide` axioms of `check_cert` and
`check_cone`. -/
noncomputable def resolution :
    ProjectiveResolution (ModuleCat.of (KLRWAlg θ₁ {structure})
      (Submodule.span (KLRWAlg θ₁ {structure})
        {{(Submodule.Quotient.mk (idemMorph θ₁ (states[0]'(by decide))) :
          KLRWAlg θ₁ {structure} ⧸
            (TwoSidedIdeal.span {{violatedIdem θ₁ {structure}}}).asIdeal)}})) :=
  coneCertificateResolution weight_eq_zero (fun _ => isUnit_one) (fun _ => isUnit_one)
    (fun _ => isUnit_one) check_cert check_cone ⟨0, by decide⟩ (by decide +kernel)

/-- The complex of `resolution` is the complex of projective left modules of the certificate.
It depends on the `native_decide` axioms of `check_cert` and `check_cone`. -/
theorem resolution_complex : resolution.complex =
    leftChainComplex (cert.toIdempotentSumComplexOfCheck θ₁ {structure} check_cert) := rfl

end KLRW.Certificate.{name}
"""


def imports(public, meta):
    """The import lines of a generated module, each once."""
    return ''.join('public import %s\n' % m for m in sorted(set(public))) + \
        ''.join('meta import %s\n' % m for m in sorted(set(meta))) + '\n'


def wrapped(items, width, indent):
    """The items joined by `, `, broken into lines of at most `width` characters."""
    lines, line = [], ''
    for item in items:
        if line and len(line) + len(item) + 2 > width:
            lines.append(line + ',')
            line = item
        else:
            line = item if not line else '%s, %s' % (line, item)
    return ('\n' + indent).join(lines + [line])


def named_states(states):
    """The entries of the Lean list of the named states of a cone of cubes."""
    return ',\n    '.join('.ofList [%s] (by decide +kernel)' % wrapped(
        ['.red %d' % x if kind == 'r' else '.black %d' % (x - 1) for kind, x in st], 62, '      ')
        for st in states)


def mirror_note(reds, what):
    """A paragraph for a case whose first state `what` has the red strands `reds` of the dual
    weight in front; empty if the weight is self-dual."""
    if reds[0] == reds[-1]:
        return ''
    return '\n' + textwrap.fill(
        '%s is the mirror image of the cup state of the command line, so its first red strand '
        'is labeled `%s`, not `%s`.' % (what, reds[0], reds[-1]), 97) + '\n'


def command_text(script, words, options):
    """The command line of a script for a docstring, in lines of at most `WIDTH` characters:
    `words` are the arguments in front, `options` the pairs of an option and its value (`True`
    for an option without a value; an option whose value is `None` or empty is left out)."""
    def quoted(x):
        return x if re.fullmatch(r'[\w.,/:=+-]+', x) else '"%s"' % x
    pieces = [quoted(str(x)) for x in words]
    pieces += [opt if x is True else '%s %s' % (opt, quoted(str(x)))
               for opt, x in options if x not in (None, '', False)]
    lines = ['    python3 scripts/' + script]
    for piece in pieces:
        # only a very long value is broken, as a state of more than 28 strands: at a space
        for part in textwrap.wrap(piece, WIDTH - 10, break_long_words=False,
                                  break_on_hyphens=False):
            if len(lines[-1]) + len(part) + 3 > WIDTH:
                lines[-1] += ' \\'
                lines.append('        ' + part)
            else:
                lines[-1] += ' ' + part
    return check_text('the command line', '\n'.join(lines))


def file_digest(path):
    """The SHA-256 hash of a file, for the generated modules: Lake does not track the data files,
    so a generated module records their hashes and is rebuilt when they change."""
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def no_digest(path):
    """In place of `file_digest`, for a test of the modules before the data is written."""
    return '0' * 64


def check_name(name):
    """Stop if `name` cannot be the name of a case, which is a folder, a module and a
    namespace."""
    if not re.fullmatch(r'[A-Z][A-Za-z0-9]*', name):
        raise SystemExit('the name of a case must be a capital letter followed by letters and '
                         'digits, not %r' % name)
    return name


def check_text(what, text):
    """Stop if a text from the input would open or close a comment of Lean."""
    if '-/' in text or '/-' in text:
        raise SystemExit('%s must not contain "-/" or "/-": %r' % (what, text))
    return text


def check_label(what, text):
    """`check_text` for a text of one line."""
    if len(text.splitlines()) > 1 or text != text.strip('\r\n'):
        raise SystemExit('%s must be one line: %r' % (what, text))
    return check_text(what, text)


def is_generated(path):
    """Whether a script wrote the file, so that it may be replaced or removed."""
    with open(path, encoding='utf8') as f:
        return GENERATED in f.read()


def check_target(path):
    """Stop if `path` is a module that was written by hand."""
    if os.path.exists(path) and not is_generated(path):
        raise SystemExit('%s exists and is not a generated file (it does not contain "%s"): '
                         'use another name, or move it away' % (path, GENERATED))


def add_package_option(parser):
    """Add the option `--package` to the parser of a script that writes a case."""
    parser.add_argument('--package', default=PACKAGE, type=package_name, metavar='MODULE',
                        help='with --case: the Lean package of the modules, which gives their '
                        'folder and their names (default: %(default)s; %(default)s.Cases for a '
                        'case that is part of the build); the namespace of the case does not '
                        'depend on it')


def package_name(text):
    """The value of the option `--package`: a name of modules of the library `KLRW`."""
    if not re.fullmatch(r'KLRW(\.[A-Z][A-Za-z0-9]*)+', text):
        raise argparse.ArgumentTypeError('not a package of modules such as %s: %r'
                                         % (PACKAGE, text))
    return text


def package_option(package):
    """The option `--package` for `command_text`, which leaves out the default."""
    return ('--package', None if package == PACKAGE else package)


def package_folder(root, package):
    """The folder of the Lean package `package` in the repository `root`."""
    return os.path.join(root, *package.split('.'))


def check_case(root, name, package):
    """The folder of the Lean package `package` of the repository `root`, after the tests of the
    name of the case `name` that a script makes before a long computation."""
    folder = package_folder(root, package)
    check_target(os.path.join(folder, check_name(name) + '.lean'))
    return folder


def wrap_comments(text):
    """The text with a line break in every line of a comment that is too long for Lean's style.
    A line with code is not changed."""
    out, depth = [], 0
    for line in text.split('\n'):
        inside = depth > 0 or line.startswith('/-')
        for mark in re.findall('/-|-/', line):
            depth += 1 if mark == '/-' else -1
        if len(line) > WIDTH and inside and (depth > 0 or line.endswith('-/')):
            indent = line[:len(line) - len(line.lstrip())]
            line = '\n'.join(textwrap.wrap(
                line.replace(' -/', '\0-/'), WIDTH, break_long_words=False,
                subsequent_indent=indent + ('  ' if line.lstrip().startswith('* ') else '')
            )).replace('\0', ' ')
        out.append(line)
    return '\n'.join(out)


def check_modules(folder, texts):
    """The modules `texts` (file name below `folder` -> text) with their comments wrapped, after
    the tests that no file written by hand would be replaced and that no line is too long.  The
    lines of code that grow with the names, such as the imports, cannot be broken here."""
    texts = {name: wrap_comments(text) for name, text in texts.items()}
    for name, text in texts.items():
        check_target(os.path.join(folder, name))
        for line in text.split('\n'):
            if len(line) > WIDTH:
                raise SystemExit('%s would have a line of more than %d characters, use shorter '
                                 'names: %s' % (name, WIDTH, line))
    return texts


def write_modules(folder, texts, stale=None, subfolder=''):
    """Write the modules `texts` into `folder`, after `check_modules` for all of them.  Generated
    modules of an earlier run in `subfolder` whose names match `stale` are removed."""
    texts = check_modules(folder, texts)
    remove_stale(os.path.join(folder, subfolder), stale, set(map(os.path.basename, texts)))
    for name, text in texts.items():
        with open(os.path.join(folder, name), 'w', encoding='utf8') as f:
            f.write(text)


def remove_stale(folder, pattern, keep):
    """Remove the files of `folder` whose names match `pattern` and are not in `keep`; of the
    Lean files only those that a script wrote."""
    for name in sorted(os.listdir(folder)) if pattern else ():
        path = os.path.join(folder, name)
        if re.fullmatch(pattern, name) and name not in keep and (
                not name.endswith('.lean') or is_generated(path)):
            os.remove(path)
            print('removed stale %s' % name)
