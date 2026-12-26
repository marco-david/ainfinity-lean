"""The Lean modules that check the data folder of a case, one for each file of witnesses and
`Resolution.lean`, for the options `--lean-prefix` and `--modules-only` of
`scripts/klrw_homotopy.py` and `scripts/klrw_families.py`.  Standard library only."""
import os
import sys
import textwrap

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_certificate_to_lean as c2l  # noqa: E402
import klrw_lean_module as lm  # noqa: E402


def lean_state(st):
    return c2l.lean_state(list(st))


def lean_names(prefix, cert=None, namespace=None, check=None):
    """What the generated modules of the folder of the module `prefix` call the module of the
    certificate, the namespace of their declarations and the proof of the check of the
    certificate.  By default the certificate is in the module `prefix`, in the namespace of the
    same name, and the proof is `check_cert`; `cert` is another module of the certificate, with
    its declarations in the namespace of its name."""
    cert, namespace = cert or prefix, namespace or prefix
    if check is None:
        check = 'check_cert' if cert == namespace else cert + '.check_cert'
    return cert, namespace, lean_short_name(namespace, check)


def lean_short_name(namespace, name):
    """A name as it is written inside a namespace."""
    return name[len(namespace) + 1:] if name.startswith(namespace + '.') else name


def lean_witness_module(prefix, title, stem, j, digest, text, cert=None, namespace=None,
                        check=None):
    """A Lean module that reads the file `STEM_NNN.json` of witnesses, `states` or `families`,
    and checks it with the command `klrw_witnesses` or `klrw_families` of
    `KLRW/Certificate/Command.lean`.  `text` is the paragraph on the witnesses; for `cert`,
    `namespace` and `check` see `lean_names`."""
    cert, namespace, check = lean_names(prefix, cert, namespace, check)
    name, data = '%s%03d' % (stem.capitalize(), j), '%s_%03d.json' % (stem, j)
    command = {'states': 'klrw_witnesses', 'families': 'klrw_families'}[stem]
    return lm.HEADER + """\
public import KLRW.Certificate.Command
public import {cert}
meta import KLRW.Certificate.Command
meta import {cert}

/-! # Exactness at the {stem} of `{data}`

{title}

{text}

Lake does not track the data file. Its SHA-256 hash at the time of generation is recorded here,
so that this module is rebuilt when the data is regenerated:
`{digest}`
-/

@[expose] public section

namespace {namespace}.{name}

{command} "{data}" for {check}

end {namespace}.{name}
""".format(namespace=namespace, title=lean_title(title), name=name, stem=stem, data=data,
           digest=digest, cert=cert, check=check, command=command, text=text.format(data=data))


def lean_title(title):
    """The first sentence of the generated modules, with the case `title`."""
    return 'The certificate is that of %s.' % lm.check_label('the title of the case', title)


def lean_states_module(prefix, title, j, digest, cert=None, namespace=None, check=None):
    """The Lean module that reads `states_NNN.json` and checks its witnesses, with the command
    `klrw_witnesses` of `KLRW/Certificate/Command.lean`.  For `cert`, `namespace` and `check`
    see `lean_names`."""
    return lean_witness_module(prefix, title, 'states', j, digest, """\
GENERATED FILE, do not edit: produced by `scripts/klrw_homotopy.py`. The command
`klrw_witnesses` (`KLRW/Certificate/Command.lean`) reads the witnesses of exactness at these
states (contracting homotopies, or comparisons with the Koszul complex) from the file
`{data}`, next to this file, lists their states (`states`, `acyclic`) and checks the
witnesses in compiled code (`native_decide`): **the theorem `hasWitnessesAtStates` of this
file depends on an axiom that `native_decide` adds for it**, that is, on the correctness of the
Lean compiler.""", cert, namespace, check)


def lean_resolution_module(prefix, title, nverts, nred, first_state, names, witnesses, digests,
                           heading='', script='klrw_homotopy.py', cert=None, namespace=None,
                           check=None, state=None):
    """The Lean module that assembles the checks of the modules `names` into the projective
    resolution, with the command `klrw_resolution` of `KLRW/Certificate/Command.lean`.
    `witnesses` is the paragraph on the witnesses.  For `cert`, `namespace` and `check` see
    `lean_names`.  `state` is the name of a definition of the first state in the module of the
    certificate; without it the module defines `cupState`."""
    of_cert = '' if cert in (None, prefix) else ' of `%s`' % cert
    cert, namespace, check = lean_names(prefix, cert, namespace, check)
    define_state = ''
    if not state:
        first = '  ' + lean_state(first_state)
        define_state = """
/-- The state of the first summand of the certificate. -/
def cupState : List (StrandData (Fin %d) %d) :=
%s
""" % (nverts, nred, first if len(first) <= lm.WIDTH else c2l.wrap(first))
    state = lean_short_name(namespace, state or 'cupState')
    command = 'klrw_resolution for %s at %s' % (check, state)
    if len(command) > lm.WIDTH:
        command = command.replace(' at ', '\n  at ')
    mods = ['%s.%s' % (prefix, n) for n in names]
    passes = textwrap.fill(
        'The certificate `cert`%s passes `RawCertificate.check` (`%s`), so it is a complex of '
        'projective left modules over the KLRW algebra `A`. The command `klrw_resolution`'
        % (of_cert, check), 90, break_long_words=False)
    return lm.HEADER + """\
{imports}
meta import KLRW.Certificate.Command
meta import {cert}
{meta_imports}

/-! # The projective resolution of the certificate{heading}

{title}

GENERATED FILE, do not edit: produced by `scripts/{script}`.

{passes}
(`KLRW/Certificate/Command.lean`) shows here that this complex is a projective resolution of
`A e_X / A f A e_X`, where `X` is the object of the first summand (`cupObject`) and `f` is the
violated idempotent: the left ideal generated by `e_X` in the quotient of `A` by the two-sided
ideal of `f`. The theorem is `exists_projectiveResolution`: there is a projective resolution of
this module whose complex is the complex of the certificate.

{witnesses}

The command evaluates its checks in compiled code (`native_decide`): `checkDegreeZero` (with the
factorizations of `factorizations.json`), the chain of reductions, the test that the witnesses
and the reductions cover all the states, and, where they apply, the tests of the
offsets and of minimality. **So `isExactAt_cert`, `projectiveResolution`,
`exists_projectiveResolution` and the theorems on base change, unit parameters, grading and
minimality that the
command declares (the docstring of `klrw_resolution` lists them) depend on the axioms that
`native_decide` adds for these evaluations and for the checks of the certificate and of the
witnesses**, that is, on the correctness of the Lean compiler.

Lake does not track the data files. The SHA-256 hashes of `factorizations.json` and of
`reductions.json` at the time of generation are recorded here, so that this module is rebuilt
when the data is regenerated:
`{digest_fac}`
`{digest_red}`
-/

@[expose] public section

namespace {namespace}

open KLRW
{define_state}
{command}
{chunks}
  with "reductions.json" "factorizations.json"

end {namespace}
""".format(namespace=namespace, title=lean_title(title), define_state=define_state,
           imports='\n'.join('public import ' + m for m in mods), command=command, cert=cert,
           meta_imports='\n'.join('meta import ' + m for m in mods), passes=passes,
           chunks=c2l.wrap('  from [' + ', '.join(names) + ']'), witnesses=witnesses,
           digest_fac=digests[0], digest_red=digests[1], heading=heading, script=script)


# The modules of a data folder, of this script and of `scripts/klrw_families.py`.
STALE_MODULES = r'(Families|States)\d{3,}\.lean'


def lean_modules(prefix, title, nverts, cert, nstates, nbase, state_digests, digests):
    """The Lean modules for a data folder: `StatesNNN.lean` for each of the hashes
    `state_digests` of its chunks, and `Resolution.lean`."""
    nred = sum(1 for d in cert.states[0] if d[0] == 'r')
    texts = {'States%03d.lean' % j: lean_states_module(prefix, title, j, digest)
             for j, digest in enumerate(state_digests)}
    texts['Resolution.lean'] = lean_resolution_module(
        prefix, title, nverts, nred, cert.states[0], [n[:-5] for n in texts], """\
There are %d states. The witnesses of exactness (contracting homotopies, or comparisons
with the Koszul complex) are given at %d base states only (in the modules `States000`,
...). At every other state, the file `reductions.json` gives a factorization of the identity
through base states and states that come earlier in the file
(`KLRW/Certificate/StateReduction.lean`).""" % (nstates, nbase), digests)
    return texts


def write_lean_modules(directory, prefix, title, nverts, cert, nchunks, nstates, nbase):
    """Write `StatesNNN.lean` for every chunk and `Resolution.lean` into `directory`, which
    already holds the data files. Generated modules of an earlier run that do not belong to the
    data are removed; the data files are never touched here."""
    names = ['states_%03d.json' % j for j in range(nchunks)]
    names += ['factorizations.json', 'reductions.json']
    digests = [lm.file_digest(os.path.join(directory, name)) for name in names]
    lm.write_modules(directory, lean_modules(prefix, title, nverts, cert, nstates, nbase,
                                             digests[:nchunks], digests[nchunks:]),
                     STALE_MODULES)
