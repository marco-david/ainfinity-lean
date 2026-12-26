"""The data files of a case for the Lean reader (`KLRW/Certificate/Json.lean`), as
`scripts/klrw_homotopy.py` writes them.  Standard library only.

* `states_NNN.json`: `{"source", "states": [...]}`, each state with `"strands"` (black label
  i -> i, red m -> -(m + 1)), `"kind"` and `"entries"` `[src, word, image, boundary]`, with terms
  `[tgt, coeff, dots, word]`.  The kinds are `"homotopy"`, `"comparison"`, which also has
  `"lift"` (`[J, terms]` for every set J of black positions) and `"proj"` (`[src, word, [[J,
  [[coeff, dots], ...]], ...]]`), and `"homotopy_mod_dots"` (`mod_dots_state`).  An object of
  the kind `"error"`, without a witness, occurs only in the file of `--json-out`.
* `factorizations.json`: for each summand of hdeg 1 at a state that is not violated, in their
  order, its entry of the differential into summand 0 as an element all of whose words pass
  through a violated state.
* `reductions.json`: `[strands, element]` for every state without a witness, a factorization of
  its identity through states with a witness and earlier states of the list.

An element is a list of terms `[coeff, strands, gens]`, gens in Lean list order (crossing k -> k,
dot p -> -(p + 1)).  A coefficient is an integer, or `[p, q]` for the rational number `p / q` in
lowest terms, `q > 1`.  The files are deterministic: sorted keys, no timings."""
import json
import os
import re
import sys
from collections import defaultdict
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from klrw_words import lean_gens, mono_dots, strands_json  # noqa: E402


# ---------------------------------------------------------------------------------------------
# Elements
# ---------------------------------------------------------------------------------------------

def coeff_json(c):
    """A coefficient for the data files: an integer as a JSON integer, a rational number `p/q`
    that is not an integer (lowest terms, `q > 1`) as `[p, q]`."""
    if type(c) is int:
        return c
    c = Fraction(c)
    return c.numerator if c.denominator == 1 else [c.numerator, c.denominator]


def terms(x):
    """Compact terms `[tgt, coeff, dots, word]` of a family, sorted (by the value of coeff)."""
    return [[b, coeff_json(c), d, w] for b, c, d, w in
            sorted([b, c, mono_dots(e), list(w)] for (b, w, e), c in x.items())]


def entries(sc, h):
    """The entries `[src, word, image, boundary]` of the map `h` on the basis of the complex
    `sc` at a state."""
    return [[a, list(v), terms(h[(a, v)]), terms(sc.D[(a, v)])] for a, v in sc.basis]


def koszul_terms(x):
    """`[[J, [[coeff, dots], ...]], ...]` of a Koszul element, sorted."""
    byJ = defaultdict(list)
    for (J, m), c in x.items():
        byJ[J].append([c, mono_dots(m)])
    return [[list(J), [[coeff_json(c), d] for c, d in sorted(byJ[J], key=lambda t: (t[1], t[0]))]]
            for J in sorted(byJ)]


def raw_elt_json(parts):
    """The element `[[coeff, strands, gens], ...]` with the terms `parts`, triples (coeff, state,
    time-order word), sorted."""
    return [[coeff_json(c), y, gens] for c, y, gens in
            sorted([c, strands_json(y), lean_gens(ops)] for c, y, ops in parts)]


def factorizations_json(facs):
    """The elements of `factorizations.json`, in the order of `facs`."""
    return [raw_elt_json((c, s, ops) for (s, ops), c in y.items()) for _, y, _ in facs]


def reductions_json(reds):
    """The reductions in the order of `reds` (the order of the chain, which the Lean check
    follows)."""
    return [[strands_json(y), raw_elt_json((c, y, ops) for c, ops in r[1])]
            for y, r in reds.items()]


# ---------------------------------------------------------------------------------------------
# State objects
# ---------------------------------------------------------------------------------------------

DATA_KEYS = ('entries', 'lift', 'proj')


def mod_dots_state(res, mode='boundaries'):
    """The state object of a contracting homotopy, written modulo the dots (`--mod-dots`): kind
    `"homotopy_mod_dots"`, and of the images and boundaries only the terms without dots, as
    `[tgt, coeff, word]`.  A contracting homotopy commutes with the dots at the state, so these
    terms are a contraction of the complex modulo the dots; they are homogeneous because the
    homotopy is.  With the mode `'images'` the entries are `[src, word, image]`, without the
    boundaries (also for a state object that is already modulo the dots).  Other state objects
    are returned unchanged."""
    def drop(ts):
        return [[b, c, w] for b, c, d, w in ts if not d]

    if res.get('kind') == 'homotopy':
        ents = [[a, v, drop(im), drop(bd)] for a, v, im, bd in res['entries']]
    elif res.get('kind') == 'homotopy_mod_dots':
        ents = res['entries']
    else:
        return res
    if mode == 'images':
        ents = [e[:3] for e in ents]
    return dict(res, kind='homotopy_mod_dots', entries=ents,
                num_terms=sum(len(ts) for e in ents for ts in e[2:]))


def data_state(res, mod_dots=None):
    """The state object for the data files: no timings.  With `mod_dots` (`'boundaries'` or
    `'images'`), a contracting homotopy is written modulo the dots (`mod_dots_state`)."""
    if mod_dots:
        res = mod_dots_state(res, mod_dots)
    return {k: v for k, v in res.items() if k != 'seconds'}


# ---------------------------------------------------------------------------------------------
# Files
# ---------------------------------------------------------------------------------------------

def write_json_file(path, data):
    """Write `data` as compact JSON with sorted keys, through a temporary file, so that a run
    that is interrupted leaves no partial file under the name `path`.  (A symbolic link, or
    something that is not a file, such as `/dev/stdout`, is written directly.)"""
    direct = os.path.lexists(path) and (os.path.islink(path) or not os.path.isfile(path))
    target = path if direct else path + '.tmp'
    try:
        with open(target, 'w') as f:
            json.dump(data, f, separators=(',', ':'), sort_keys=True)
            f.write('\n')
        if not direct:
            os.replace(target, path)
    except BaseException:
        if not direct and os.path.exists(target):
            os.remove(target)
        raise


def write_json(path, source, results, mod_dots=None):
    """Write state objects to a data file (`data_state`)."""
    write_json_file(path, dict(source=source, states=[data_state(r, mod_dots) for r in results]))


def check_factorizations(facs):
    """Stop with an error that names the summands without a factorization, if there are any:
    the Lean check needs all of them."""
    bad = ['summand %d: %s' % (a, why) for a, y, why in facs if y is None]
    if bad:
        raise SystemExit('no factorization through violated states:\n' + '\n'.join(bad))


def write_factorizations(path, facs):
    """Write `factorizations.json`; stop before that if a factorization is missing."""
    check_factorizations(facs)
    write_json_file(path, dict(factorizations=factorizations_json(facs)))


def write_reductions(path, reds):
    """Write `reductions.json`."""
    write_json_file(path, dict(reductions=reductions_json(reds)))


# The Lean reader and `--modules-only` read three digits.
MAX_DATA_FILES = 1000


def num_data_files(count, chunk):
    """The number of files for `count` state objects, `chunk` in each; stops if it is too large
    for the names `states_NNN.json`."""
    files = (count + chunk - 1) // chunk
    if files > MAX_DATA_FILES:
        raise SystemExit('%d states in more than %d data files: use a larger --chunk'
                         % (count, MAX_DATA_FILES))
    return files


def write_data_folder(directory, source, chunks, facs, reds, mod_dots=None):
    """Write the data files of a case.  `chunks` gives the lists of the state objects, one list
    for each file `states_NNN.json`; `facs` and `reds` are the factorizations and the reductions.
    The file `reductions.json` marks complete data: the one of an earlier run is removed first,
    and the new one is written last.  Files `states_NNN.json` of an earlier run with more chunks
    are removed.  With `reds` None (a run for one state) the data is not complete: no such file
    is written, and none is removed."""
    check_factorizations(facs)
    os.makedirs(directory, exist_ok=True)
    mark = os.path.join(directory, 'reductions.json')
    if reds is not None and os.path.exists(mark):
        os.remove(mark)
    write_factorizations(os.path.join(directory, 'factorizations.json'), facs)
    count = 0
    for states in chunks:
        write_json(os.path.join(directory, 'states_%03d.json' % count), source, states, mod_dots)
        count += 1
    if reds is None:
        return
    for name in sorted(os.listdir(directory)):
        m = re.fullmatch(r'states_(\d{3,})\.json', name)
        if m and int(m.group(1)) >= count:
            os.remove(os.path.join(directory, name))
            print('removed stale %s' % name)
    write_reductions(mark, reds)
