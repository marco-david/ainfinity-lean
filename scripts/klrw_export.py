"""The format of the exports of `klrw_project` (`KLRW/Certificate/Export.lean`): states, terms,
the export of a complex of projectives `A e_X`, and the writer of the JSON files.  Shared by the
scripts that write a `complex.json`; `scripts/klrw_complex.py` imports these names again, and
`scripts/klrw_brane.py` has `export_data`.  Standard library only."""
import json
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_homotopy as hm  # noqa: E402
from klrw_projectives import split_by_monomial  # noqa: E402

CONVENTIONS = ('klrw: products first-then, dots at the source (left), element = coeff * dots '
               '* braid; a component a -> b is right multiplication P_a -> P_b')


def state_str(reds, st):
    """A state in the syntax of the exports; `reds` are the tokens of the red strands."""
    return ' '.join(reds[d[1]] if d[0] == 'r' else 'V%d' % d[1] for d in st)


def term_json(reds, src, ops, c, laurent=None):
    """A term of an element in the format of the exports: the coefficient `c` times the
    time-order word `ops` (dots first) from the state `src`, with the parameter monomial
    `laurent` (`{name: exponent}`)."""
    dots = defaultdict(int)
    for op in ops:
        if op[0] == 'd':
            colour = src[op[1]][1]
            index = sum(1 for d in src[:op[1] + 1] if d == ('b', colour))
            dots['x_%d_%d' % (colour, index)] += 1
    word = [op[1] for op in ops if op[0] == 'c']
    assert list(ops) == [op for op in ops if op[0] == 'd'] + [('c', k) for k in word]
    right = src
    for k in word:
        right = hm.cross_state(right, k)
    return {'right_state': state_str(reds, right), 'word': [k + 1 for k in word],
            'dots': dict(sorted(dots.items())), 'coeff': str(c), 'laurent': laurent or {}}


def export_data(case, reds, cx, grad):
    """The complex `cx` (`klrw_projectives.Complex`) in the format of the exports: trivial
    idempotents, the parameter monomial of every term in its field `laurent`, as the type of a
    summand the number of the weight of its stable envelope in the linear extension, and the
    field `offset`, the grading shift for which a component `a -> b` has the `q`-degree
    `1 + offset_a - offset_b`: `-(q-shift + h)`.  The Lean reader and the solver use it in place
    of the shift that the state would give."""

    def element(a, b, x):
        terms = []
        for m, part in split_by_monomial(grad, cx, a, b, x).items():
            laurent = {grad.name(i): e for i, e in enumerate(m) if e}
            terms += [(ops, c, laurent) for ops, c in part.items()]
        return [term_json(reds, cx.state(a), ops, c, laurent)
                for ops, c, laurent in sorted(terms, key=lambda t: t[0])]

    return {
        'source': 'scripts/klrw_complex.py (general method: iterated cones of stable '
                  'envelopes, standard_ebranes of klrw_project)',
        'case': case,
        'conventions': CONVENTIONS,
        'summands': [{'id': i, 'type': tag, 'h': h, 'state': state_str(reds, st),
                      'offset': -sh[0] - h, 'idempotent': [term_json(reds, st, (), 1)]}
                     for i, (st, h, sh, tag) in enumerate(cx.summands)],
        'differential': [{'src': a, 'tgt': b, 'element': element(a, b, x)}
                         for (a, b), x in sorted(cx.comps.items())],
    }


def write_json(path, data):
    """Write `data` to `path` (sorted keys, compact), through a temporary file."""
    tmp = path + '.tmp'
    try:
        with open(tmp, 'w') as f:
            json.dump(data, f, sort_keys=True, separators=(',', ':'))
            f.write('\n')
        os.replace(tmp, path)
    except OSError as err:
        sys.exit('cannot write %s: %s' % (path, err))
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
