#!/usr/bin/env python3
r"""Turn a KLRW complex certificate (JSON, as produced by the klrw_project cup-brane scripts)
into a Lean data file for `KLRW.Certificate.RawCertificate.ofCompact`.

    python3 scripts/klrw_certificate_to_lean.py INPUT.json[.gz] OUTPUT.lean NAMESPACE NOTE

NOTE is the description of the source, copied into the header of the output; `\n` in it (the two
characters) starts a new line.  The script stops if OUTPUT.lean is there and was written by hand
(no `GENERATED FILE` in it).

Only needed where the kernel evaluates the check of the complex (`decide +kernel`), as for
`KLRW/Certificate/Cases/Sl4Omega2Data.lean`, written from `data/kosz26_A3_w2.json`.  Elsewhere Lean
reads the export itself (`KLRW.Certificate.certificateOfExport` in
`KLRW/Certificate/Export.lean`).  Standard library only.

Input format (see `scripts/klrw_reference_check.py` for a reference reader):
* `summands`: list of `{id, type, h, state, idempotent}`; `state` is a string such as
  `"W2 V2 V1 V3 V2 W2"`, where `Wc` is a red strand (red strands are numbered 0, 1, ... from the
  left) and `Vc` a black strand of colour `c` (1-based; Lean colour `c - 1`).
* `differential`: list of `{src, tgt, element}`.
* An element is a list of terms `{right_state, word, dots, coeff, laurent}`: in TIME order, first
  the dots (on the left = source state; `x_c_n: e` is `e` dots on the `n`-th strand of colour `c`
  from the left, 1-based), then the crossings `word[0], word[1], ...` (1-based `k` crosses
  positions `k`, `k + 1`). The left state is obtained by undoing the word from `right_state`.

Output conventions (Lean): positions are 0-based, and the generators of a word are listed in the
order of `KLRW.strandGenSeq`, i.e. REVERSED time order (the head is applied last).

The `laurent` monomial in the parameters is DROPPED: the output is only valid for the parameters
`r = t = u = 1`, where every such monomial is `1`.

Coefficients are rationals (strings such as `"-1/2"`). Let `den` be the least common denominator
of all coefficients of the file. If `den = 1` the integer coefficients are written as they are.
Otherwise every coefficient `c` is written as the integer `den * c`, and the output also defines
`coeffDenominator : ℕ := den`; the coefficients are then recovered as
`fun z : ℤ => (z : ℚ) / coeffDenominator` in `RawCertificate.ofCompact`.

The vertex type is `Fin n`, with `n` the rank in the field `case`, or the largest colour that
occurs if there is no such field.  Nothing else here depends on the Dynkin diagram: the Lean
module that uses the data chooses it.

The grading shift (`offset`) of a summand is its field `offset`, if it has one, and otherwise the
sum, over the maximal runs of `k` equal adjacent black colours of its state, of `k (k - 1) / 2`.
"""
import argparse
import math
import os
import re
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import klrw_lean_module as lm  # noqa: E402
import klrw_reference_check as ref  # noqa: E402
from klrw_reference_check import require  # noqa: E402


def parse_state(s):
    """List of ('r', m) / ('b', colour) with 1-based colours as in the data."""
    return list(ref.parse_state(s))


def red_labels(s):
    """The labels of the red strands of a state in the syntax of the data; stops if one is not
    a number, since they are copied into a docstring."""
    labels = [tok[1:] for tok in s.split() if tok[0] == 'W']
    for label in labels:
        if not re.fullmatch('[0-9]+', label):
            raise SystemExit('bad label of a red strand in the state %r: %r' % (s, label))
    return [str(int(label)) for label in labels]


def lean_strand(d):
    """A strand as a Lean term, with the colours counted from 0."""
    if d[0] == 'r':
        return '.red %d' % d[1]
    return '.black %d' % (d[1] - 1)


def summand_offset(summand, st):
    """The grading shift of a summand of an export: its field `offset` if it has one (the
    general method of `scripts/klrw_complex.py` writes it), and otherwise `offset(st)`, the
    shift that the state determines.  The Lean reader does the same
    (`KLRW.Certificate.certificateOfExport?`)."""
    if 'offset' not in summand:
        return offset(st)
    value = summand['offset']
    if isinstance(value, bool) or not isinstance(value, int):
        raise SystemExit('the offset %r of the summand %r is not an integer'
                         % (value, summand.get('id')))
    return value


def lean_state(st):
    """A state as a Lean list of strands."""
    return '[' + ', '.join(lean_strand(d) for d in st) + ']'


def offset(st):
    """The sum of `k (k - 1) / 2` over the maximal runs of `k` equal black strands of a state."""
    total, run, prev = 0, 0, None
    for d in st + [None]:
        if d is not None and d[0] == 'b' and d == prev:
            run += 1
        else:
            total += run * (run - 1) // 2
            run = 1 if (d is not None and d[0] == 'b') else 0
        prev = d
    return total


def term_to_lean(tm, left_expected, right_expected, den):
    """A term of an element as a pair of Lean, the coefficient times `den` and the generators;
    raises `ExportError` unless it goes from the state `left_expected` to `right_expected`."""
    right = parse_state(tm['right_state'])
    require(right == right_expected, 'the term %r does not end at the target' % tm)
    word, st = ref.crossings(tm, right)
    require(st == left_expected, 'the term %r does not start at the source' % tm)
    for k in word:
        require(st[k][0] == 'b' or st[k + 1][0] == 'b', 'crossing of two red strands in %r' % tm)
        st[k], st[k + 1] = st[k + 1], st[k]
    ops = []  # time order
    for name, e in sorted(tm['dots'].items()):
        require(isinstance(e, int) and e >= 0, 'bad exponent of a dot in %r' % tm)
        ops += [('dot', ref.dot_position(left_expected, name))] * e
    ops += [('cross', k) for k in word]
    c = Fraction(tm['coeff']) * den
    assert c.denominator == 1, 'coefficient %s, denominator %d' % (tm['coeff'], den)
    require(all(isinstance(e, int) for e in tm['laurent'].values()),
            'bad exponent of a parameter in %r' % tm)
    gens = ', '.join('.%s %d' % op for op in reversed(ops))
    return '(%d, [%s])' % (c.numerator, gens)


# The largest number of entries of one list literal.
CHUNK = 25


def wrap(entry):
    """Break the lines of `entry` longer than 98 characters after a comma (the caller appends up
    to two characters to the last line)."""
    out = []
    for ln in entry.split('\n'):
        indent = ' ' * (len(ln) - len(ln.lstrip()) + 4)
        while len(ln) > 98:
            cut = ln.rfind(', ', 0, 98)
            assert cut > len(indent), 'cannot wrap %r' % ln
            out.append(ln[:cut + 1])
            ln = indent + ln[cut + 2:]
        out.append(ln)
    return '\n'.join(out)


def emit_chunked(w, name, elem_type, entries, doc):
    """Emit `entries` as several list definitions of at most `CHUNK` entries (large list literals
    are slow to elaborate), and `name` as their concatenation."""
    chunks = [entries[i:i + CHUNK] for i in range(0, len(entries), CHUNK)] or [[]]
    for j, ch in enumerate(chunks):
        if not ch:
            w('/-- The entries of `%s`: there are none. -/' % name)
            w('def %s%d : List (%s) := []' % (name, j, elem_type))
            w('')
            continue
        w('/-- Entries %d to %d of `%s`. -/' % (j * CHUNK, j * CHUNK + len(ch) - 1, name))
        w('def %s%d : List (%s) := [' % (name, j, elem_type))
        w(',\n'.join(wrap(e) for e in ch) + ']')
        w('')
    w('/-- %s -/' % doc)
    w('def %s : List (%s) :=' % (name, elem_type))
    parts = ['%s%d' % (name, j) for j in range(len(chunks))]
    line = '  '
    for k, part in enumerate(parts):
        piece = part + (' ++ ' if k + 1 < len(parts) else '')
        if len(line) + len(piece) > 98:
            w(line.rstrip())
            line = '    '
        line += piece
    w(line.rstrip())
    w('')


def elt_to_lean(terms, left, right, den):
    """An element from the state `left` to the state `right` as a Lean list of terms."""
    return '[' + ', '.join(term_to_lean(t, left, right, den) for t in terms) + ']'


def common_denominator(d):
    """The least common denominator of all coefficients of the certificate."""
    den = 1
    for s in d['summands']:
        for tm in s['idempotent']:
            den = math.lcm(den, Fraction(tm['coeff']).denominator)
    for c in d['differential']:
        for tm in c['element']:
            den = math.lcm(den, Fraction(tm['coeff']).denominator)
    return den


def module_text(d, namespace, note):
    """The Lean module with the data of the export `d`."""
    ref.distinct_ids(d)
    rank = ref.case_type(d)[1]
    den = common_denominator(d)
    index = {s['id']: i for i, s in enumerate(d['summands'])}
    states = [parse_state(s['state']) for s in d['summands']]
    colours = sorted({x[1] for st in states for x in st if x[0] == 'b'})
    num_red = sum(1 for x in states[0] if x[0] == 'r')
    labels = red_labels(d['summands'][0]['state'])
    content = sorted((c, states[0].count(('b', c))) for c in colours)
    for s, st in zip(d['summands'], states):
        require(red_labels(s['state']) == labels and
                sorted((c, st.count(('b', c))) for c in colours) == content,
                'the summand %s has other strands than the first one' % s['id'])
    lines = []
    w = lines.append
    w(lm.HEADER + lm.imports(['KLRW.Straightening.RawWord'], [])[:-1])
    w('/-! # Generated certificate data')
    w('')
    w('GENERATED FILE, do not edit: produced by `scripts/klrw_certificate_to_lean.py` from')
    for ln in lm.check_text('the source note', note).split('\\n'):
        w(ln)
    w('')
    w('%d summands, %d components; colours %s, %d red strands.' %
      (len(states), len(d['differential']), colours, num_red))
    w('Red strands, from left to right, labeled by the fundamental weights of the colours %s.' %
      ', '.join(labels))
    w('Black strands: %s.' % ', '.join('%d of colour %d' % (n, c) for c, n in content))
    w('Positions are `0`-based and words are in the list order of `KLRW.strandGenSeq` (head')
    w('applied last). Colour `c` of the data is the label `c - 1`. Parameter monomials of the '
      'data')
    if den == 1:
        w('are dropped, so the data is only meaningful at the parameters `r = t = u = 1`. -/')
    else:
        w('are dropped, so the data is only meaningful at the parameters `r = t = u = 1`.')
        w('The coefficients are rational: each coefficient `c` is stored as the integer')
        w('`coeffDenominator * c`, where `coeffDenominator = %d` is the least common denominator'
          % den)
        w('of all of them. -/')
    w('')
    w('@[expose] public section')
    w('')
    w('namespace %s' % namespace)
    w('')
    w('open KLRW KLRW.Straightening')
    w('')
    if den != 1:
        w('/-- The common denominator of the coefficients: the coefficient `c` of a term is '
          'stored')
        w('as the integer `coeffDenominator * c`. -/')
        w('def coeffDenominator : ℕ := %d' % den)
        w('')
    summand_type = 'List (StrandData (Fin %d) %d) × ℕ × ℤ × ℕ × List (ℤ × List RawGen)' % (
        rank, num_red)
    entries = []
    for i, s in enumerate(d['summands']):
        st = states[i]
        entries.append('  (%s, %d, %d, %d,\n    %s)' % (
            lean_state(st), s['h'], summand_offset(s, st), s['type'],
            elt_to_lean(s['idempotent'], st, st, den)))
    emit_chunked(w, 'summandData', summand_type, entries,
                 'The summands: `(state, homological degree, grading shift, type label, '
                 'idempotent terms)`.')
    entries = []
    for c in d['differential']:
        a, b = index[c['src']], index[c['tgt']]
        elt = elt_to_lean(c['element'], states[a], states[b], den)
        entries.append('  (%d, %d, %s)' % (a, b, elt))
    emit_chunked(w, 'componentData', 'ℕ × ℕ × List (ℤ × List RawGen)', entries,
                 'The components of the differential: `(source, target, terms)`.')
    w('end %s' % namespace)
    text = '\n'.join(lines) + '\n'
    for ln in text.split('\n'):
        require(len(ln) <= lm.WIDTH, 'the output would have a line that is too long: %r' % ln)
    return text


def write_text(path, text):
    """Write `text` to `path` through a temporary file, so that no file is left cut off."""
    tmp = path + '.tmp'
    try:
        with open(tmp, 'w', encoding='utf8') as f:
            f.write(text)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)


def main():
    """Read the export and write the Lean module (see the docstring of this script)."""
    ap = argparse.ArgumentParser(description='Write the complex of an export as a Lean module '
                                             'of data.')
    ap.add_argument('input', help='the export, INPUT.json or INPUT.json.gz')
    ap.add_argument('output', help='the Lean file to write')
    ap.add_argument('namespace', help='the namespace of the definitions')
    ap.add_argument('note', help=r'the description of the source, for the header of the output; '
                                 r'"\n" in it starts a new line')
    args = ap.parse_args()
    if os.path.exists(args.output) and not os.path.isfile(args.output):
        ap.error('the output must be a regular file')
    lm.check_target(args.output)
    try:
        write_text(args.output, module_text(ref.read_json(args.input), args.namespace, args.note))
    except (OSError, ValueError) as err:
        sys.exit('klrw_certificate_to_lean: %s' % err)


if __name__ == '__main__':
    main()
