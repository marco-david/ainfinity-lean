#!/usr/bin/env python3
"""Compare a file written by `klrw_gen` with a file written by the Python reference.

Both files are JSON: outputs of `cone` (`scripts/klrw_cone.py`), the block cubes of `klrw_gen cube`
(`scripts/klrw_cube.py --blocks`), or dumps of the tables of the blocks
(`scripts/klrw_block_cube.py --dump`).  They must be equal as JSON values, except for the field
`source` of a cone or of a block cube, and their numbers must be of the same type.  For these two
kinds the script also says whether the files have the same bytes up to that field.

    python3 scripts/klrw_gen/tests/compare.py REF.json OUT.json

Prints the first differences; the exit code is 1 if there are any.
"""
import json
import sys

SHOWN = 10


def differences(x, y, path=''):
    """The paths at which two JSON values differ, with the two values."""
    if type(x) is not type(y):
        yield path, x, y
    elif isinstance(x, dict):
        for key in sorted(set(x) | set(y)):
            if key not in x:
                yield '%s/%s' % (path, key), 'missing', y[key]
            elif key not in y:
                yield '%s/%s' % (path, key), x[key], 'missing'
            else:
                yield from differences(x[key], y[key], '%s/%s' % (path, key))
    elif isinstance(x, list):
        if len(x) != len(y):
            yield path + ' (length)', len(x), len(y)
        for i, (a, b) in enumerate(zip(x, y)):
            yield from differences(a, b, '%s/%d' % (path, i))
    elif x != y:
        yield path, x, y


def short(value):
    text = json.dumps(value)
    return text if len(text) <= 300 else text[:300] + ' ...'


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    texts = [open(path, 'rb').read() for path in sys.argv[1:]]
    ref, out = map(json.loads, texts)
    cone = 'summands' in ref
    sources = [json.dumps(x.pop('source', None)).encode() for x in (ref, out)] if cone else []
    count = 0
    for path, x, y in differences(ref, out):
        count += 1
        if count > SHOWN:
            print('... and more differences')
            break
        print('%s\n  reference: %s\n  output:    %s' % (path, short(x), short(y)))
    if count:
        sys.exit('DIFFERENT: %s, %s' % tuple(sys.argv[1:]))
    note = ''
    if cone:
        same = texts[0].replace(sources[0], b'', 1) == texts[1].replace(sources[1], b'', 1)
        note = ' (%s bytes up to `source`)' % ('the same' if same else 'not the same')
        note = ' in all fields but `source`' + note
    print('EQUAL%s: %s, %s' % (note, sys.argv[1], sys.argv[2]))


if __name__ == '__main__':
    main()
