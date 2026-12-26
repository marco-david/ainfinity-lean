#!/usr/bin/env python3
"""How much a part of a cone of cubes in chunks loads, for different sizes of the chunks.

    python3 -I scripts/study/chunk_loads.py DIR [--min-bits 3] [--max-bits T1]
        [--rows-bits P] [--group G] [--parts-per-module M] [--save FILE]

`DIR` is a folder of `klrw_gen cone --chunks DIR --chunk-bits T0` (`index.json` and the files of
the chunks), or a file that an earlier run wrote with `--save`.  Every chunk file is read once,
and only the source, the target and the number of terms of each component are kept.

For every `T` from `--max-bits` (default `T0`) down to `--min-bits` the components are divided
again as `scripts/klrw_cone_chunks.py` does it with labels for `2^T` summands: the label of the
summand `a` is `a >> T`, and the components that start at the summands of a label are in one
chunk (those inside the cube) or two.  A part tests the rows of one label and loads the chunks of
this label and of the labels of all targets of its rows.  With `--rows-bits P` a part tests `2^P`
rows that follow each other, for the `T` up to `P`; `klrw_cone_chunks.py` has no such option.

For every `T` and every cube the program prints the numbers of chunks and of parts with rows, and
over these parts the minimum, median, mean, ninth decile, maximum and sum of

* `chunks`, `comps`, `terms`: the chunks that a part loads, their components and their terms;
* `need comps`, `need terms`: the components that start at the targets of the rows of the part,
  each target counted once, and their terms.  Together with its own rows (`own terms`) this is
  what the part uses of the components that it loads.

With `--group G` it also prints the number of data modules that a module imports, for
`--data-group G` and `--parts-per-module M` (default 1), where the parts with the leading maps of
the cubes are left out.

The two cubes of `E6 w1` (4.9 million components in 3.8 GB of JSON) take a few minutes and 1 GB
of memory.  Standard library only.
"""
import argparse
import json
import os
import sys
from array import array


def read_folder(folder):
    """The sizes of the blocks, the label bits and the components `(source, target, number of
    terms)` of a folder, as three arrays, in the order of the sources."""
    with open(os.path.join(folder, 'index.json')) as f:
        index = json.load(f)
    if index['label_bits'] is None:
        sys.exit('chunk_loads: the labels of this folder are degrees, not ranges of summands')
    sizes = [blk['size'] for blk in index['blocks']]
    rows = [[] for _ in range(sum(sizes))]
    for chunk in index['chunks']:
        with open(os.path.join(folder, chunk['file'])) as f:
            data = json.load(f)['differential']
        if len(data) != chunk['components']:
            sys.exit('chunk_loads: the index is wrong about ' + chunk['file'])
        terms = 0
        for x in data:
            # one number for a component: the target and the number of terms
            rows[x['src']].append((x['tgt'] << 24) | len(x['element']))
            terms += len(x['element'])
        if terms != chunk['terms']:
            sys.exit('chunk_loads: the index is wrong about the terms of ' + chunk['file'])
    start, tgt, terms = array('q', [0]), array('q'), array('q')
    for row in rows:
        for x in row:
            tgt.append(x >> 24)
            terms.append(x & 0xffffff)
        start.append(len(tgt))
    return sizes, index['label_bits'], start, tgt, terms


def save(path, data):
    sizes, bits, *arrays = data
    with open(path, 'wb') as f:
        f.write((json.dumps([sizes, bits] + [len(a) for a in arrays]) + '\n').encode())
        for a in arrays:
            a.tofile(f)


def load(path):
    with open(path, 'rb') as f:
        sizes, bits, *lengths = json.loads(f.readline())
        arrays = [array('q') for _ in lengths]
        for a, n in zip(arrays, lengths):
            a.fromfile(f, n)
    return [sizes, bits] + arrays


def summary(values):
    """Minimum, median, mean, ninth decile, maximum and sum."""
    v = sorted(values)
    return v[0], v[len(v) // 2], sum(v) / len(v), v[int(len(v) * .9)], v[-1], sum(v)


def study(data, bits, row_bits, group, per_module):
    """Print the table for chunks of `2^bits` summands and parts of `2^row_bits` rows."""
    sizes, _, start, tgt, terms = data
    block = [k for k, n in enumerate(sizes) for _ in range(n)]
    count = len(block)
    # for every summand its components and terms, for every label those of its chunks
    out_terms = [sum(terms[start[a]:start[a + 1]]) for a in range(count)]
    labels = ((count - 1) >> bits) + 1
    comps_of, terms_of, chunks_of = [0] * labels, [0] * labels, [0] * labels
    for l in range(labels):
        lo, hi = l << bits, min((l + 1) << bits, count)
        if block[lo] != block[hi - 1]:
            sys.exit('chunk_loads: a range of %d summands has two cubes' % 2 ** bits)
        comps_of[l] = start[hi] - start[lo]
        terms_of[l] = sum(out_terms[lo:hi])
        chunks_of[l] = len({block[b] == block[lo] for b in tgt[start[lo]:start[hi]]})
    rows, imports, first, chunks = [], [], 0, []
    for k, size in enumerate(sizes):
        chunks.append(sum(chunks_of[first >> bits:(first + size) >> bits]))
        stats = []
        for lo in range(first, first + size, 2 ** row_bits):
            hi = min(lo + 2 ** row_bits, first + size)
            targets = set(tgt[start[lo]:start[hi]])
            some = {b >> bits for b in targets}.union(range(lo >> bits, ((hi - 1) >> bits) + 1))
            stats.append((
                sum(chunks_of[l] for l in some), sum(comps_of[l] for l in some),
                sum(terms_of[l] for l in some), sum(start[b + 1] - start[b] for b in targets),
                sum(out_terms[b] for b in targets), sum(out_terms[lo:hi])))
            imports.append({l // group for l in some if chunks_of[l]} if group else ())
        rows.append(stats)
        first += size
    print('\nT = %d: %d summands in a label, %d rows in a part; %d chunks, %d parts with rows' % (
        bits, 2 ** bits, 2 ** row_bits, sum(chunks), sum(map(len, rows))))
    line = '%5s %7s %7s  %-10s' + ' %11s' * 5 + ' %13s'
    print(line % ('cube', 'chunks', 'parts', 'of a part', 'min', 'median', 'mean', '90%', 'max',
                  'sum'))
    names = 'chunks', 'comps', 'terms', 'need comps', 'need terms', 'own terms'
    for k, stats in enumerate(rows):
        for i, name in enumerate(names):
            head = (k, chunks[k], len(stats)) if i == 0 else ('', '', '')
            print(line % (*head, name, *('%.0f' % x for x in summary(s[i] for s in stats))))
    if group:
        unions = [len(set().union(*imports[i:i + per_module]))
                  for i in range(0, len(imports), per_module)]
        print('data modules (G = %d) that a module of %d parts imports: '
              'min %d, median %d, mean %.0f, 90%% %d, max %d' % (
                  (group, per_module) + summary(unions)[:5]))
    sys.stdout.flush()


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('data', help='a folder of klrw_gen cone --chunks, or a file of --save')
    ap.add_argument('--min-bits', type=int, default=3, help='the smallest T (default: 3)')
    ap.add_argument('--max-bits', type=int, help='the largest T (default: that of the folder)')
    ap.add_argument('--rows-bits', type=int, metavar='P',
                    help='parts of 2^P rows (default: 2^T, the rows of one label)')
    ap.add_argument('--group', type=int, default=0, metavar='G',
                    help='count the data modules of G labels that a module imports')
    ap.add_argument('--parts-per-module', type=int, default=1, metavar='M')
    ap.add_argument('--save', metavar='FILE', help='write what was read to a small file')
    args = ap.parse_args()
    data = read_folder(args.data) if os.path.isdir(args.data) else load(args.data)
    if args.save:
        save(args.save, data)
    print('%d cubes, %d summands, %d components, %d terms' % (
        len(data[0]), sum(data[0]), len(data[3]), sum(data[4])))
    for bits in range(args.max_bits or data[1], args.min_bits - 1, -1):
        study(data, bits, max(bits, args.rows_bits or 0), args.group, args.parts_per_module)


if __name__ == '__main__':
    main()
