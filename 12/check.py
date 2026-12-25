"""Check the computer part for spiders with twelve legs. See README.md."""
import argparse
import csv
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")
from rules import Reference
from short import MISSING

HERE = Path(__file__).resolve().parent
NATIVE = HERE / 'native'
WORDS = [f'{i:012b}' for i in range(4096)]
EXAMPLES = ['000000000000', '000000000001', '011100110000']
SPECIAL = ['seven-short', 'six', 'select', 'twos', 'double']


def index():
    with (HERE / 'coverage.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    assert [r['word'] for r in rows] == WORDS
    assert sum(int(r['leaves']) for r in rows) == 79_745_484
    assert sum(int(r['recipes']) for r in rows) == 4_107_642
    return dict(zip(WORDS, rows, strict=True))


def patterns(words):
    wanted = set(words)
    assert wanted and wanted <= set(WORDS)
    for tag in sorted({w[:4] for w in wanted}):
        with lzma.open(HERE / 'patterns' / (tag+'.jsonl.xz'), 'rt') as f:
            for i, line in zip(range(256), f, strict=True):
                w = tag + f'{i:08b}'
                if w in wanted:
                    doc = json.loads(line)
                    assert doc['pattern'] == w
                    yield w, doc


def mask(ids):
    return sum(1 << i for i in ids)


def numeric(w, rules):
    """Translate the recipes into the native reader's integer format."""
    missing = [v for group in MISSING.values() for v in group]
    yield w
    yield str(len(missing))
    for row in missing:
        yield ' '.join(map(str, row))
    yield str(len(rules))
    for r in rules:
        if len(r) == 1:
            kind = r[0]
            if kind == 'twos':
                assert w[:6] == '000000'
            if kind == 'double':
                assert w[:6].count('1') + max(0, w[6:].count('1') - 4) <= 1
            yield str(3 + SPECIAL.index(kind))
            continue
        if r[0] == 'word8':
            _, ids, lengths, labels = r
            assert len(ids) == len(set(ids)) == len(lengths) == 8 and ids == sorted(ids)
            assert all(0 <= i < 12 and 2 <= x <= 100000 and x%2 == int(w[i])
                       for i, x in zip(ids, lengths))
            # The reference checker also verifies the explicit labeling.
            Reference(w).region(r)
            fields = [8, mask(ids), *lengths]
        else:
            outer, core, tail, *rest = r
            assert sorted(outer + core + tail) == list(range(12))
            assert 4 <= len(outer) <= 6 and 1 <= len(core) <= 7
            assert sorted(outer) == outer and sorted(core) == core
            n = len(tail)
            assert 1 <= n <= 7
            fields = [0, mask(outer), mask(core), n, *tail]
            if len(rest) == 1:
                assert n == 2 and tail == sorted(tail)
                fields[0] = 1 + ['pair', 'pieces'].index(rest[0])
            else:
                ranks, order, high = rest
                assert len(ranks) == len(order) == len(high) == n
                assert sorted(order) == list(range(n)) and set(high) <= {0, 1}
                a = ranks.count(-1)
                assert sorted(ranks) == [-1]*a + list(range(n-a))
                fields.extend(ranks + order + high)
        assert all(type(v) is int for v in fields)
        yield ' '.join(map(str, fields))


def leaves(events, count):
    """Every split replaces exactly one live path by its two integer halves."""
    live = {'': []}
    for op, path, data in events:
        rows = live.pop(path)
        if op == 'split':
            assert len(path) < 80 and len(data) == 13
            assert all(type(x) is int and abs(x) <= 100000 for x in data)
            live[path+'1'] = rows + [data]
            live[path+'0'] = rows + [[-1-data[0]] + [-v for v in data[1:]]]
        else:
            assert op == 'leaf' and 1 <= len(data) <= 60 and len(set(data)) == len(data)
            assert all(type(i) is int and 0 <= i < count for i in data)
            yield rows, data
    assert not live, f'{len(live)} unaccounted paths'


def check_rules(words, table):
    total = cases = patterns_read = 0
    for w, doc in patterns(words):
        n = len(doc['rules'])
        assert n == int(table[w]['recipes'])
        for _ in numeric(w, doc['rules']):
            pass
        assert ('cases' in doc) == (w in EXAMPLES)
        if 'cases' in doc:
            m = sum(1 for _ in leaves(doc['cases'], n))
            assert m == int(table[w]['leaves'])
            cases += m
        total += n
        patterns_read += 1
    assert patterns_read == len(set(words))
    print(patterns_read, 'patterns,', total, 'recipes,', cases, 'leaves in the included trees')


def original(root, w, row, rules):
    """Read one case tree from the separate original run, if supplied."""
    pilot = root / 'twelve' / 'unbounded'
    if w in (pilot / 'ctest' / 'words.txt').read_text().split():
        with tarfile.open(pilot / 'hour-results.tar.gz') as f:
            src = f.extractfile('finished/expanded/'+w+'.json').read()
        log = subprocess.check_output(['tar','-xOf',pilot/'purec/pilot.tar.zst','journals/'+w+'.jsonl'])
    else:
        folder = root / 'data' / 'verified' / w
        src = (folder / (w+'.json')).read_bytes()
        log = subprocess.check_output(['zstd','-dcq', folder / 'journal.zst'])
    assert hashlib.sha256(src).hexdigest() == row['checkpoint_sha256']
    assert hashlib.sha256(log).hexdigest() == row['journal_sha256']
    stored = json.loads(src)['rules']
    records = iter(map(json.loads, log.splitlines()))
    assert next(records) == ['start', w, len(stored)]
    for event in records:
        if event[0] == 'add':
            stored.append(event[3])
        elif event[0] == 'end':
            assert next(records, None) is None and event[1]['open'] == 0
            assert stored == rules
            return
        else:
            assert event[0] in ('split','leaf')
            yield event
    raise ValueError('missing final record')


def cover(w, rules, events, expected):
    header = ('\n'.join(numeric(w, rules)) + '\n').encode()
    text = subprocess.check_output([NATIVE/'formulas'], input=header).decode().splitlines()
    ref = Reference(w)
    tag, count, *domain = text[0].split()
    assert tag == w and int(count) == len(rules)
    assert list(map(int, domain)) == [v for row in ref.domain for v in row]
    for recipe, line in zip(rules, text[1:], strict=True):
        assert ref.region(recipe) == ref.decode(line), (w, recipe)
    ref.supply.cache_clear()
    ref.atom.cache_clear()
    checked = 0
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / 'proof'
        cases = leaves(events, len(rules))
        from itertools import islice
        while group := list(islice(cases, 256)):
            lines = [str(len(group))]
            for rows, ids in group:
                lines.append(' '.join(map(str, [len(rows), len(ids), *ids])))
                lines.extend(' '.join(map(str, row)) for row in rows)
            data = header + ('\n'.join(lines)+'\n').encode()
            subprocess.run([NATIVE/'bench', '5000', proof], input=data, check=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            reply = subprocess.check_output([NATIVE/'verify', proof], input=data).decode()
            n = len(group)
            assert reply.startswith(f'{w} {n} checked {n} proofs 0 witnesses 0 open ')
            checked += n
    assert checked == expected
    print(w, len(rules), 'formulas matched,', checked, 'leaves verified, 0 open', flush=True)


def emit_smt(w, rules):
    """One exact integer feasibility question, independent of any case tree."""
    def number(x):
        return str(x) if x >= 0 else f'(- {-x})'
    def atom(row):
        terms = [number(row[0])]
        terms.extend(f'(* {number(v)} h{i})' for i, v in enumerate(row[1:], 1) if v)
        value = terms[0] if len(terms) == 1 else '(+ ' + ' '.join(terms) + ')'
        return '(>= ' + value + ' 0)'
    def logical(op, terms):
        if not terms:
            return 'true' if op == 'and' else 'false'
        return terms[0] if len(terms) == 1 else '(' + op + ' ' + ' '.join(terms) + ')'
    ref = Reference(w)
    print('; Twelve legs, sorted lengths, parity', w)
    print('(set-logic QF_LIA)')
    for i in range(1,13):
        print(f'(declare-const h{i} Int)')
    for row in ref.domain:
        print('(assert ' + atom(row) + ')')
    for r in rules:
        clauses = [logical('or', [atom(a) for a in sorted(c)]) for c in ref.region(r)]
        print('(assert (not ' + logical('and', sorted(clauses)) + '))')
    print('(check-sat)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['rules','cover','smt'])
    parser.add_argument('words', nargs='*')
    parser.add_argument('--records', type=Path, help='root of the original twelve-leg proof records')
    args = parser.parse_args()
    words = args.words
    if not words and args.command == 'cover':
        words = EXAMPLES
    elif (not words or words == ['all']) and args.command != 'smt':
        words = WORDS
    if not words or not set(words) <= set(WORDS):
        parser.error('specify twelve-bit words')
    table = index()
    if args.command == 'rules':
        check_rules(words, table)
    elif args.command == 'smt':
        if len(words) != 1:
            parser.error('smt takes exactly one word')
        w, doc = next(patterns(words))
        assert len(doc['rules']) == int(table[w]['recipes'])
        emit_smt(w, doc['rules'])
    else:
        if not args.records and not set(words) <= set(EXAMPLES):
            parser.error('for other words supply --records, or use smt WORD to omit the case tree')
        subprocess.run(['make', '-s', '-C', NATIVE], check=True)
        for w, doc in patterns(words):
            rules = doc['rules']
            assert len(rules) == int(table[w]['recipes'])
            events = original(args.records,w,table[w],rules) if args.records else doc['cases']
            cover(w, rules, events, int(table[w]['leaves']))


if __name__ == '__main__':
    main()
