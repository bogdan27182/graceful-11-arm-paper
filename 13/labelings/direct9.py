"""Check actual hub-zero labelings on the complement of the finite C search."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys


def bank(path):
    checked = set()
    for line in path.read_text().splitlines():
        flag, size, *data = line.split()
        n = int(size)
        assert flag == 'Z' and n == 9
        arms = tuple(map(int, data[:n]))
        assert len(arms) == n and arms == tuple(sorted(arms)) and 2 <= arms[0] <= arms[-1] <= 24
        assert arms not in checked
        labels = list(map(int, data[n:]))
        permitted = list(range(1, 1 + sum(arms)))
        assert sorted(labels) == permitted
        differences = []
        vertices = iter(labels)
        for length in arms:
            last = 0
            for _ in range(length):
                vertex = next(vertices)
                differences.append(abs(vertex - last))
                last = vertex
        assert sorted(differences) == permitted
        checked.add(arms)
    return checked


def prefixes():
    assert __debug__
    checked = bank(Path(__file__).with_name('prefixes.txt'))
    expected = set()
    for bits in product((0, 1), repeat=9):
        # Below the first long arm, successive lengths increase by
        # zero or one. Any larger gap exceeds the minimum prefix.
        a = [2 + bits[0]]
        for p in bits[1:-1]:
            a.append(a[-1] + (a[-1] % 2 != p))
        assert a[-1] <= 12
        a.append(13 if bits[-1] else 14)
        expected.add(tuple(a))
    assert checked == expected and len(checked) == 512
    return checked


def check(lines):
    assert __debug__
    labels = bank(Path(__file__).with_name('selected.txt'))
    assert labels == {(2,)*8+(17,), (2,)*8+(18,), (4,)*8+(22,)}
    seen = set()
    for line in lines:
        x = tuple(map(int, line.split()))
        assert len(x) == 12 and x == tuple(sorted(x)) and 2 <= x[0] <= x[-1] <= 24
        assert x not in seen
        assert any(Counter(y) <= Counter(x) for y in labels), x
        seen.add(x)
    assert len(seen) == 4
    print('Three checked labelings cover all four remaining lists.')


if __name__ == '__main__':
    print(len(prefixes()), 'minimum prefixes with verified hub-zero labelings')
    if sys.argv[1:] == ['--selection']:
        check(sys.stdin)
    else:
        assert len(sys.argv) == 1
