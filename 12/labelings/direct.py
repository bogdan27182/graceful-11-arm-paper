"""Small twelve-arm lists, using the checked four-arm and eight-arm tables.

The selection checker proves the separate premise that every eight lengths
from 2 to 12 have a hub-zero labeling. This file checks the complement of
the four-arm table and every labeling needed for that complement.
"""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
from short import BANK

if not __debug__:
    raise RuntimeError("Enable assertions")


def complement():
    # A list of size k+1 avoids BANK precisely if every deletion avoids BANK.
    bad = set(combinations_with_replacement(range(2, 13), 4)) - BANK
    assert len(BANK) == 926 and len(bad) == 75
    for k in range(4, 12):
        # Deleting the last position leaves u. Check every other deletion.
        bad = {u + (x,) for u in bad for x in range(u[-1], 13)
               if all(u[:i] + u[i+1:] + (x,) in bad for i in range(k))}
    return bad


def verify(text, required):
    todo = required.copy()
    for line in text.splitlines():
        tag, n, *values = line.split()
        assert (tag, n) == ('Z', '12')
        lengths = tuple(map(int, values[:12]))
        todo.remove(lengths)
        labels = list(map(int, values[12:]))
        expected = list(range(1, sum(lengths) + 1))
        assert sorted(labels) == expected
        at = iter(labels)
        diffs = []
        for length in lengths:
            last = 0
            for _ in range(length):
                vertex = next(at)
                diffs.append(abs(vertex - last))
                last = vertex
        assert sorted(diffs) == expected
    assert not todo


if __name__ == '__main__':
    bad = complement()
    assert len(bad) == 439
    verify(Path(__file__).with_name('direct12.txt').read_text(), bad)
    total = comb(22, 12)
    print(total, 'lists,', total - len(bad), 'with a supplied four,',
          len(bad), 'explicit hub-zero labelings checked')
