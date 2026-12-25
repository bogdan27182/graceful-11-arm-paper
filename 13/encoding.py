"""Encode documented rules and leaf obligations for the C programs."""

def initial(word):
    # Both use k-2 of the shortest arms and two of the last six.
    prefix = word[:-6].count('1')
    extra = max(0, word[-6:].count('1') - 4)
    rules = [['prefix']]
    if prefix + extra <= 1:
        rules.append(['double'])
    elif prefix == 0:
        rules.append(['twos'])
    return rules


def pack(word, rules):
    lines = [word, str(len(rules))]
    for recipe in rules:
        if recipe in (['twos'], ['double'], ['prefix']):
            assert recipe in initial(word)
            lines.append({'twos': '3', 'double': '4', 'prefix': '5'}[recipe[0]])
            continue
        outer, core, order, *rest = recipe
        assert sorted(outer + core + order) == list(range(len(word)))
        assert sorted(outer) == outer and sorted(core) == core
        kind = (7 if len(rest)==4 else 6) if rest[0]=='split' else 1 if rest == ['pair'] else 2 if rest == ['pieces'] else 0
        data = [kind, sum(1 << i for i in outer), sum(1 << i for i in core),
                len(order), *order]
        if kind in (6,7):
            _,perm,high,*fixed=rest
            assert len(fixed)<=1 and (not fixed or 1<=fixed[0]<=10000)
            assert len(perm)==len(order)+1 and len(high)==len(order)
            data.extend(perm+high+fixed)
        if not kind:
            ranks, perm, high = rest
            assert len(ranks) == len(perm) == len(high) == len(order)
            data.extend(ranks + perm + high)
        assert all(type(i) is int for i in data)
        lines.append(' '.join(map(str, data)))
    return '\n'.join(lines) + '\n'


def tasks(leaves):
    lines = [str(len(leaves))]
    for rows, ids in leaves:
        lines.append(' '.join(map(str, [len(rows), len(ids), *ids])))
        lines.extend(' '.join(map(str, row)) for row in rows)
    return '\n'.join(lines) + '\n'
