"""Checks the computer part of the proof for eleven legs. Lemma numbers refer to the paper.

  python3 check.py labelings                  every explicit labeling, label by label
  python3 check.py rules                      all 2,048 patterns are there, every recipe is legal, every tree of cases is complete
  python3 check.py cover [-p N] all           the rules of each pattern cover all lists with a leg longer than 60 (needs: pip install z3-solver)
  python3 check.py cover 11000100100 ...      the same for some patterns
  python3 check.py tables [-p N]              Lemma 5.4: builds and checks every labeling of the two tables, and tests that no case is missing
  python3 check.py short FILE                 every list left over by short_legs/short_legs has an explicit labeling

Options of cover: -s SECONDS for one question (default 7200), --control also drops one rule and expects a gap,
--log FILE keeps the results, so that a stopped run goes on where it was. The exit code is 0 only if everything was confirmed."""
import argparse, collections, functools, glob, itertools, json, lzma, multiprocessing, os, sys, time
from rules import Rule, N, G

HERE = os.path.dirname(os.path.abspath(__file__)) + '/'
LMAX = 60
ALL = [''.join(p) for p in itertools.product('01', repeat=N)]

# ---- explicit labelings ----------------------------------------------------------------------------------------------------
def read_labelings(line):
    """'O n a_1..a_n k labels': offset k. 'D n a_1..a_n d labels': an alpha-labeling with hub label K-d. Labels leg by leg, from the hub outwards"""
    t = line.split(); n = int(t[1]); v = list(map(int, t[2:])); a, x, w = v[:n], v[n], v[n + 1:]; m, K = sum(a), sum(y // 2 for y in a)
    hub = 0 if t[0] == 'O' else K - x; want = range(x + 1, x + m + 1) if t[0] == 'O' else [y for y in range(m + 1) if y != hub]
    edges, i = [], 0
    for length in a:
        edges += zip([hub] + w[i:i + length - 1], w[i:i + length]); i += length
    assert t[0] in 'OD' and sorted(w) == list(want) and sorted(abs(p - q) for p, q in edges) == list(range(1, m + 1)), line
    if t[0] == 'D': assert all((p <= K) != (q <= K) for p, q in edges), line
    return t[0], tuple(sorted(a)), x, K

@functools.lru_cache(None)
def labelings():
    known = set(); count = 0
    for name in ('small.txt', 'more_supplied.txt', 'hub_zero.txt'):
        for line in open(HERE + 'labelings/' + name):
            kind, a, x, K = read_labelings(line); count += 1
            if kind == 'O': known.add(('offset', a, x))
            elif x == K: known.add(('supplied', a))
    return known, count

# ---- rules and covering ----------------------------------------------------------------------------------------------------
@functools.lru_cache(2)
def block(prefix): return {json.loads(line)['pattern']: line for line in lzma.open(f'{HERE}patterns/{prefix}.jsonl.xz', 'rt')}

@functools.lru_cache(2)
def load(w):
    data = json.loads(block(w[:3])[w]); parity = list(map(int, w)); assert data['pattern'] == w
    rules = [Rule(r, parity, labelings()[0]) for r in data['rules']]; cases = data.get('cases')
    if cases:
        assert complete(cases, 0), 'the tree of cases of ' + w + ' is not complete'
        assert all(0 <= i < len(rules) for c in cases for i in c['use'])
    return rules, cases

def complete(cases, depth):
    """the cases below one node: one case that ends here, or both sides of one split, f >= 0 and f < 0"""
    if len(cases) == 1 and len(cases[0]['path']) == depth: return True
    if not cases or any(len(c['path']) <= depth for c in cases): return False
    f = cases[0]['path'][depth][0]; sides = [[c for c in cases if c['path'][depth] == [f, s]] for s in (1, 0)]
    return len(f) == N + 1 and all(type(x) is int for x in f) and sum(map(len, sides)) == len(cases) and all(complete(s, depth + 1) for s in sides)

def question(task):
    """is there a list, with a leg longer than 60, in this case and outside the rules named for it? 'unsat' means no"""
    import z3
    w, number, seconds, control = task; rules, cases = load(w); p = list(map(int, w)); x = [z3.Int(f'h{i}') for i in range(1, N + 1)]
    form = lambda f: f[0] + z3.Sum([c * y for c, y in zip(f[1:], x) if c]); length = [2 * y + q for y, q in zip(x, p)]
    use, path = (rules, []) if cases is None else ([rules[i] for i in cases[number]['use']], cases[number]['path'])
    base = [length[0] >= 2, length[-1] > LMAX] + [a <= b for a, b in zip(length, length[1:])] + [form(f) >= 0 if side else form(f) < 0 for f, side in path]
    outside = [z3.Or([form(f) < 0 for f in r.ge] + [form(f) == 0 for f in r.ne]) for r in use]; answers = []
    for rest in (outside, outside[:-1]) if control else (outside,):
        start = time.time(); limit = min(600, seconds); seed = 0; answer = z3.unknown
        while answer == z3.unknown and time.time() - start < seconds:                              # start again with another random seed
            s = z3.SolverFor('QF_LIA'); s.set('random_seed', seed); s.set('timeout', int(1000 * max(1, min(limit, seconds - (time.time() - start))))); s.add(base + rest)
            answer = s.check(); seed += 1; limit *= 1.5
        answers.append(str(answer))
    return w, answers

def cover(args):
    words = ALL if args.what == ['all'] else args.what; done = set(); start = time.time(); bad = []
    if args.log and os.path.exists(args.log): done = {l.split()[0] for l in open(args.log) if l.split()[1:2] == ['OK']}
    words = [w for w in words if w not in done]; log = open(args.log, 'a') if args.log else None; left = {}; result = collections.defaultdict(list)
    def tasks():
        for w in words:
            cases = load(w)[1]; n = len(cases) if cases else 1; left[w] = n
            for i in range(n): yield w, i, args.seconds, args.control and (not cases or i % max(1, n // 40) == 0)
    with multiprocessing.get_context('fork').Pool(args.procs) as pool:
        for w, answers in pool.imap(question, tasks(), chunksize=1 if len(words) > 1 else 4):
            result[w].append(answers); left[w] -= 1
            if left[w]: continue
            R = result.pop(w); gaps = sum(a[1] == 'sat' for a in R if len(a) > 1); wrong = [a[0] for a in R if a[0] != 'unsat']; ok = not wrong and (not args.control or gaps > 0)
            text = f"{w} {'OK' if ok else 'NOT CONFIRMED'} rules {len(load(w)[0])} cases {len(R)}" + (f' unconfirmed {wrong[:3]}' if wrong else '') + (f' gaps found by the control {gaps}' if args.control else '') + f' {time.time() - start:.0f}s'
            print(text, flush=True); bad += [] if ok else [w]
            if log: print(text, file=log, flush=True)
    print(f'confirmed {len(words) - len(bad)} of {len(words)} patterns' + (f', {len(done)} were confirmed before' if done else ''), 'NOT CONFIRMED: ' + ' '.join(bad) if bad else ''); return not bad

def count_rules(w):
    try: rules, cases = load(w); return w, len(rules), len(cases or [])
    except Exception as e: return w, None, repr(e)[:200]

def check_rules(args):
    with multiprocessing.get_context('fork').Pool(args.procs) as pool: R = pool.map(count_rules, ALL, chunksize=32)
    bad = [r for r in R if not r[1]]; print('patterns', len(R) - len(bad), 'rules', sum(r[1] or 0 for r in R), 'patterns with cases', sum(bool(r[1] and r[2]) for r in R), 'cases', sum(r[2] for r in R if r[1]), 'bad', bad[:3]); return not bad

# ---- the tables of Lemma 5.4 -----------------------------------------------------------------------------------------------
def zigzag(n): return [i // 2 if i % 2 == 0 else n - 1 - i // 2 for i in range(n)]

@functools.lru_cache(None)
def alternating(n, f):
    """Theorem 2.3(2) on 0..n-1, start f in the lower block of ceil(n/2) labels; None for the excluded start"""
    cut = (n - 1) // 2; assert 0 <= f <= cut
    if f > cut - f: w = alternating(n, cut - f); return w and tuple(cut - x if x <= cut else n + cut - x for x in w)
    if f == 0: return tuple(zigzag(n))
    if n == 4 * f + 1: return None
    if n == 4 * f + 2:
        p = zigzag(n // 2)[::-1]; return tuple([x + (i % 2) * (n // 2) for i, x in enumerate(p)] + [x + (1 - i % 2) * (n // 2) for i, x in enumerate(p)][::-1])
    lo, hi = f + 1, (n - 2 * f - 1) // 2; r = min(max(n // 4, lo), hi)
    if n - 2 * r == 4 * f + 1: r += 1 if r < hi else -1
    return tuple([x if x < r else x + n - 2 * r for x in alternating(2 * r, f)] + [x + r for x in alternating(n - 2 * r, f)])

def any_path(n, x):                                  # Theorem 2.3(1) on 0..n-1
    w = alternating(n, x) if x <= (n - 1) // 2 else None
    if w is None and n - 1 - x <= (n - 1) // 2: w = alternating(n, n - 1 - x); w = w and tuple(n - 1 - y for y in w)
    if w is None: z = zigzag(n); s = (n - 1) // 4; w = z[2 * s + 1:] + z[:2 * s + 1]; w = w if w[0] == x else [n - 1 - y for y in w]
    return w

def build(c, e, k, steps):
    """the labeling of S(c,e) with offset k that takes the given numbers of labels, alternately from both ends of the free interval"""
    a, R, end, word = 0, c + e, [-k, -k], [[], []]
    for t, (leg, n) in enumerate(steps):
        x = end[leg]; y = x + R if x <= a else x - R; n, small = abs(n), n < 0; assert a < y <= a + R
        if t == len(steps) - 1: assert n == R; w = [a + 1 + z for z in any_path(n, y - a - 1)]; low = n
        else:
            start_low = (x <= a) == small; large = (n + 1) // 2; low = large if start_low else n - large; high = n - low
            if start_low: w = alternating(n, y - a - 1)
            else: w = tuple(n - 1 - z for z in alternating(n, a + R - y))
            w = [a + 1 + z if z < low else a + R - high + 1 + z - low for z in w]
        assert w[0] == y; word[leg] += w; end[leg] = w[-1]; a += low; R -= n
    return [[x + k for x in w] for w in word]

def table_part(lines):
    out = []
    for line in lines:
        t = line.split()
        if t[0] == 'NONE': continue
        c, e, k, *s = map(int, t); W = build(c, e, k, list(zip(s[::2], s[1::2]))); m = c + e
        assert (len(W[0]), len(W[1])) == (c, e) and sorted(W[0] + W[1]) == list(range(k + 1, k + m + 1)) and sorted(abs(p - q) for w in W for p, q in zip([0] + w, w)) == list(range(1, m + 1)), line
        out.append((c, e, k))
    return out

def long_lemma(c, e, k): return (c >= 11 or c % 4 != 1) and c >= 6 and 4 * k <= e + c // 2 - 3 and k <= e - 2 * (c // 2) - 3 * ((c + 1) // 2) - 7   # Lemma 5.2

def tables(args):
    have = [set(), set()]
    for part, name in enumerate(('pairs_10_to_220.txt.xz', 'pairs_6_to_60.txt.xz')):
        with multiprocessing.get_context('fork').Pool(args.procs) as pool:
            for out in pool.imap_unordered(table_part, iter(lambda f=lzma.open(HERE + 'tables/' + name, 'rt'): list(itertools.islice(f, 2000)), [])) if args.all else (): have[part].update(out)
            if not args.all:                         # quick look: every 200th block
                F = lzma.open(HERE + 'tables/' + name, 'rt'); take = [b for i, b in enumerate(iter(lambda: list(itertools.islice(F, 500)), [])) if i % 200 == 0]
                print(name, 'labelings checked', sum(map(len, pool.map(table_part, take))), '(sample)')
    if not args.all: return True
    missing = []; n = 0
    for c in range(12, 221):
        for k in range(c // 2 - 1, c + 25):
            for e in range(max(c + 8, 4 * k + 2 - c), 12 * c + 400):                               # beyond this Lemma 5.2 holds
                if long_lemma(c, e, k): break
                n += 1; missing += [] if (c, e, k) in have[0] else [(1, c, e, k)]
    for c in range(10, 61):
        for k in range(c):
            for e in range(c, 12 * c + 400):
                if long_lemma(c, e, k): break
                if e >= 3 * c + 6 or any(k <= c // 2 + D and e >= c + 4 * D + g for D, g in G.items()): n += 1; missing += [] if (c, e, k) in have[1] | have[0] else [(2, c, e, k)]
    print('labelings built and checked', *map(len, have), '| cases of Lemma 5.4 below the range of Lemma 5.2:', n, '| missing', len(missing), missing[:5]); return not missing

# ---- legs up to 60 ---------------------------------------------------------------------------------------------------------
def short(args):
    known = labelings()[0]; left = [tuple(map(int, l.split())) for l in open(args.what[0])]; missing = [a for a in left if ('offset', a, 0) not in known]
    print('lists left over', len(left), 'without an explicit labeling', len(missing), missing[:3]); return not missing

if __name__ == '__main__':
    A = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    A.add_argument('command', choices=['labelings', 'rules', 'cover', 'tables', 'short']); A.add_argument('what', nargs='*'); A.add_argument('-p', dest='procs', type=int, default=os.cpu_count())
    A.add_argument('-s', dest='seconds', type=float, default=7200); A.add_argument('--control', action='store_true'); A.add_argument('--log'); A.add_argument('--sample', dest='all', action='store_false', help='tables: only a small sample')
    args = A.parse_args()
    if args.command == 'labelings': print('labelings checked', labelings()[1]); ok = True
    else: ok = dict(rules=check_rules, cover=cover, tables=tables, short=short)[args.command](args)
    sys.exit(0 if ok else 1)
