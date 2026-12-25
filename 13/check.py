"""Read the thirteen-leg index, the four selection proofs and complete case trees."""
import argparse
import csv
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import tempfile
from encoding import initial, pack, tasks
from formulas import audit

if not __debug__:
    raise RuntimeError("Enable Python assertions")

HERE = Path(__file__).resolve().parent
NATIVE = HERE / "native"
EXAMPLE = "1100001000011"
PROJECTIONS = {
    (8, 8): (1775, 11460),
    (8, 9): (26886, 47315),
    (9, 9): (24193, 51056),
    (9, 10): (613106, 198407),
}


def index():
    with (HERE/"coverage.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    assert [r["word"] for r in rows] == [f"{i:013b}" for i in range(8192)]
    assert all(r["open"] == "0" and r["full_replay_utc"] for r in rows)
    facts = []
    for r in rows:
        assert all(len(bytes.fromhex(r[k])) == 32 for k in ("chain_sha256", "receipt_sha256"))
        b, m = int(r["batches"]), int(r["recorded_leaves"])
        assert b >= 0 and 0 < int(r["initial_leaves"]) <= m
        facts.append([r["word"], r["chain_sha256"], b, m])
    digest = hashlib.sha256(json.dumps(facts, separators=(",", ":")).encode())
    assert digest.hexdigest() == "d21dca95a70a92734b3dc607c7821974c46b08fdb946b4e3b07289544e0c7575"
    totals = [sum(int(r[k]) for r in rows) for k in ("initial_leaves", "batches", "recorded_leaves")]
    assert totals == [143078400, 544062, 390551642]
    return {r["word"]: r for r in rows}


def row(word, terms, constant=0):
    """Expand a constant plus an integer linear combination of lengths."""
    a = [constant] + [0]*13
    for i, c in terms.items():
        a[0] += c*int(word[i])
        a[1+i] = 2*c
    return a


def outside(w, width, factor, n):
    # Consecutive sublists among the first n positions, with both endpoints included.
    return [row(w, {j: -factor, j+width-1: 1}, -1) for j in range(n-width+1)]


def restrictions(w, scope):
    if scope is None:
        return []
    if scope == "windows89":
        return [row(w, {7: 1}, -13)] + outside(w, 8, 2, 12) + outside(w, 9, 3, 12)
    assert scope in ("nine2", "ten3")
    return outside(w, 9, 2, 12) + (outside(w, 10, 3, 12) if scope == "ten3" else [])


def cases(events, root, rows, rules):
    """A split consumes one node and creates exactly two children."""
    live = {root: rows}
    stopped = set()
    leaves = []
    for op, path, *data in events:
        assert path in live and path not in stopped
        if op == "split":
            f, = data
            assert len(f) == 14 and len(path) < 144
            assert all(type(v) is int and abs(v) <= 100000 for v in f)
            base = live.pop(path)
            live[path+"1"] = base + [f]
            live[path+"0"] = base + [[-1-f[0], *[-v for v in f[1:]]]]
        elif op == "leaf":
            ids, = data
            assert 0 < len(ids) <= 60 and len(ids) == len(set(ids))
            assert all(type(i) is int and 0 <= i < len(rules) for i in ids)
            leaves.append((live.pop(path), ids))
        elif op == "add":
            rules.append(data[1])
        else:
            assert op == "open"
            stopped.add(path)
    keys = sorted(live, key=lambda p: (p not in stopped, -len(p), p))
    return [(p, live[p]) for p in keys], leaves


def certify(w, rules, leaves, general, arithmetic):
    """Audit the actual C formulas before checking the arithmetic for a batch."""
    if not arithmetic or not leaves:
        return
    suffix = "5" if general else ""
    head = pack(w, rules)
    text = subprocess.check_output([NATIVE/("formulas"+suffix)], input=head, text=True)
    audit(w, rules, text, general)
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp)/"proof"
        for start in range(0, len(leaves), 128):
            group = leaves[start:start+128]
            data = (head + tasks(group)).encode()
            subprocess.run([NATIVE/("bench"+suffix), "15000", proof], input=data, check=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            reply = subprocess.check_output([NATIVE/("verify"+suffix), proof], input=data).decode()
            n = len(group)
            assert reply.startswith(f"{w} {n} checked {n} proofs 0 witnesses 0 open ")


def projection(k, n, arithmetic, only=None):
    """Check that the inner labeling uses exactly k of the first n entries."""
    count = size = 0
    with lzma.open(HERE/"patterns"/f"{k}-of-{n}.jsonl.xz", "rt") as source:
        for i, line in zip(range(1 << n), source, strict=True):
            tag = format(i, f"0{n}b")
            if only is not None and tag != only:
                continue
            doc = json.loads(line)
            assert doc["pattern"] == tag
            w = tag.ljust(13, "0")
            # For k=9 the lower bound x_9 >= 13 is already in the domain.
            rows = [row(w, {7: 1}, -13)] if k == 8 else []
            if n > k:
                rows.extend(outside(w, k, 2, n))
            rows.append(row(w, {0: n-k+2, n-1: -1}))
            assert doc["rows"] == rows
            rules = doc["rules"]
            for r in rules:
                outer, core, tail = r[:3]
                assert sorted(outer+core+tail) == list(range(13))
                assert len(outer) == 13-k and set(range(n, 13)) <= set(outer)
            assert all(e[0] in ("split", "leaf") for e in doc["cases"])
            todo, leaves = cases(doc["cases"], "", rows, rules)
            assert not todo and leaves
            certify(w, rules, leaves, k == 8, arithmetic)
            count += len(leaves)
            size += len(rules)
    assert count and (only is not None or (count, size) == PROJECTIONS[k, n])
    print(f"{k} of {n}, {only or str(1<<n)+' patterns'}, {count} leaves, {size} rules,",
          "arithmetic verified" if arithmetic else "structure only", flush=True)


def unpack(path):
    return subprocess.check_output(["zstd", "-dcq", path])


def read_tree(w, events, path, rows, inherited):
    head = events[0]
    if head[0] == "start":
        assert head == ["start", w, len(inherited)] and path == "" and not rows
    else:
        assert head == ["subtree", w, len(inherited), path]
    assert len(rows) == len(path)
    rules = inherited.copy()
    todo, leaves = cases(events[1:-1], path, rows, rules)
    tag, end = events[-1]
    assert tag == "end" and end["word"] == w
    assert (end["open"], end["leaves"]) == (len(todo), len(leaves))
    assert end["new"] == len(rules) - len(inherited)
    assert end["splits"] + 1 == len(todo) + len(leaves)
    return todo, leaves, rules


def trim(rules):
    # The original continuations retain these indices between batches.
    return rules if len(rules) <= 2200 else rules[:400] + rules[-1800:]


def continuation(w, pending, rules, batch, arithmetic):
    method = batch.get("method", "ordinary")
    scope = batch.get("scope")
    scopes = {"ordinary": (None,), "selection": ("nine2",), "conditioned": ("nine2", "ten3"),
              "supply5": ("ten3",), "deep89": ("windows89",), "clear89": ("windows89",),
              "ancestor89": ("windows89",)}
    assert scope in scopes[method]
    common = restrictions(w, scope)
    general = method == "supply5" or scope == "windows89"
    live = dict(pending)
    assert len(live) == len(pending) > 0
    added = closed = 0

    if method in ("selection", "clear89"):
        # Check the embedded proof of emptiness after the named selection lemma.
        import base64
        for group in batch["ranges" if method == "selection" else "groups"]:
            leaves = [(common + live.pop(p), []) for p in group["paths"]]
            assert leaves
            if arithmetic:
                data = (pack(w, []) + tasks(leaves)).encode()
                assert hashlib.sha256(data).hexdigest() == group["data"]
                with tempfile.TemporaryDirectory() as tmp:
                    proof = Path(tmp)/"proof"
                    proof.write_bytes(base64.b64decode(group["proof"], validate=True))
                    out = subprocess.check_output([NATIVE/"verify", proof], input=data).decode()
                    m = len(leaves)
                    assert out.startswith(f"{w} {m} checked {m} proofs 0 witnesses 0 open ")
            added += len(leaves)
        closed = added
        todo = list(live.items())
    elif method == "ancestor89":
        assert scope == "windows89"
        for group in batch["groups"]:
            prefix, keep = group["prefix"], group["keep"]
            paths = [p for p in live if p.startswith(prefix)]
            assert len(paths) == group["count"] > 0
            k = len(prefix)
            base = live[paths[0]][:k]
            assert len(base) == k and len(set(keep)) == len(keep)
            assert all(type(i) is int and 0 <= i < k for i in keep)
            assert all(live[p][:k] == base for p in paths)
            assert all(len(live[p]) == len(p) for p in paths)
            root = "1"*len(common) + "".join(prefix[i] for i in keep)
            rows = common + [base[i] for i in keep]
            left, leaves, local = read_tree(w, group["events"], root, rows, rules)
            assert not left and len(leaves) == group["leaves"] > 0
            certify(w, local, leaves, general, arithmetic)
            for p in paths:
                del live[p]
            added += len(leaves)
            closed += len(paths)
        todo = list(live.items())
    else:
        assert method in ("ordinary", "conditioned", "supply5", "deep89")
        blocks = batch["blocks"]
        assert 0 < len(blocks) <= len(pending)
        todo = pending[len(blocks):]
        new = []
        # Sibling blocks see the inherited list plus their own additions only.
        # Map their local indices to one list before checking the batch.
        work = []
        for (path, rows), block in zip(pending, blocks):
            bounds = common
            if scope != "windows89" and len(path)+len(common) > 76:
                bounds = []
            n = len(bounds)
            head = "1"*n + path
            left, leaves, local = read_tree(w, block["events"], head, bounds + rows, rules)
            for p, r in left:
                assert p.startswith(head) and r[:n] == bounds
                todo.append((p[n:], r[n:]))
            for r, ids in leaves:
                work.append((r, [j if j < len(rules) else j+len(new) for j in ids]))
            new.extend(local[len(rules):])
            closed += int(not left)
        added = len(work)
        combined = rules + new
        # Only send formulas actually used at leaves. Every one is rederived.
        used = sorted({i for _, ids in work for i in ids})
        remap = {v: i for i, v in enumerate(used)}
        tasks_here = [(r, [remap[j] for j in ids]) for r, ids in work]
        certify(w, [combined[i] for i in used], tasks_here, general, arithmetic)
        rules = trim(combined)
    assert len(dict(todo)) == len(todo)
    assert (added, closed, len(todo)) == (batch["added"], batch["closed"], batch["open"])
    return todo, rules, added


def history(w, rec, records, arithmetic):
    if records is None:
        assert w == EXAMPLE
        start = folder = HERE/"example"
    else:
        start = records/"pass02"/"results"
        folder = records/"pass02"/"rolling13"/w
    raw = unpack(start/(w+".jsonl.zst"))
    chain = hashlib.sha256(raw).hexdigest()
    pending, leaves, rules = read_tree(w, list(map(json.loads, raw.splitlines())), "", [], initial(w))
    count = len(leaves)
    assert count == int(rec["initial_leaves"])
    certify(w, rules, leaves, False, arithmetic)
    rules = trim(rules)
    nb = int(rec["batches"])
    for i in range(1, nb+1):
        raw = unpack(folder/f"{i:07d}.zst")
        batch = json.loads(raw)
        assert (w, i, chain) == (batch["word"], batch["gen"], batch["parent"])
        chain = hashlib.sha256(raw).hexdigest()
        pending, rules, added = continuation(w, pending, rules, batch, arithmetic)
        count += added
    assert not pending and count == int(rec["recorded_leaves"]) and chain == rec["chain_sha256"]
    print(w, nb, "continuations,", count, "leaves, 0 open,",
          "arithmetic verified" if arithmetic else "structure only", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["index", "selection", "cover"])
    parser.add_argument("word", nargs="?", help="13 bits for cover, j bits for --choose k j")
    parser.add_argument("--records", type=Path, help="directory containing pass02/ from the original run")
    parser.add_argument("--choose", type=int, nargs=2, metavar=("K", "J"))
    parser.add_argument("--structure", action="store_true", help="omit formula and arithmetic checks")
    args = parser.parse_args()
    table = index()
    if args.command == "index":
        print("8192 parity vectors, 544062 continuations, 390551642 recorded leaves. Index only.")
        return
    if not args.structure:
        subprocess.run(["make", "-s", "-C", NATIVE], check=True)
    if args.command == "cover":
        words = table if args.word == "all" else [args.word or EXAMPLE]
        if args.choose or any(w not in table or (w != EXAMPLE and not args.records) for w in words):
            parser.error("specify a 13-bit word and supply --records for histories outside the example")
        for w in words:
            history(w, table[w], args.records, not args.structure)
    else:
        if args.records or (args.word and not args.choose):
            parser.error("use selection WORD --choose K J for a single projection")
        choices = [tuple(args.choose)] if args.choose else PROJECTIONS
        for k, n in choices:
            if (k, n) not in PROJECTIONS or (args.word and (len(args.word) != n or set(args.word)-set("01"))):
                parser.error("use (8,8), (8,9), (9,9) or (9,10), with J bits when giving a word")
            projection(k, n, not args.structure, args.word)


if __name__ == "__main__":
    main()
