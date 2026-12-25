"""Certificate reader for the five-arm supply theorem. Standard Python only."""
import gzip, hashlib, itertools, json, sys, time
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(__file__).resolve().parent
step = {4:1, 3:4, 2:4, 1:8}

def labeling(line, count):
    tag, num, *data = line.split()
    assert tag == "D" and int(num) == count
    values = list(map(int, data))
    arms = tuple(values[:count])
    assert len(arms) == count and arms == tuple(sorted(arms)) and arms[0] >= 2
    cut = values[count]
    assert cut == sum(x//2 for x in arms)
    labels = values[count+1:]
    assert sorted(labels) == list(range(1, sum(arms)+1))
    i = 0
    diff = []
    for arm in arms:
        prev = 0
        for v in labels[i:i+arm]:
            assert (prev <= cut) != (v <= cut)
            diff.append(abs(prev-v))
            prev = v
        i += arm
    assert sorted(diff) == sorted(labels)
    rank = cut - prev if prev <= cut else prev - cut - 1
    assert rank >= 0
    return arms, rank

def tab(name,n):
    directory = root.parents[1]/'12'/'labelings' if name.startswith('alpha') else root
    return [labeling(line,n) for line in (directory/name).read_text().splitlines()]

def extends(size,rank,target):
    t = target-size
    return t == 0 or (t > 2*rank and (rank == 0 or t != 4*rank+1))

def check_short():
    bank = set()
    for a,_ in tab("alpha4.txt",4):
        assert a[-1] <= 12 and sum(x//2 for x in a) > sum(x%2 for x in a)
        bank.add(a)
    seeds = defaultdict(set)
    for a,r in tab("alpha5.txt",5):
        assert a[3] <= 12
        seeds[a[:4]].add((a[4],r))
    checked = 0
    for a in itertools.combinations_with_replacement(range(2,13),4):
        cut = sum(x//2 for x in a)
        if a in bank:
            # Append a new arm from the hub at lengths >= 2K+1.
            top = 2*cut
        else:
            assert seeds[a]
            top = max(p+4*r+2 for p,r in seeds[a])
        for x in range(21,top+1):
            assert any(extends(p,r,x) for p,r in seeds[a]), (a,x)
        checked += 1
    print("short quadruples", checked, "verified", flush=True)

def coordinate_list(a):
    assert all(len(p)==2 and p[0] in (0,1) and p[1]<=0 for p in a)
    ans = tuple(map(tuple,a))
    assert len(ans) == len(set(ans)) and 1 <= len(ans) <= 9 and len(ans)%2 == 1
    return ans

def degree(a):
    return (len(a)-1)//2

def trace(A,B,flip,u,v,rows):
    """Cover new vertices and sums, then derive all connections from the edge list."""
    assert flip in (0,1) and u>=0 and v>=0
    q = degree(A)
    assert len(rows) == u+v+q-degree(B)
    ends = tuple((s^flip, x+(u,v)[s^flip]) for s,x in B)
    V = set(A) | {(0,i) for i in range(1,u+1)} | {(1,i) for i in range(1,v+1)}
    assert set(ends) <= V
    E = {p:[] for p in V}
    for sigma,x in enumerate(rows,1-q):
        a,b = (0,x),(1,sigma-x)
        assert a in E and b in E
        E[a].append(b)
        E[b].append(a)
    assert all(len(E[p]) == 2-(p in A)-(p in ends) for p in V)
    used = set()
    calls = []
    for i,p in enumerate(A):
        if p in used:
            continue
        prev = None
        dist = 0
        while True:
            assert p not in used
            used.add(p)
            nxt = [z for z in E[p] if z != prev]
            if not nxt:
                break
            assert len(nxt)==1
            prev,p = p,nxt[0]
            dist += 1
        if p in ends:
            calls.append((i,ends.index(p),dist,False))
        else:
            assert p in A and p != A[i]
            calls.append((i,A.index(p),dist,True))
    assert used==V
    assert sorted(j for i,j,l,join in calls if not join)==list(range(len(B)))
    return tuple(calls)

@lru_cache(None)
def entry(r):
    # The frame is U=4, V=4+len(r). The hub row is 0.
    p = len(r)
    assert 0<=p<=4 and set(r)<=set(range(1,5)) and len(set(r))==p
    V = 4+p
    skipped = {i+x for i,x in enumerate(r)}
    assert len(skipped)==p and skipped<=set(range(V+1))
    H = set(range(V+1))-skipped
    assert len(H)==5
    # Paths start at the hub (True) or at one of the designated leaves (False).
    data = {}
    for j in range(1,5):
        if j in r:
            y = r.index(j)
            data[0,j-4] = (y in H, 1+int(y in H))
        else:
            data[0,j-4] = (False,0)
    for j in range(p,V+1):
        data[1,j-V] = (j in H,int(j in H))
    assert sum(h for h,l in data.values())==5 and sum(l for h,l in data.values())==5+p
    return data

def verify_families(doc):
    shape = []
    for points,pump in doc["shapes"]:
        slots = coordinate_list(points)
        q = degree(slots)
        if q:
            result = trace(slots,slots,*pump)
            assert result == tuple((i,i,step[q],False) for i in range(len(slots)))
        else:
            assert pump is None and slots[0][1] == -10
        shape.append(slots)
    parts = []
    for start,end,*body in doc["parts"]:
        assert 0<=start<len(shape) and 0<=end<len(shape)
        assert degree(shape[start]) > degree(shape[end])
        parts.append((start,end,trace(shape[start],shape[end],*body)))
    seeds = defaultdict(set)
    used = Counter()
    for r,route in doc["families"]:
        state = entry(tuple(r))
        done = []
        growth = 0
        prev = None
        for rep,key in route:
            assert 0<=key<len(parts) and rep>=0
            src,dst,action = parts[key]
            if prev is None:
                assert set(shape[src]) == set(state)
                paths = [state[t] for t in shape[src]]
            else:
                assert prev == src
            q = degree(shape[src])
            growth |= 1<<q
            new = [None]*len(shape[dst])
            ended = []
            for i,j,extra,join in action:
                h,length = paths[i]
                length += rep*step[q]+extra
                if join:
                    g,other = paths[j]
                    assert h != g
                    ended.append(length+other+rep*step[q])
                else:
                    new[j] = (h,length)
            done.extend(sorted(ended))
            assert all(x is not None for x in new)
            paths = new
            prev = dst
        assert prev is not None and degree(shape[prev])==0
        assert len(done)==4 and done==sorted(done) and done[0]>=2 and paths[0][0]
        assert paths[0][1] >= 1
        assert growth & (1<<4)
        used[growth] += 1
        seeds[tuple(done)].add((paths[0][1], growth))
    print("profiles",len(shape),"parts",len(parts),"verified families",sum(used.values()),"by stage mask",dict(used),flush=True)
    return seeds

def reducible(a,b,c,d,n):
    # Priority of restoring the full four-pair grid is essential.
    if min(a-4,d-15,n-22)>=0:
        return True
    if n-d//2<19:
        return False
    if d>=21 and n>=33 and (b-a>=11 or c-b>=9):
        return True
    return d>=29 and n>=37 and d-c>=16

def needed(a,b,c,d,n):
    # A previous reduction of a suffix persists in the final gaps.
    if a>=4 or n<29 or n-d//2<19:
        return 16
    return 16 | 2 | (4 if c-b>=1 else 0) | (8 if b-a>=3 else 0)

def coverage(seeds):
    finite = {z for z,_ in tab("finite.txt",5)}
    by_table = set()
    counts = Counter()
    problems = []
    for d in range(13,37):
        for a,b,c in itertools.combinations_with_replacement(range(2,d+1),3):
            prefix = (a,b,c,d)
            options = seeds.get(prefix,())
            used = False
            for n in range(max(d,21),107):
                if reducible(a,b,c,d,n):
                    break
                used = True
                want = needed(a,b,c,d,n)
                if n==106:
                    # For all n >= 106 the tests above are constant. The extension is >= 43.
                    ok = any(mask & want == want and size<=63 for size,mask in options)
                    counts["rays"]+=1
                else:
                    ok = any(mask & want == want and extends(size,10,n) for size,mask in options)
                    counts["normal"]+=1
                if ok:
                    continue
                if n-d//2<19:
                    lifted = {(a+2*t,b+2*t,c+2*t,d+2*t,n+t) for t in range(n-d+1)}
                    if lifted <= finite:
                        by_table.update(lifted)
                        counts["by_table"]+=1
                        continue
                problems.append((prefix,n,want,len(options),list(sorted(options))[:3]))
            counts["prefixes"]+=used
    print(dict(counts),"explicit labelings used",len(by_table),"gaps",len(problems),flush=True)
    if problems:
        print("first gaps",problems[:10])
    assert not problems

def ints(t):
    if type(t)==int:
        return -100000<=t<=100000
    return type(t)==list and all(ints(x) for x in t)

def run():
    start = time.monotonic()
    check_short()
    data = gzip.decompress((root/"grid.json.gz").read_bytes())
    proof = json.loads(data)
    assert set(proof)=={"shapes","parts","families"} and proof["shapes"][0]==[[[1,-10]],None]
    assert ints(proof["shapes"][1:]) and ints(proof["parts"]) and ints(proof["families"])
    seeds = verify_families(proof)
    coverage(seeds)
    print("PASS",hashlib.sha256(data).hexdigest(),"seconds",round(time.monotonic()-start,3),flush=True)
if __name__=="__main__":
    run()
