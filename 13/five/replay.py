"""Reconstruct complete labeled spiders directly in absolute coordinates.

This program does not use the transition tracing or coverage code in check.py.
For each family it expands both the listed seed and a seed with extra growth at
every available cut. It checks every vertex and edge and the increments of the
individual arms. The symbolic coverage proof is in check.py and Section 5 of the paper.
"""
from pathlib import Path
import collections, gzip, json, time, sys
if not __debug__:
    raise RuntimeError("Enable assertions")
home = Path(__file__).absolute().parent
proof = json.loads(gzip.decompress((home/'grid.json.gz').read_bytes()))
profiles = proof['shapes']
parts = proof['parts']

def realize(r, recipe, add):
    # Positive entries are row coordinates, negative entries encode columns.
    # Row i is i; column j is -(1+j).
    V = 4+len(r)
    U = 4
    hub = 0
    holes = [i+j for i,j in enumerate(r)]
    edges = [(0,j) for j in range(V+1) if j not in holes]+[(j,i) for i,j in enumerate(r)]
    edges.sort(key=sum)
    assert len(edges) == U+V-3
    swapped = False
    expected = []
    increment = 0
    for extra,code in recipe:
        src,dest,trans,u,v,row = parts[code]
        pos,block = profiles[src]
        target = profiles[dest][0]
        q = len(pos)//2
        qend = len(target)//2
        bump = add.get(q,0)
        increment += bump*{4:1,3:4,2:4,1:8}[q]
        expected += [2*increment]*(q-qend)
        for rep in range(extra+bump+1):
            t,x,y,val = block if rep < extra+bump else (trans,u,v,row)
            if swapped:
                edges.extend((U+j-w,V+w) for j,w in enumerate(val,1-q))
                U+=y
                V+=x
            else:
                edges.extend((U+w,V+j-w) for j,w in enumerate(val,1-q))
                U+=x
                V+=y
            swapped ^= bool(t)
    side,offset = target[0]
    assert len(target)==1 and offset==-10
    long_tip = V+offset if side^swapped else U+offset
    m = len(edges)
    assert m==U+V+1
    tip = m-long_tip if side^swapped else long_tip
    assert min(abs(tip-U),abs(tip-U-1))==10
    adj=[[] for _ in range(m+1)]
    for i,(r,c) in enumerate(edges):
        assert 0<=r<=U and 0<=c<=V and r+c==i
        v=m-c
        assert r<=U<v and v-r==m-i
        adj[r].append(v)
        adj[v].append(r)
    assert len(adj[0])==5 and len(adj[tip])==1
    other=[]
    seen={0}
    longest=None
    for first in adj[0]:
        path=[]
        prev,here=0,first
        while True:
            assert here not in seen
            seen.add(here)
            path.append(here)
            if len(adj[here])==1:
                break
            assert len(adj[here])==2
            prev,here=here,adj[here][0]^adj[here][1]^prev
        if here==tip:
            longest=path
        else:
            other.append(path)
    assert len(seen)==m+1 and len(other)==4 and longest
    short=sorted(map(len,other))
    assert sum(x//2 for x in short+[len(longest)])==U
    return tuple(short+[len(longest)]),tuple(expected+[increment]),m

def main():
    start=time.monotonic()
    checks=edges=0
    unique=set()
    for i,(r,recipe) in enumerate(proof['families']):
        z,change,m = realize(r,recipe,{})
        assert change==(0,0,0,0,0)
        unique.add(z)
        checks+=1
        edges+=m
        # The nine-port pump exchanges rows and columns. Exercise both orientations.
        grown,change,k = realize(r,recipe,{4:1,3:1+i%2,2:1,1:1})
        assert tuple(a+b for a,b in zip(z,change))==grown
        checks+=1
        edges+=k
    print("verified",checks,"explicit spiders with",edges,"edges and",len(unique),"distinct base length lists in",round(time.monotonic()-start,2),"seconds")
if __name__=="__main__":
    main()
