"""Cross-check six.txt by checking depth classes and individual interval covers."""
from collections import defaultdict
from itertools import combinations_with_replacement
from pathlib import Path


def replay(bound):
    assert 61<=bound<=200
    # Cut <=60, total <=120. Every path seed works above 120+4*120+1.
    end=602
    done=defaultdict(set)
    counts={5:0,6:0}
    for line in Path(__file__).with_name('six.txt').read_text().splitlines():
        flag,*seq=line.split()
        n,*vals=map(int,seq)
        assert flag=='D'
        counts[n]+=1
        L=tuple(vals[:n])
        assert tuple(sorted(L))==L and min(L)>=2 and sum(L)<=120
        cut=vals[n]
        words=vals[n+1:]
        N=sum(L)
        assert len(words)==N and 0<=cut<N
        lo={0}
        hi=set()
        diff=set()
        ends=[]
        for m in L:
            u=0
            for i,v in enumerate(words[:m]):
                diff.add(abs(v-u))
                (lo if i%2 else hi).add(v)
                u=v
            ends.append(u)
            words=words[m:]
        assert lo==set(range(cut+1)) and hi==set(range(cut+1,N+1))
        assert diff==set(range(1,N+1))
        if n==5:
            assert max(L)<=12 and cut<=30
            for x in range(bound,end+1):
                if x!=4*cut+1:
                    assert 2*cut<x
                else:
                    # Add a maximal leaf, then 4*cut edges.
                    assert 2*(N-cut)<x-1
                done[L].add(x)
        else:
            for i,leaf in enumerate(ends):
                keep=L[:i]+L[i+1:]
                if keep[-1]>12:continue
                r=min(abs(cut-leaf),abs(cut+1-leaf))
                m=L[i]
                assert m+4*r+1<end
                done[keep].add(m)
                done[keep].update(x for x in range(max(bound,m+2*r+1),end+1)
                                  if r==0 or x!=m+4*r+1)
    all_lengths=set(range(bound,end+1))
    for L in combinations_with_replacement(range(2,13),5):
        assert not all_lengths-done[L],(L,min(all_lengths-done[L]))
    print('Independent replay',counts,'covers all 3003 quintuples for x >=',bound)


if __name__=='__main__':
    import sys
    replay(int(sys.argv[1]) if len(sys.argv)>1 else 96)
