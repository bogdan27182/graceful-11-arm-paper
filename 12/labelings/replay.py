"""Independent integer replay. No dependency on the symbolic condition builder."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path


def verified(n):
    path=Path(__file__).with_name(f'alpha{n}.txt')
    for line in path.read_text().splitlines():
        flag,*seq=line.split()
        size,*nums=map(int,seq)
        assert flag=='D' and size==n
        a=tuple(nums[:n])
        assert tuple(sorted(a))==a and a[0]>=2 and a[3]<=12
        q=sum(a)
        cut=nums[n]
        words=nums[n+1:]
        assert cut==sum(i//2 for i in a) and len(words)==q
        even={0}
        odd=set()
        differences=set()
        stream=iter(words)
        for length in a:
            prev=0
            for depth in range(1,length+1):
                u=next(stream)
                (odd if depth%2 else even).add(u)
                differences.add(abs(u-prev))
                prev=u
        assert even==set(range(cut+1))
        assert odd==set(range(cut+1,q+1))
        assert differences==set(range(1,q+1))
        yield a,cut,prev


FOUR={a for a,_,_ in verified(4)}


def verify_five():
    # A finite set covers 21..B, and at least one path extends beyond B.
    seeds=list(verified(5))
    bound=max(max(sum(a)*5+3,100) for a,_,_ in seeds)
    assert bound>4*24+1
    tests=set(range(21,bound+1))
    seen={a:set() for a in combinations_with_replacement(range(2,13),4)}
    for a in FOUR:
        k=sum(v//2 for v in a)
        assert k>sum(v%2 for v in a)
        seen[a].update(range(max(21,2*k+1),bound+1))
    for a,k,u in seeds:
        p=a[-1]
        r=min(abs(k-u),abs(k+1-u))
        assert (u<=k)==(p%2==0)
        assert p+4*r+1<bound
        s=seen[a[:4]]
        s.add(p)
        s.update(n for n in range(p+1,bound+1)
                 if 2*r<n-p and (r==0 or n-p!=4*r+1))
    for a,s in seen.items():
        assert not tests-s,(a,sorted(tests-s)[:5])
    print(len(FOUR),'four-arm words,',len(seeds),'five-arm words,',len(seen),
          'quadruples, fifth length 21 through',bound,'and all larger lengths')


def alpha(v):
    assert list(v)==sorted(v)
    n=len(v)
    if n==1:return True
    if n==2:return max(v)>2
    if n==3:return tuple(v) not in {
        (2,2,2),(2,2,3),(2,2,4),(2,2,6),(2,3,3),(2,4,4),
        (3,3,3),(3,4,4),(4,4,4),(4,4,5),(4,4,6)}
    if n==4:return max(v)>=13 or tuple(v) in FOUR
    if n==5 and v[3]<=12 and v[4]>=21:return True
    k=sum(t//2 for t in v[:-1])
    return (v[-1]>2*k and k>sum(t%2 for t in v[:-1]) and alpha(v[:-1]))


if __name__ == "__main__":
    verify_five()
