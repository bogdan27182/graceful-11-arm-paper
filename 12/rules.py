"""Independent coefficient audit of the C domain and all construction tests.

Only integer arithmetic and set operations are used. Build the tail intervals
from consumed widths and the start's offset from the left. Compare every
atom after exact normalization and distribution into conjunctive normal form.
"""
from functools import cache
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent / "labelings"))
from replay import FOUR,alpha

TRUE=frozenset()
FALSE=frozenset([frozenset()])
EXCEPT={n:set(t for t in combinations_with_replacement(range(2,13),n)
              if not alpha(t)) for n in (2,3,4)}

def conjunction(*args):
    if FALSE in args:return FALSE
    return TRUE.union(*args)

def disjunction(a,b):
    if a==TRUE or b==TRUE:return TRUE
    return frozenset(x|y for x in a for y in b)

class Linear(tuple):
    def __add__(self,b):
        if isinstance(b,int):return Linear([self[0]+b,*self[1:]])
        return Linear(x+y for x,y in zip(self,b,strict=True))
    __radd__=__add__
    def __mul__(self,n):
        return Linear(n*x for x in self)
    __rmul__=__mul__
    def __sub__(self,b):return self+(-1*b)
    def __rsub__(self,b):return (-1*self)+b
    def normalized(self):
        d=gcd(*self[1:]) or 1
        return Linear(u//d for u in self)
    def floor_half(self):
        assert all(c%2==0 for c in self[1:])
        return Linear(c//2 for c in self)

class Reference:
    def __init__(self,w):
        self.p=list(map(int,w))
        self.h=[Linear([0]+[int(i==j) for j in range(12)]) for i in range(12)]
        self.x=[2*u+p for u,p in zip(self.h,self.p)]
        x=self.x
        self.domain=[a.normalized() for a in
                     [x[0]-2,*[b-a for a,b in zip(x,x[1:])],x[7]-13,x[10]-31]]
        # Write half-lengths as their minimal sorted values plus cumulative
        # nonnegative integer gaps. The two extra bounds can only help.
        self.low=[]
        self.gaps=[]
        for i,p in enumerate(self.p):
            step=int(i>0 and self.p[i-1]>p)
            self.gaps.append(self.gaps[-1]+step if i else 1)
            lower=15+(1-p) if i==10 else 6+(1-p) if i==7 else 1
            self.low.append(max(self.low[-1]+step if i else 1,lower))

    @cache
    def atom(self,f):
        f=f.normalized()
        v=f[1:]
        if sum(bool(c) for c in v)<=1:
            val=f[0]+sum(c*u for c,u in zip(v,self.low))
            if min(v)>=0 and val>=0:return TRUE
            if max(v)<=0 and val<0:return FALSE
        else:
            val=f[0]+sum(c*u for c,u in zip(v,self.gaps))
            coeff=[sum(v[i:]) for i in range(12)]
            if min(coeff)>=0 and val>=0:return TRUE
            if max(coeff)<=0 and val<0:return FALSE
        return frozenset([frozenset([f])])

    def unequal(self,f):
        return disjunction(self.atom(f-1),self.atom(-1-f))

    def equal(self,f):
        return conjunction(self.atom(f),self.atom(-1*f))

    @cache
    def supply(self,ids):
        n=len(ids)
        if n==1:return TRUE
        if n==2:return self.atom(self.x[ids[1]]-3)
        if n<=4:
            ok=TRUE
            for row in EXCEPT[n]:
                if any(v%2!=self.p[i] for i,v in zip(ids,row)):continue
                some=FALSE
                for i,v in zip(ids,row):
                    some=disjunction(some,self.unequal(self.h[i]-v//2))
                ok=conjunction(ok,some)
            return ok
        z=self.x[ids[-1]]
        attach=conjunction(self.supply(ids[:-1]),
                           self.atom(z-1-2*sum(self.h[j] for j in ids[:-1])))
        if n==5:
            short=conjunction(self.atom(12-self.x[ids[3]]),self.atom(z-21))
            return disjunction(short,attach)
        return attach

    def region(self,r):
        g=self.atom
        x,h,p=self.x,self.h,self.p
        if r==['six']:return conjunction(g(12-x[4]),g(x[8]-96))
        if r==['seven-short']:return conjunction(g(12-x[6]),g(x[7]-13),g(20-x[7]))
        if r==['twos']:
            assert not any(p[:6])
            return self.equal(x[5]-2)
        if r==['double']:
            assert sum(p[:6])+sum(sorted(p[6:])[:2])<=1
            return g(5-x[5])
        if r==['select']:
            a=sum(h[:4])
            s=sum(h[4:8])
            initial=disjunction(conjunction(g(12-x[3]),g(x[8]-21)),
                                conjunction(g(x[3]-13),g(x[8]-1-2*a)))
            end=disjunction(g(2*s+2-x[11]),g(x[11]-1-2*(a+h[10])))
            return conjunction(initial,g(x[8]-s-1),end)
        if r[0]=='word8':
            _,ids,lengths,labels=r
            assert len(ids)==len(set(ids))==len(lengths)==8 and ids==sorted(ids)
            assert all(0<=i<12 and 2<=v<=100000 and v%2==p[i] for i,v in zip(ids,lengths))
            assert sorted(labels)==list(range(1,1+sum(lengths)))
            seq=iter(labels)
            diffs=[]
            for size in lengths:
                prev=0
                for _ in range(size):
                    v=next(seq);diffs.append(abs(v-prev));prev=v
            assert sorted(diffs)==sorted(labels)
            return conjunction(g(x[max(set(range(12))-set(ids))]-13),
                               *[self.equal(x[i]-a) for i,a in zip(ids,lengths)])
        o,a,t=r[:3]
        assert sorted(o+a+t)==list(range(12)) and 4<=len(o)<=6
        assert sorted(o)==o and sorted(a)==a and 1<=len(a)<=7 and 1<=len(t)<=7
        ok=conjunction(self.supply(tuple(o)),self.supply(tuple(a)))
        s=sum(h[i] for i in a)
        if r[3] in ('pair','pieces'):
            assert len(r)==4 and t==sorted(t)
            i,j=t
            c,e=x[i],x[j]
            if r[3]=='pair':
                return conjunction(ok,g(c-(11 if p[i] else 6)),g(e+h[i]-4*s-3),
                                   g(e-s-2*h[i]-3*(h[i]+p[i])-7))
            w=1+p[j]
            hi=e-h[j]
            return conjunction(ok,g(c+e-6-4*s),g(s-c-e+3*hi-9*w+1),
                               g(s-e-9*h[j]+6*hi+8*c-18*w-36),g(2*(c+e-s)-3*hi-20))
        u,perm,b=r[3:]
        assert sorted(perm)==list(range(len(t))) and len(u)==len(b)==len(t)
        assert sorted(u)==[-1]*u.count(-1)+list(range(len(t)-u.count(-1)))
        assert all(v in (0,1) for v in b)
        widths=[x[j]-int(rank>=0) for j,rank in zip(t,u)]
        total=sum(x[j] for j in a+t)-sum(rank>=0 for rank in u)
        left=s+1
        for i,v in enumerate(widths):
            start=sum(widths[perm[i]:])
            if u[i]>=0:start=total+1+u[i]-start
            rel=start-left
            if i==len(widths)-1:return conjunction(ok,g(rel),g(v-1-rel))
            rank=sum(widths[i:])-1-rel if b[i] else rel
            ok=conjunction(ok,g(rank),g(v-1-2*rank))
            if v[0]%2:
                ok=conjunction(ok,disjunction(self.equal(rank),self.unequal(v-1-4*rank)))
            left=left+(v+1-b[i]).floor_half()
        raise ValueError('empty tail')

    def decode(self,line):
        stack=[]
        tokens=iter(line.split())
        for op in tokens:
            if op=='G':stack.append(self.atom(Linear(int(next(tokens)) for _ in range(13))))
            elif op=='T':stack.append(TRUE)
            elif op=='F':stack.append(FALSE)
            else:
                assert op in ('&','|')
                f=conjunction if op=='&' else disjunction
                stack.append(f(stack.pop(),stack.pop()))
        item,=stack
        return item
