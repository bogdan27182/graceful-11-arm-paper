"""Independent coefficient audit of the C domain and all construction tests.

Only integer arithmetic and set operations are used. Build the tail intervals
from consumed widths and the start's offset from the left. Compare every
atom after exact normalization and distribution into conjunctive normal form.
"""
from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'12'))
from rules import TRUE, FALSE, Linear, conjunction, disjunction, Reference as Algebra
from labelings.direct9 import prefixes

checked_prefixes = cache(prefixes)

# This value is fixed by the independent finite selection check.
PENULTIMATE = 25


class Reference(Algebra):
    def __init__(self,w,general):
        self.general = general
        self.n=len(w)
        assert self.n == 13 and set(w)<=set('01')
        self.p=list(map(int,w))
        self.h=[Linear([0]+[int(i==j) for j in range(self.n)]) for i in range(self.n)]
        self.x=[2*u+p for u,p in zip(self.h,self.p)]
        x=self.x
        self.domain=[a.normalized() for a in
                     [x[0]-2,*[b-a for a,b in zip(x,x[1:])],x[-5]-13,x[-2]-PENULTIMATE]]
        # Write half-lengths as their minimal sorted values plus cumulative
        # nonnegative integer gaps. The two extra bounds can only help.
        self.low=[]
        self.gaps=[]
        for i,p in enumerate(self.p):
            step=int(i>0 and self.p[i-1]>p)
            self.gaps.append(self.gaps[-1]+step if i else 1)
            lower=1
            if i==self.n-5:
                lower=7-p
            if i==self.n-2:
                lower=(PENULTIMATE+1-p)//2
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
            coeff=[sum(v[i:]) for i in range(self.n)]
            if min(coeff)>=0 and val>=0:return TRUE
            if max(coeff)<=0 and val<0:return FALSE
        return frozenset([frozenset([f])])

    @cache
    def supply(self,ids):
        if len(ids)==5 and self.general:
            x=self.x[ids[-1]]
            attach=conjunction(self.supply(ids[:-1]),
                               self.atom(x-1-2*sum(self.h[j] for j in ids[:-1])))
            return disjunction(self.atom(x-21),attach)
        if len(ids)!=6:
            return super().supply(ids)
        # Five short arms and a long sixth, or attach to a supplied five.
        last=self.x[ids[-1]]
        attach=conjunction(self.supply(ids[:-1]),
                           self.atom(last-1-2*sum(self.h[j] for j in ids[:-1])))
        short=conjunction(self.atom(12-self.x[ids[4]]),self.atom(last-96))
        return disjunction(short,attach)

    def region(self,r):
        g=self.atom
        x,h,p=self.x,self.h,self.p
        if r==['prefix']:
            lengths=tuple(2*a+b for a,b in zip(self.low[:-4],p[:-4]))
            assert lengths in checked_prefixes()
            return conjunction(g(self.low[-6]-h[-6]),g(self.low[-5]-h[-5]))
        if r==['twos']:
            assert not any(p[:-6])
            return self.equal(x[-7]-2)
        if r==['double']:
            assert sum(p[:-6])+sum(sorted(p[-6:])[:2])<=1
            return g(5-x[-7])
        if r[3]=='split': return split_region(self,r)
        o,a,t=r[:3]
        assert sorted(o+a+t)==list(range(self.n)) and 4<=len(o)<=self.n//2 and 1<=len(t)<=self.n-5
        assert sorted(o)==o and sorted(a)==a and 1<=len(a)<=7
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
            if op=='G':stack.append(self.atom(Linear(int(next(tokens)) for _ in range(self.n+1))))
            elif op=='T':stack.append(TRUE)
            elif op=='F':stack.append(FALSE)
            else:
                assert op in ('&','|')
                f=conjunction if op=='&' else disjunction
                stack.append(f(stack.pop(),stack.pop()))
        item,=stack
        return item


def audit(word, rules, text, general):
    ref=Reference(word,general)
    lines=iter(text.splitlines())
    tag,n,*domain=next(lines).split()
    assert word==tag and int(n)==len(rules)
    assert list(map(int,domain))==[c for row in ref.domain for c in row]
    for i,(r,line) in enumerate(zip(rules,lines,strict=True)):
        expected=ref.region(r)
        actual=ref.decode(line)
        if expected!=actual:
            raise ValueError((word,i,r,expected-actual,actual-expected))
    ref.atom.cache_clear()
    ref.supply.cache_clear()
    Algebra.supply.cache_clear()


def shape(r):
    a,b,u,tag,d,high,*fixed=r
    assert len(fixed)<=1 and (not fixed or type(fixed[0]) is int and 1<=fixed[0]<=10000)
    assert tag=='split' and len(a+b+u)==13 and sorted(a+b+u)==list(range(len(a+b+u)))
    assert a==sorted(a) and b==sorted(b) and 4<=len(a)<=6 and 1<=len(b)<=7
    assert 2<=len(u)<=4 and sorted(d)==list(range(len(u)+1))
    assert len(u)==len(high) and all(z in (0,1) for z in high)
    return a,b,u,d,high

def inequalities(x,h,p,r,t):
    # Direct calculation using the length of the interval still unfilled.
    a,b,u,d,high=shape(r)
    assert len(x)==len(a+b+u)
    low=sum(h[j] for j in b)+1
    widths=[2*t]+[x[j] for j in u[1:]]+[x[u[0]]-2*t]
    suffix=[sum(widths[j:]) for j in range(len(widths))]
    tests=[t-1,widths[-1]-1]
    for j,(idx,side) in enumerate(zip(u,high)):
        v=suffix[d[j]]
        delta=v-low
        rank=suffix[j]-1-delta if side else delta
        tests.append(rank)
        if j==0:
            tests.append(t-1-rank)
            end=low+t-1-rank if side else low+suffix[j]-t+rank
            low=low+t
        else:
            tests.append(x[idx]-1-2*rank)
            low=low+h[idx]+p[idx]*(1-side)
    w=end+suffix[d[-1]] if high[0] else end-suffix[d[-1]]
    tests.extend([w-low,low+widths[-1]-1-w])
    return tests

def split_region(ref,r):
    a,b,u,d,high=shape(r)
    zero=0*ref.x[0]
    if len(r)==7:
        values=inequalities(ref.x,ref.h,ref.p,r,zero+r[-1])
        pieces=[ref.supply(tuple(a)),ref.supply(tuple(b)),*map(ref.atom,values)]
        for j,i in enumerate(u[1:],1):
            if ref.p[i]:
                z=values[2+2*j]
                pieces.append(disjunction(ref.equal(z),ref.unequal(ref.x[i]-1-4*z)))
        return conjunction(*pieces)
    f=inequalities(ref.x,ref.h,ref.p,r,zero)
    v=inequalities(ref.x,ref.h,ref.p,r,zero+1)
    slopes=[]
    for old,new in zip(f,v,strict=True):
        delta=new-old
        assert not any(delta[1:])
        slopes.append(delta[0])
    extra=sum(ref.p[i] for i in u[1:])
    for j in range(1,len(u)): assert slopes[2+2*j]!=0
    pieces=[ref.supply(tuple(a)),ref.supply(tuple(b))]
    for m,c in zip(f,slopes):
        if c==0: pieces.append(ref.atom(m))
        if c<=0: continue
        for g,q in zip(f,slopes):
            if q>=0: continue
            pieces.append(ref.atom(c*g-q*(m+1-c*(1+extra))))
    return conjunction(*pieces)
