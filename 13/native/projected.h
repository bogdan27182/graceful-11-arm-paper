// Affine inequalities f(h)+k*t >= 0, with t the half-width of the
// even first segment. Only the half lengths h remain in the region.
typedef struct {Form f; int k;} Bound;
static Bound plain(Form f){return (Bound){f,0};}
static Bound padd(Bound a,Bound b){return (Bound){add(a.f,b.f),a.k+b.k};}
static Bound psub(Bound a,Bound b){return (Bound){sub(a.f,b.f),a.k-b.k};}
static int projected(const Recipe *r,int supplied_pair,Form s){
    int n=r->n;
    assert(2<=n&&n<=4);
    int e=r->ids[0];
    Bound suffix[5],terms[12];
    Bound t={num(0),1},one=plain(num(1));
    suffix[n]=(Bound){length[e],-2};
    for(int j=n-1;j>0;j--)suffix[j]=padd(plain(length[r->ids[j]]),suffix[j+1]);
    suffix[0]=padd(suffix[1],padd(t,t));
    Bound lo=padd(plain(s),one),hi=padd(plain(s),suffix[0]);
    Bound endpoint=plain(num(0));
    int cnt=0,skip=0;
    terms[cnt++]=psub(t,one);
    terms[cnt++]=psub(suffix[n],one);
    for(int j=0;j<n;j++){
        int i=r->ids[j],h=r->high[j];
        Bound v=suffix[r->perm[j]];
        Bound rank=h?psub(hi,v):psub(v,lo);
        terms[cnt++]=rank;
        if(!j){
            terms[cnt++]=psub(psub(t,one),rank);
            Bound dist=psub(suffix[0],t);
            endpoint=h?psub(v,dist):padd(v,dist);
            lo=padd(lo,t);
            hi=psub(hi,t);
        }else{
            assert(rank.k!=0);
            skip+=parity[i];
            terms[cnt++]=psub(plain(inc(length[i],-1)),padd(rank,rank));
            lo=padd(lo,plain(inc(half[i],parity[i]&&!h)));
            hi=psub(hi,plain(inc(half[i],parity[i]&&h)));
        }
    }
    Bound d=suffix[r->perm[n]];
    Bound laststart=r->high[0]?padd(endpoint,d):psub(endpoint,d);
    terms[cnt++]=psub(laststart,lo);
    terms[cnt++]=psub(hi,laststart);
    assert(cnt==2*n+4);
    int a=supplied_pair;
    int fixed=r->ranks[0];
    if(fixed){
        for(int i=0;i<cnt;i++)
            a=land(a,nonneg(inc(terms[i].f,terms[i].k*fixed)));
        for(int j=1;j<n;j++){
            int arm=r->ids[j];
            if(!parity[arm])continue;
            Bound z=terms[2+2*j];
            Form rank=inc(z.f,z.k*fixed);
            a=land(a,lor(equal(rank),different(inc(sub(length[arm],mul(4,rank)),-1))));
        }
        return a;
    }
    for(int i=0;i<cnt;i++){
        int c=terms[i].k;
        if(c==0) a=land(a,nonneg(terms[i].f));
        if(c<=0)continue;
        for(int j=0;j<cnt;j++){
            int b=-terms[j].k;
            if(b<=0)continue;
            // Each lower bound rounded up, plus skip, fits below every upper bound.
            Form guard=add(mul(c,terms[j].f),mul(b,terms[i].f));
            a=land(a,nonneg(inc(guard,-b*(c-1+c*skip))));
        }
    }
    return a;
}
