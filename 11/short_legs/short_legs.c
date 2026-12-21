// Eight-arm coverage by sufficient constructions. C23, OpenMP, AVX2.
//   cover8 sound N                    compare every rule with complete search, all spiders with <=N edges
//   cover8 cover M shard nshards out  list sorted profiles 2<=L_i<=M that no split covers
// environment: LEVEL=0 simple rules only, LEVEL=1 (default) all proved families; BANK=file; BANKMAX=edges
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>
#define WB 256
typedef uint64_t W __attribute__((vector_size(32)));
static const W Z={0,0,0,0}; static W PRE[WB+1]; static int M,LEVEL=1; static uint64_t C[400][10];
static inline int any(W a){ return !_mm256_testz_si256((__m256i)a,(__m256i)a); }
static inline int meet(W a,W b){ return !_mm256_testz_si256((__m256i)a,(__m256i)b); }
static int SATO4; static int HUB0;                                         // 1: only gluings that also allow any number of extra unit arms (depth 0 or full depth)
static inline int tst(W a,int k){ return k>=0&&k<WB&&(a[k>>6]>>(k&63)&1); }
static inline W one(int k){ W r=Z; if(k>=0&&k<WB) r[k>>6]=1ull<<(k&63); return r; }
static inline W rng(int a,int b){ if(a<0)a=0; if(b>=WB)b=WB-1; return a>b?Z:PRE[b+1]&~PRE[a]; }
static inline int glue(W d,W o,int K){ return HUB0?(tst(d,0)&&tst(o,0))||(tst(d,K)&&tst(o,K)):meet(d,o); }
static W shr(W a,int s){ W r=Z; int q=s>>6,m=s&63; for(int i=0;i+q<4;i++){ r[i]=a[i+q]>>m; if(m&&i+q+1<4) r[i]|=a[i+q+1]<<(64-m); } return r; }
static W shl(W a,int s){ W r=Z; int q=s>>6,m=s&63; for(int i=3;i>=q;i--){ r[i]=a[i-q]<<m; if(m&&i-q-1>=0) r[i]|=a[i-q-1]>>(64-m); } return r; }
static inline uint64_t rk(const int*a,int n){ uint64_t r=0; for(int i=0;i<n;i++) r+=C[a[i]-1+i][i+1]; return r; }
static inline uint64_t cnt(int n){ return C[M-1+n][n]; }
static void unrk(uint64_t r,int n,int*a){ for(int i=n-1;i>=0;i--){ int lo=i,hi=M+i; while(hi-lo>1){int m=(lo+hi)/2; if(C[m][i+1]<=r)lo=m;else hi=m;} r-=C[lo][i+1]; a[i]=lo-i+1; } }
static int Kof(const int*a,int n){ int k=0; for(int i=0;i<n;i++)k+=a[i]/2; return k; }
static int nextp(int*p,int n){ int i=n-2; while(i>=0&&p[i]>=p[i+1])i--; if(i<0)return 0; int j=n-1; while(p[j]<=p[i])j--; int t=p[i];p[i]=p[j];p[j]=t; for(int l=i+1,r=n-1;l<r;l++,r--){t=p[l];p[l]=p[r];p[r]=t;} return 1; }
static W order(const int*n,int b){                       // nested shells in this order, every offset at once
    int N=0,R[8]; for(int i=0;i<b;i++)N+=n[i]; R[0]=N; for(int i=1;i<b;i++)R[i]=R[i-1]-n[i-1];
    W st[10],nx[10]; int ns=1,base=0,P=0; st[0]=~Z;
    for(int i=0;i<b;i++){ int L=n[i],last=i==b-1,odd=last?0:L&1; for(int s=0;s<=ns;s++)nx[s]=Z; int live=0;
        for(int s=0;s<ns;s++){ if(!any(st[s]))continue; int D=base+s,H=P-D;
            for(int up=0;up<=odd;up++){ int l=last?L:L/2+up,h=L-l; W o=Z,t=Z,e=Z;
                for(int j=0;j<b;j++){ W lo=rng(R[j]-D-l,R[j]-D-1),hi=h?rng(R[j]-N+H,R[j]-N+H+h-1):Z,a=lo|hi; t|=o&a; o|=a;
                    if(last){e|=lo;continue;}
                    if(l>=h){ if(L>1&&L%4==1)lo&=~one(R[j]-D-1-(L-1)/4); e|=lo; }
                    if(h>=l){ if(L>1&&L%4==1)hi&=~one(R[j]-(N-H-h+1)-(L-1)/4); e|=hi; } }
                W y=st[s]&o&~t&e; nx[s+up]|=y; live|=any(y); } }
        if(!live)return Z; ns+=odd; for(int s=0;s<ns;s++)st[s]=nx[s]; base+=L/2; P+=L; }
    W out=Z; for(int s=0;s<ns;s++)out|=st[s];
    for(int i=0;i<b-1;i++)if(n[i]!=n[b-2-i])return out;
    if(b>=2){ int c=n[b-1]-1; W r=Z; for(int k=0;k<=c;k++)if(tst(out,k))r|=one(c-k); out|=r; }
    return out; }
static W pairs(int a,int b){                             // a<=b, supplement S4 and S13
    W o=Z; int t=a/2,u=b/2; if(!((a==2&&b==2)||(a==3&&b==3)))o|=one(a+b-2);
    if(a<=5)o|=rng(0,a-1); if(b>a&&a%(b-a)==0)o|=rng(a,b-1);
    for(int k=0;k<WB&&k<=a+b;k++){ int ok=0;
        if(a>=2&&u<=k&&k<=a-1&&(4*k!=4*a-b-3||(a>=6&&a%3==0&&b%3==0)))ok=1;
        if(a>=2&&k<=(a+1)/2-1&&(4*k!=a-1||2*b<=3*a-1))ok=1;
        if(a>=2&&k<=(b+1)/2-1&&k+u<=a-1&&4*k!=b-1)ok=1;
        if((a&1)&&(b&1)&&t>=1){ if(a==b&&a>=5&&2*k<=3*a-5)ok=1; if(a>=7&&b==a+2&&a<=k&&2*k<=3*a-1)ok=1;
            int V=k-t-u+1,S=k-2*u-2,dl=u-t; if(S>=2&&t>=2*S+2&&0<=dl&&dl<=S-1&&dl!=S-3&&1<=V&&V<=t)ok=1;
            S=k-2*t; if(1<=S&&S<=t&&u<=2*S-2&&u>S&&u!=2*t-S&&1<=V&&V<=u)ok=1;
            int g=u-2*S,h=k-t-u; if(g>=1&&h>=2&&S>=g+h+1&&1<=V&&V<=u)ok=1;
            S=u-t+1;g=2*t-u-2; if(k==t+u+2&&g>=1&&S>=g+3&&u>=3)ok=1;
            S=3*u-k+3;h=t+2*u-k+1;g=2*k-4*u-t-4; if(g>=1&&h>=2&&S>=g+h+1&&1<=V&&V<=t)ok=1; }
        if(ok)o|=one(k); }
    return o; }
static int alpha3(int a,int b,int c){                    // root-zero alpha triples
    int k=a/2+b/2; if(a==1)return !(b==2&&c==2);
    if(c<=6){ if(a==2)return(b==2&&c==5)||(b==3&&c>=4)||(b==4&&c>=5)||b>=5; if(a==3)return(b==3&&c>=4)||(b==4&&c>=5)||b>=5; if(a==4)return b>=5; return 1; }
    if(getenv("SATO"))return 1;                          // Sato, Theorem 3.2: every triple with longest arm at least 7
    if(a<=5||a==c)return 1; if(c>2*k&&c!=4*k+1)return 1;
    static int rev=-1; if(rev<0)rev=getenv("TRIPLES")&&!strcmp(getenv("TRIPLES"),"supplement");
    if(rev)switch(4*(a&1)+2*(b&1)+(c&1)){ case 7:case 3:return 1; case 4:return b==c||c<=2*a||b>=2*a+2; case 0:return(a<b&&b<c&&c<=2*a+2)||(b==c&&b>=a+4); case 1:return(a<b&&c<=2*a-1)||(a==b&&c==a+1)||(c>=2*a+5&&b>=2*a+4); case 2:return b>=2*a+5&&c>=2*a+4;
        case 5:return c<=2*a-3||(c>=2*a+3&&b>=2*a+2); case 6:return b>=2*a+3&&c>=2*a+2; default:return 0; }
    switch(4*(a&1)+2*(b&1)+(c&1)){ case 7:case 3:case 4:return 1;
        case 0:return(a<b&&b<c)||(b==c&&b>=a+4)||(b==c&&b==a+2&&a%4==2);
        case 1:return(a<b&&c<=2*a-1)||(a==b&&c==a+1)||(c>=2*a+5&&b>=2*a+4);
        case 2:return b>=2*a+5&&c>=2*a+4;
        case 5:return c<=2*a-3||(c>=2*a+3&&b>=c-1)||(c>=2*a+3&&b>=2*a+2);
        case 6:return b>=2*a+3&&(c>=b-1||c>=2*a+2); }
    return 0; }
static W *Om[8],*De[8]; static int topO,topD;
typedef struct{int n,a[6];W o,d;}Bk; static Bk*BK; static int nbk;
static int cmpb(const void*x,const void*y){ const Bk*a=x,*b=y; if(a->n!=b->n)return a->n-b->n; return memcmp(a->a,b->a,sizeof a->a); }
static Bk*bank(const int*a,int n){ if(!nbk||n>6)return 0; Bk q; memset(&q,0,sizeof q); q.n=n; memcpy(q.a,a,n*sizeof(int)); return bsearch(&q,BK,nbk,sizeof(Bk),cmpb); }
static void loadbank(void){ char*f=getenv("BANK"); if(!f)return; int mx=getenv("BANKMAX")?atoi(getenv("BANKMAX")):999; FILE*h=fopen(f,"r"); if(!h){perror(f);exit(3);}
    int cap=1<<20; BK=aligned_alloc(32,cap*sizeof(Bk)); char t; int n;
    while(fscanf(h," %c %d",&t,&n)==2){ Bk q; memset(&q,0,sizeof q); q.n=n; int N=0,k,x; for(int i=0;i<n;i++){if(fscanf(h,"%d",&q.a[i])!=1)exit(3);N+=q.a[i];} if(fscanf(h,"%d",&k)!=1)exit(3); for(int i=0;i<N;i++)if(fscanf(h,"%d",&x)!=1)exit(3);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(q.a[j]<q.a[i]){x=q.a[i];q.a[i]=q.a[j];q.a[j]=x;}
        if(N>mx)continue; if(t=='O')q.o=one(k);else q.d=one(k); if(nbk==cap){fprintf(stderr,"bank too large\n");exit(3);} BK[nbk++]=q; }
    fclose(h); qsort(BK,nbk,sizeof(Bk),cmpb); int m=0; for(int i=0;i<nbk;i++){ if(m&&!cmpb(&BK[m-1],&BK[i])){BK[m-1].o|=BK[i].o;BK[m-1].d|=BK[i].d;} else BK[m++]=BK[i]; } nbk=m; fprintf(stderr,"bank: %d small spiders\n",nbk); }
static W getD(const int*a,int n); static W getO(const int*a,int n);
static W depth(const int*a,int n){ int K=Kof(a,n); W d=Z;
    if(n==1){ d=rng(0,a[0]/2); if(a[0]%4==0)d&=~one(a[0]/4); return d; }
    if(n==2&&!(a[0]==2&&a[1]==2))d|=one(0)|one(K);
    if(LEVEL&&n==3&&alpha3(a[0],a[1],a[2]))d|=one(0)|one(K);
    if(LEVEL&&n==4&&a[0]==a[3]&&(a[0]&1)&&a[0]>=7)d|=one(0)|one(K);
    if(SATO4&&n==4&&a[3]>=13)d|=one(0)|one(K);            // Sato, Theorem 3.3
    for(int j=0;j<n;j++){ if(j&&a[j]==a[j-1])continue; int r[8],m=0; for(int i=0;i<n;i++)if(i!=j)r[m++]=a[i]; int L=a[j],k0=K-L/2; W s=getD(r,m);
        if(L==1){ d|=s&(one(0)|one(k0)); continue; }
        W u=s&rng(k0-(L-2)/2,k0); if(L%4==1)u&=~one(k0-(L-1)/4); d|=u;                  // hub keeps its depth
        W w=s&rng(0,(L-2)/2); if(L%4==1)w&=~one((L-1)/4); d|=shl(w,L/2); }              // arm inserted at the cut end
    Bk*b=bank(a,n); if(b)d|=b->d; return d; }
static W offset(const int*a,int n){ if(n==1)return rng(0,a[0]-1);
    W o=Z; int p[8]; memcpy(p,a,n*sizeof(int)); do o|=order(p,n); while(nextp(p,n));
    if(LEVEL&&n==2)o|=pairs(a[0],a[1]);
    if(a[0]==a[n-1])o|=rng(0,a[0]-1);
    if(n==3)o|=one(0);
    if(n>=2&&a[n-2]<=2)o|=one(0);                        // at most one arm longer than two: Shan and Zhong, Theorem 4
    if(SATO4&&n>=3&&a[n-3]<=2&&a[n-2]>=3)o|=one(0);       // Masangkay, Zenodo 25276109: S(a,b,2^q,1^p), 3<=a<=b
    if(LEVEL&&n==4&&(a[0]<=5||(a[0]==a[1]&&a[2]==a[3])))o|=one(0);
    for(int j=0;j<n;j++){ if(j&&a[j]==a[j-1])continue; int r[8],m=0; for(int i=0;i<n;i++)if(i!=j)r[m++]=a[i]; int L=a[j]; W s=getO(r,m);
        if(L==1){ o|=s&one(0); continue; }
        W e=shr(s,L/2)&rng(0,(L+1)/2-1); if(L%4==1)e&=~one((L-1)/4); o|=e; }
    if(!tst(o,0))for(int S=1;S+1<(1<<n);S++){ int I[8],J[8],x=0,y=0; for(int i=0;i<n;i++)if(S>>i&1)I[x++]=a[i];else J[y++]=a[i];
        int K=Kof(I,x); if(tst(getD(I,x),K)&&tst(getO(J,y),K)){o|=one(0);break;} }
    Bk*b=bank(a,n); if(b)o|=b->o; return o; }
static W getD(const int*a,int n){ return n<=topD?De[n][rk(a,n)]:depth(a,n); }
static W getO(const int*a,int n){ if(n<=topO)return Om[n][rk(a,n)]; W o=offset(a,n);
    for(int p=2;p<=a[0];p++){ int q[8],ok=1; for(int i=0;i<n;i++){if(a[i]%p){ok=0;break;}q[i]=a[i]/p;} if(!ok)continue; W s=getO(q,n); for(int k=0;k*p<WB;k++)if(tst(s,k))o|=rng(k*p,k*p+p-1); }
    return o; }
static void build(int to,int td){ for(int n=1;n<=(to>td?to:td);n++){ double t=omp_get_wtime(); uint64_t c=cnt(n);
        if(n<=td){ De[n]=aligned_alloc(32,c*sizeof(W));
            #pragma omp parallel for schedule(dynamic,256)
            for(uint64_t r=0;r<c;r++){ int a[8]; unrk(r,n,a); De[n][r]=depth(a,n); }
            topD=n; }
        if(n<=to){ Om[n]=aligned_alloc(32,c*sizeof(W));
            #pragma omp parallel for schedule(dynamic,64)
            for(uint64_t r=0;r<c;r++){ int a[8]; unrk(r,n,a); Om[n][r]=offset(a,n); }
            for(uint64_t r=0;r<c;r++){ int a[8],q[8]; unrk(r,n,a); for(int p=2;p<=a[0];p++){ int ok=1; for(int i=0;i<n;i++)if(a[i]%p){ok=0;break;} if(!ok)continue;   // uniform subdivision
                    for(int i=0;i<n;i++)q[i]=a[i]/p; W s=Om[n][rk(q,n)]; for(int k=0;k*p<WB;k++)if(tst(s,k))Om[n][r]|=rng(k*p,k*p+p-1); } }
            topO=n; }
        fprintf(stderr,"size %d: %lu multisets %.1fs\n",n,(unsigned long)c,omp_get_wtime()-t); } }
static int hz(const int*a,int n){                        // hub-zero labeling by the rules; needs Om up to 4 and De up to 6
    static const int od[]={3,4,2,1,5,6,7}; int full=(1<<n)-1;
    for(int z=0;z<7;z++){ int w=od[z]; if(w>=n||n-w>6)continue; for(int s=1;s<full;s++){ if(__builtin_popcount(s)!=w)continue; int I[12],J[12],x=0,y=0,K=0; for(int b=0;b<n;b++)if(s>>b&1)J[y++]=a[b];else{I[x++]=a[b];K+=a[b]/2;}
            if(K<WB&&tst(De[x][rk(I,x)],K)&&tst(y<=topO?Om[y][rk(J,y)]:getO(J,y),K))return 1; } }
    return n<=8&&tst(getO(a,n),0); }                     // offset() has room for 8 arms
// ---- complete search, for the self-test ----
typedef struct{int a[8],n,N,k,K,z,f[8];}S;
static int go(S*s,int al,int arm,int dep,int prev,uint32_t ul,uint32_t ud){ if(arm==s->n)return 1; int up=dep%2==0,lo=al?(up?s->K+1:0):1,hi=al?(up?s->N:s->K):s->N,add=al?0:s->k;
    for(int y=lo;y<=hi;y++){ if(ul>>y&1)continue; int x=y+add,d=abs(x-prev); if(d>s->N||(ud>>d&1))continue; if(!dep&&arm&&s->a[arm]==s->a[arm-1]&&x<s->f[arm-1])continue; if(!dep)s->f[arm]=x;
        int e=dep+1==s->a[arm]; if(go(s,al,e?arm+1:arm,e?0:dep+1,e?s->z:x,ul|1u<<y,ud|1u<<d))return 1; } return 0; }
static int sound(int N0){ M=N0; nbk=0; build(6,6); long bad=0,n1=0,n2=0,m1=0,m2=0; for(int n=1;n<=6;n++){ uint64_t c=cnt(n);
        #pragma omp parallel for schedule(dynamic,1) reduction(+:bad,n1,n2,m1,m2)
        for(uint64_t r=0;r<c;r++){ int a[8],N=0; unrk(r,n,a); for(int i=0;i<n;i++)N+=a[i]; if(N>N0)continue; int K=Kof(a,n);
            for(int k=0;k<WB;k++){ int ru=tst(Om[n][r],k),rd=tst(De[n][r],k); S s={0}; memcpy(s.a,a,sizeof a); s.n=n;s.N=N;s.K=K; int eo=0,ed=0;
                if(k<=N){s.k=k;s.z=0;eo=go(&s,0,0,0,0,0,0);} if(k<=K){s.z=K-k;ed=go(&s,1,0,0,s.z,1u<<s.z,0);}
                if((ru&&!eo)||(rd&&!ed)){ bad++;
                    #pragma omp critical
                    { printf("UNSOUND %s %d:",ru&&!eo?"offset":"depth",k); for(int i=0;i<n;i++)printf(" %d",a[i]); puts(""); } }
                n1+=eo;n2+=ed;m1+=eo&&!ru;m2+=ed&&!rd; } } }
    printf("level %d, all spiders with at most %d edges: unsound %ld; offsets %ld (missed %ld), depths %ld (missed %ld)\n",LEVEL,N0,bad,n1,m1,n2,m2); return bad!=0; }
int main(int c,char**v){ for(int n=0;n<400;n++){C[n][0]=1;for(int k=1;k<10;k++)C[n][k]=n?C[n-1][k-1]+C[n-1][k]:0;} PRE[0]=Z; for(int i=0;i<WB;i++)PRE[i+1]=PRE[i]|one(i);
    if(getenv("LEVEL"))LEVEL=atoi(getenv("LEVEL")); HUB0=getenv("UNITS")!=0; SATO4=getenv("SATO")!=0; loadbank(); if(!strcmp(v[1],"sound"))return sound(atoi(v[2]));
    if(!strcmp(v[1],"list")){                            // list M < profiles: print the ones no split covers
        M=atoi(v[2]); build(4,4); static int q[2000000][8]; int n=0; while(n<2000000&&scanf("%d%d%d%d%d%d%d%d",q[n],q[n]+1,q[n]+2,q[n]+3,q[n]+4,q[n]+5,q[n]+6,q[n]+7)==8)n++; long un=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:un)
        for(int i=0;i<n;i++){ int ok=0; static const int od[]={4,3,5,2,6}; for(int z=0;z<5&&!ok;z++)for(int s=0;s<256&&!ok;s++){ if(__builtin_popcount(s)!=od[z])continue; int I[8],J[8],x=0,y=0; for(int b=0;b<8;b++)if(s>>b&1)I[x++]=q[i][b];else J[y++]=q[i][b]; ok=glue(getD(I,x),getO(J,y),Kof(I,x)); }
            if(!ok){ un++;
                #pragma omp critical
                { for(int b=0;b<8;b++)printf("%d%c",q[i][b],b<7?' ':'\n'); } } }
        fprintf(stderr,"profiles %d uncovered %ld\n",n,un); return 0; }
    if(!strcmp(v[1],"hub")){                             // hub n M out: sorted n-lists 2<=L_i<=M without a hub-zero labeling by the rules
        int n=atoi(v[2]); M=atoi(v[3]); FILE*out=fopen(v[4],"w"); if(!out||n<3||n>8)return 2; build(4,n-1<6?n-1:6); double t0=omp_get_wtime(); uint64_t c=cnt(n); long h[9]={0},un=0; int full=(1<<n)-1; static int ms[256],nm=0;
        static const int od[]={3,4,2,1}; for(int z=0;z<4;z++)for(int s=1;s<full;s++){int j=__builtin_popcount(s);if(j==od[z]&&n-j<=6&&n-j>=1)ms[nm++]=s;}   // s = arms of the offset part
        #pragma omp parallel for schedule(dynamic,512) reduction(+:h[:9],un)
        for(uint64_t r=0;r<c;r++){ int a[8],ok=0; unrk(r,n,a);
            for(int q=0;q<nm&&!ok;q++){ int I[8],J[8],x=0,y=0,K=0; for(int b=0;b<n;b++)if(ms[q]>>b&1)J[y++]=a[b];else{I[x++]=a[b];K+=a[b]/2;} if(tst(De[x][rk(I,x)],K)&&tst(Om[y][rk(J,y)],K)){ok=1;h[y]++;} }
            for(int w=5;w<n&&!ok;w++)for(int s=1;s<full&&!ok;s++){ if(__builtin_popcount(s)!=w)continue; int I[8],J[8],x=0,y=0,K=0; for(int b=0;b<n;b++)if(s>>b&1)J[y++]=a[b];else{I[x++]=a[b];K+=a[b]/2;} if(K<WB&&tst(De[x][rk(I,x)],K)&&tst(getO(J,y),K)){ok=1;h[y]++;} }
            if(!ok&&tst(getO(a,n),0)){ok=1;h[0]++;}
            if(!ok){ un++;
                #pragma omp critical
                { for(int b=0;b<n;b++)fprintf(out,"%d%c",a[b],b<n-1?' ':'\n'); } } }
        fclose(out); printf("hub-zero, %d arms, lengths 2..%d: lists %lu, uncovered %ld; by size of offset part 1:%ld 2:%ld 3:%ld 4:%ld 5:%ld 6:%ld 7:%ld whole:%ld; %.0fs\n",n,M,(unsigned long)c,un,h[1],h[2],h[3],h[4],h[5],h[6],h[7],h[0],omp_get_wtime()-t0); return 0; }
    if(!strcmp(v[1],"more")){                            // more n M out: all (n+4)-lists, 2<=L_i<=M. Four arms with a special labeling plus n arms with hub zero?
        int n=atoi(v[2]),N=n+4; M=atoi(v[3]); FILE*out=fopen(v[4],"w"); if(!out||n<7||n>8)return 2; build(4,6); double t0=omp_get_wtime(); uint64_t c=cnt(n); uint64_t*B=calloc(c/64+1,8); long nb=0;
        #pragma omp parallel for schedule(dynamic,512) reduction(+:nb)
        for(uint64_t r=0;r<c;r++){ int a[12]; unrk(r,n,a); if(a[0]>1&&!hz(a,n)){ nb++; __atomic_fetch_or(&B[r>>6],1ull<<(r&63),__ATOMIC_RELAXED); } }
        uint64_t*F=malloc((nb+1)*8); long m=0; for(uint64_t r=0;r<c;r++)if(B[r>>6]>>(r&63)&1)F[m++]=r;
        fprintf(stderr,"no hub-zero labeling by the rules: %ld lists of %d arms, %.0fs\n",nb,n,omp_get_wtime()-t0);
        static int ms[1000],nm=0; for(int s=0;s<1<<N;s++)if(__builtin_popcount(s)==n)ms[nm++]=s; long hard=0,l2=0,un=0,small=0; int top=M<12?M:12;
        // part A: lists whose n smallest arms fail and whose longest arm is at least 13. part B (below): all arms at most 12
        #pragma omp parallel for schedule(dynamic,4) reduction(+:hard,l2,un)
        for(long f=0;f<m;f++){ int L[12]; unrk(F[f],n,L);
            for(L[n]=L[n-1];L[n]<=M;L[n]++)for(L[n+1]=L[n];L[n+1]<=M;L[n+1]++)for(L[n+2]=L[n+1];L[n+2]<=M;L[n+2]++)for(L[n+3]=L[n+2]>13?L[n+2]:13;L[n+3]<=M;L[n+3]++){ hard++; int ok=0;
                for(int q=0;q<nm&&!ok;q++){ int I[12],J[12],x=0,y=0,K=0; for(int b=0;b<N;b++)if(ms[q]>>b&1)J[y++]=L[b];else{I[x++]=L[b];K+=L[b]/2;} uint64_t r=rk(J,n); if(!(B[r>>6]>>(r&63)&1)&&tst(De[4][rk(I,4)],K))ok=1; }
                if(ok)continue; l2++;
                static const int od[]={5,6,3}; for(int z=0;z<3&&!ok;z++)for(int s=1;s<(1<<N)&&!ok;s++){ int j=od[z]; if(__builtin_popcount(s)!=j||N-j>8)continue; int I[12],J[12],x=0,y=0,K=0; for(int b=0;b<N;b++)if(s>>b&1){I[x++]=L[b];K+=L[b]/2;}else J[y++]=L[b]; if(K<WB&&tst(De[x][rk(I,x)],K)&&hz(J,y))ok=1; }
                if(!ok){ un++;
                    #pragma omp critical
                    for(int b=0;b<N;b++)fprintf(out,"%d%c",L[b],b<N-1?' ':'\n'); } } }
        double t1=omp_get_wtime(); long un2=0,l3=0; static int Q[1400000][12]; int L[12]; for(int i=0;i<N;i++)L[i]=2; for(;;){ memcpy(Q[small++],L,sizeof L); int i=N-1; while(i>=0&&L[i]==top)i--; if(i<0)break; int t=L[i]+1; for(;i<N;i++)L[i]=t; }
        #pragma omp parallel for schedule(dynamic,64) reduction(+:un2,l3)
        for(long g=0;g<small;g++){ int*L=Q[g],ok=0; for(int q=0;q<nm&&!ok;q++){ int I[12],J[12],x=0,y=0,K=0; for(int b=0;b<N;b++)if(ms[q]>>b&1)J[y++]=L[b];else{I[x++]=L[b];K+=L[b]/2;} uint64_t r=rk(J,n); if(!(B[r>>6]>>(r&63)&1)&&tst(De[4][rk(I,4)],K))ok=1; }
            if(ok)continue; l3++; static const int od[]={3,5,6,2}; for(int z=0;z<4&&!ok;z++)for(int s=1;s<(1<<N)&&!ok;s++){ int j=od[z]; if(__builtin_popcount(s)!=j||N-j>9)continue; int I[12],J[12],x=0,y=0,K=0; for(int b=0;b<N;b++)if(s>>b&1){I[x++]=L[b];K+=L[b]/2;}else J[y++]=L[b]; if(tst(De[x][rk(I,x)],K)&&hz(J,y))ok=1; }
            if(!ok){ un2++;
                #pragma omp critical
                for(int b=0;b<N;b++)fprintf(out,"%d%c",L[b],b<N-1?' ':'\n'); } }
        fclose(out); printf("%d arms, lengths 2..%d: %ld lists start with a failing %d-list; not solved by another choice of %d: %ld; not by any split: %ld | all arms <=%d: %ld lists, not 4+%d: %ld, not by any split: %ld | %.0fs\n",N,M,hard,n,n,l2,un,top,small,n,l3,un2,omp_get_wtime()-t0); return 0; }
    if(!strcmp(v[1],"pick")){                            // pick n k M out: k-lists, 2<=L_i<=M, in which no n arms have a hub-zero labeling by the rules
        int n=atoi(v[2]),k=atoi(v[3]); M=atoi(v[4]); FILE*out=fopen(v[5],"w"); if(!out||k>12||n>8||k<n)return 2; build(4,6); double t0=omp_get_wtime(); uint64_t c=cnt(n); uint64_t*B=calloc(c/64+1,8); long nb=0;
        #pragma omp parallel for schedule(dynamic,512) reduction(+:nb)
        for(uint64_t r=0;r<c;r++){ int a[12]; unrk(r,n,a); if(a[0]>1&&!hz(a,n)){ nb++; __atomic_fetch_or(&B[r>>6],1ull<<(r&63),__ATOMIC_RELAXED); } }
        uint64_t*F=malloc((nb+1)*8); long m=0; for(uint64_t r=0;r<c;r++)if(B[r>>6]>>(r&63)&1)F[m++]=r;
        long un[13]={0}; un[n]=nb;                       // un[j]: j-lists in which no n arms work; only those are extended by a longer arm
        #pragma omp parallel for schedule(dynamic,16) reduction(+:un[:13])
        for(long f=0;f<m;f++){ int L[13]; unrk(F[f],n,L); int d=n; if(d==k){
                #pragma omp critical
                for(int b=0;b<k;b++)fprintf(out,"%d%c",L[b],b<k-1?' ':'\n');
                continue; }
            L[d]=L[d-1]; for(;;){ if(L[d]>M){ if(--d<n)break; L[d]++; continue; }
                int ok=0,N=d+1; for(int s=1<<d;s<(1<<N)&&!ok;s++){ if(__builtin_popcount(s)!=n)continue; int J[12],y=0; for(int b=0;b<N;b++)if(s>>b&1)J[y++]=L[b]; uint64_t r=rk(J,n); ok=!(B[r>>6]>>(r&63)&1); }   // new subsets use the new arm
                if(ok){ L[d]++; continue; }
                un[N]++; if(N==k){
                    #pragma omp critical
                    for(int b=0;b<k;b++)fprintf(out,"%d%c",L[b],b<k-1?' ':'\n');
                    L[d]++; } else { L[d+1]=L[d]; d++; } } }
        fclose(out); printf("lengths 2..%d: lists without %d good arms:",M,n); for(int j=n;j<=k;j++)printf(" %d arms %ld;",j,un[j]); printf(" %.0fs\n",omp_get_wtime()-t0); return 0; }
    if(!strcmp(v[1],"explain")){                         // explain L1..L8 (sorted): every split and common value k the rules give
        int L[8],n=0; for(int i=0;i<8;i++)L[i]=atoi(v[2+i]); M=L[7]; build(4,4);
        for(int s=0;s<256;s++){ int p=__builtin_popcount(s); if(p<1||p>7)continue; int I[8],J[8],x=0,y=0; for(int b=0;b<8;b++)if(s>>b&1)I[x++]=L[b];else J[y++]=L[b]; if(p==1&&y==7)continue; W w=getD(I,x)&getO(J,y); if(HUB0)w&=one(0)|one(Kof(I,x)); if(!any(w))continue; n++;
            printf("alpha"); for(int i=0;i<x;i++)printf(" %d",I[i]); printf(" | offset"); for(int i=0;i<y;i++)printf(" %d",J[i]); printf(" | k"); for(int k=0,q=0;k<WB&&q<12;k++)if(tst(w,k)){printf(" %d",k);q++;} puts(""); }
        printf("splits found: %d\n",n); return !n; }
    if(!strcmp(v[1],"points")){                          // stdin: mask k L1..L8; is k a hub depth of the masked arms and an offset of the others?
        M=atoi(v[2]); build(4,4); static int q[2000000][10]; int n=0; while(n<2000000&&scanf("%d%d%d%d%d%d%d%d%d%d",q[n],q[n]+1,q[n]+2,q[n]+3,q[n]+4,q[n]+5,q[n]+6,q[n]+7,q[n]+8,q[n]+9)==10)n++; long bad=0;
        #pragma omp parallel for schedule(dynamic,8) reduction(+:bad)
        for(int i=0;i<n;i++){ int I[8],J[8],x=0,y=0; for(int b=0;b<8;b++)if(q[i][0]>>b&1)I[x++]=q[i][2+b];else J[y++]=q[i][2+b]; int a=tst(getD(I,x),q[i][1]),o=tst(getO(J,y),q[i][1]); if(!a||!o){ bad++;
            #pragma omp critical
            if(bad<6){ printf("FAIL alpha %d offset %d mask %d k %d:",a,o,q[i][0],q[i][1]); for(int b=0;b<8;b++)printf(" %d",q[i][2+b]); puts(""); } } }
        printf("points %d failures %ld\n",n,bad); return bad!=0; }
    M=atoi(v[2]); int sh=atoi(v[3]),ns=atoi(v[4]); FILE*out=fopen(v[5],"w"); if(!out)return 2; build(4,4); double t0=omp_get_wtime();
    static uint64_t T[8][400]; for(int i=0;i<8;i++)for(int x=1;x<=M;x++)T[i][x]=C[x-1+i][i+1];
    int sp[70],np=0; for(int m=0;m<256;m++)if(__builtin_popcount(m)==4)sp[np++]=m;
    static int pI[70][4],pJ[70][4]; static long hit[70]; long tot=0,s4=0,s5=0,un=0;
    for(int pass=0;pass<2;pass++){                       // pass 0 samples to order the splits, pass 1 is the full run
        for(int i=0;i<70;i++)for(int j=i+1;j<70;j++)if(hit[j]>hit[i]){long h=hit[i];hit[i]=hit[j];hit[j]=h;int s=sp[i];sp[i]=sp[j];sp[j]=s;}
        for(int q=0;q<70;q++){int x=0,y=0;for(int i=0;i<8;i++)if(sp[q]>>i&1)pI[q][x++]=i;else pJ[q][y++]=i;}
        int (*pre)[3]=0; long m=0; pre=malloc(sizeof(int[3])*C[M+2][3]); for(int a=2;a<=M;a++)for(int b=a;b<=M;b++)for(int d=b;d<=M;d++){pre[m][0]=a;pre[m][1]=b;pre[m][2]=d;m++;}
        long th[70]={0}; tot=s4=s5=un=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:tot,s4,s5,un,th[:70])
        for(long i=0;i<m;i++){ if(pass?i%ns!=sh:i%997)continue; int L[8]; L[0]=pre[i][0];L[1]=pre[i][1];L[2]=pre[i][2];
            for(L[3]=L[2];L[3]<=M;L[3]++)for(L[4]=L[3];L[4]<=M;L[4]++)for(L[5]=L[4];L[5]<=M;L[5]++)for(L[6]=L[5];L[6]<=M;L[6]++)for(L[7]=L[6];L[7]<=M;L[7]++){ tot++; int ok=0;
                for(int q=0;q<70;q++){ const int*I=pI[q],*J=pJ[q]; uint64_t x=T[0][L[I[0]]]+T[1][L[I[1]]]+T[2][L[I[2]]]+T[3][L[I[3]]],y=T[0][L[J[0]]]+T[1][L[J[1]]]+T[2][L[J[2]]]+T[3][L[J[3]]];
                    if(glue(De[4][x],Om[4][y],L[I[0]]/2+L[I[1]]/2+L[I[2]]/2+L[I[3]]/2)){ok=1;if(!pass)th[q]++;break;} }
                if(ok||!pass)continue; s4++;
                for(int s=0;s<256&&!ok;s++){ int p=__builtin_popcount(s); if(p!=3&&p!=5)continue; int I[8],J[8],x=0,y=0; for(int b=0;b<8;b++)if(s>>b&1)I[x++]=L[b];else J[y++]=L[b]; ok=glue(getD(I,x),getO(J,y),Kof(I,x)); }
                if(ok)continue; s5++;
                for(int s=0;s<256&&!ok;s++){ int p=__builtin_popcount(s); if(p!=2&&p!=6)continue; int I[8],J[8],x=0,y=0; for(int b=0;b<8;b++)if(s>>b&1)I[x++]=L[b];else J[y++]=L[b]; ok=glue(getD(I,p),getO(J,8-p),Kof(I,p)); }
                if(ok)continue; un++;
                #pragma omp critical
                fprintf(out,"%d %d %d %d %d %d %d %d\n",L[0],L[1],L[2],L[3],L[4],L[5],L[6],L[7]); } }
        free(pre); for(int q=0;q<70;q++)hit[q]=th[q]; }
    fclose(out); printf("level %d M=%d shard %d/%d: profiles %ld; not by 4+4 %ld; not by 3+5 either %ld; uncovered %ld; %.0fs\n",LEVEL,M,sh,ns,tot,s4,s5,un,omp_get_wtime()-t0); }
