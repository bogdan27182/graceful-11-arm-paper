// Exhaustive check of short sorted 8-tuples using the nested path construction.
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#ifdef NDEBUG
#error assertions are mandatory
#endif
static uint64_t bank[2048];
static int nb, total, explicit_count, a[8], w[8], order[8], R[8];
static uint64_t key(const int *x){
 uint64_t n=0;
 for(int i=0;i<8;i++){assert(x[i]>=2&&x[i]<=30&&(!i||x[i]>=x[i-1]));n=n*32+x[i];}
 return n;
}
static void read_bank(const char *file){
 FILE *f=fopen(file,"r");assert(f);
 char code;
 while(fscanf(f," %c",&code)==1){
  int x[8],n,m=0,labels[241]={0},edges[241]={0};
  assert(code=='Z'&&fscanf(f,"%d",&n)==1&&n==8);
  for(int j=0;j<8;j++){assert(fscanf(f,"%d",&x[j])==1&&x[j]>=2&&x[j]<=30);m+=x[j];}
  for(int j=0;j<8;j++){
   int u=0;
   for(int k=0;k<x[j];k++){
    int v;assert(fscanf(f,"%d",&v)==1&&v>=1&&v<=m&&!labels[v]++);
    int d=abs(v-u);assert(d>=1&&d<=m&&!edges[d]++);u=v;
   }
  }
  assert(nb<2048);bank[nb++]=key(x);
 }
 assert(feof(f));fclose(f);
}
static int place(int i,int lo,int hi,int n,int mass,int early,unsigned diffs){
 int j=order[i],len=w[i];
 for(unsigned b=diffs;b;b&=b-1){
  int k=__builtin_ctz(b);
  int v=j<0?R[k]:mass+R[0]+1+j-R[k];
  if(v<lo||v>hi)continue;
  if(i+1==n)return 1;
  for(int h=0;h<2;h++){
   int p=h?hi-v:v-lo;
   if(2*p>=len||len==4*p+1)continue;
   if(place(i+1,lo+(len+1-h)/2,hi-(len+h)/2,n,mass,early,diffs^(1u<<k)))return 1;
  }
 }
 return 0;
}
static int tails(unsigned left,int n,int cut,int mass,unsigned early){
 if(!left){
  assert(n>=5&&n<=7);
  if(early||w[n-1]<=cut)return 0;
  int q=0;
  for(int i=n-1;i>=0;i--)R[i]=(q+=w[i]);
  return place(0,cut+1,cut+q,n,mass,0,(1u<<n)-1);
 }
 assert(n>=0&&n<7);
 int prev=0;
 for(unsigned b=left;b;b&=b-1){
  int j=__builtin_ctz(b);if(prev==a[j])continue;prev=a[j];
  for(unsigned bit=(early<<1)|1;bit;bit&=bit-1){
   int r=__builtin_ctz(bit)-1;order[n]=r;w[n]=a[j]-(r>=0);
   if(tails(left^(1u<<j),n+1,cut,mass,r<0?early:early^(1u<<r)))return 1;
  }
 }
 return 0;
}
static int valid(void){
 uint64_t k=key(a);
 for(int j=0;j<nb;j++)if(k==bank[j]){explicit_count++;return 1;}
 for(int e=0;e<=2;e++)for(int size=3;size>=1;size--)for(unsigned mask=1;mask<256;mask++){
  if(__builtin_popcount(mask)!=size)continue;
  int cut=0,mass=0,val=0,last=0;
  for(int i=0;i<8;i++)if(mask&(1u<<i)){
   if(i&&a[i-1]==a[i]&&!(mask&(1u<<(i-1))))goto skip;
   last=a[i];mass+=last;cut+=last/2;val=val*10+last;
  }
  if(size==2&&last==2)continue;
  if(size==3&&last<=6)switch(val){
   case 222:case 223:case 224:case 226:case 233:case 244:case 333:case 344:case 444:case 445:case 446:continue;
  }
  if(tails(255^mask,0,cut,mass,(1u<<e)-1))return 1;
  skip:;
 }
 return 0;
}
static void enumerate(int n,int lo){
 if(n==8){assert(valid());total++;return;}
 for(int j=lo;j<=12;j++){a[n]=j;enumerate(n+1,j);}
}
int main(void){
 read_bank("short8.txt");read_bank("selected8.txt");
 enumerate(0,2);assert(total==43758);
 printf("PASS %d short lists, %d via explicit labelings\n",total,explicit_count);
}
