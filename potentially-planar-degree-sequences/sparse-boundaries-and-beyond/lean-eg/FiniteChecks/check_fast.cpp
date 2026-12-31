// Finite positive certificates for the half-budget upper bound.
// c++ -O3 -std=c++17 check_fast.cpp -o check_fast && ./check_fast 8 31
// No external libraries. Check every witness by inserting vertices in faces.
// The weights give multiplicities on a stacked triangulation, with weight 0
// allowed. A weight k>=1 keeps its edge and contributes k-1 two-edge paths.
// See the manuscript, Section 4.1, for the separate family g_p.
#ifdef NDEBUG
#error Run with assert enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <vector>
using namespace std;
#ifdef HALF_BUDGET_LIBRARY
constexpr int MAXN=64;
#else
constexpr int MAXN=37;
#endif
using List=array<unsigned char,MAXN>;
using Tri=array<int,3>;
struct Step {int x,y,z,w,a,b,c;};
Step path[MAXN+1]; // At m>3, peel x onto the target facial orders y,z,w.
struct Memo { uint64_t code; Step move; };
Memo memo[1<<20]; // Hash collisions can only hurt finding a witness; every
                  // positive answer requires an independent degree replay.
static inline Tri desc(int a,int b,int c){
 if(a<b)swap(a,b);
 if(b<c)swap(b,c);
 if(a<b)swap(a,b);
 return {a,b,c};
}
struct Move {int a,b,c,extra; Tri left;};
#ifdef HALF_BUDGET_LIBRARY
#include <memory>
unique_ptr<vector<Move>[]> buckets[MAXN][MAXN];
#else
vector<Move> moves[MAXN][MAXN][MAXN][MAXN];
#endif
const vector<Move>& options(int x,int y,int z,int w) {
#ifdef HALF_BUDGET_LIBRARY
 assert(0<=x && x<MAXN && 0<=y && y<MAXN && 0<=z && z<MAXN && 0<=w && w<MAXN);
 auto& block=buckets[x][y];
 if (!block)block=make_unique<vector<Move>[]>(MAXN*MAXN);
 auto& v=block[z*MAXN+w];
#else
 auto& v=moves[x][y][z][w];
#endif
 if(v.empty()){
  for(int a=0;a<=min(x,y);a++)
   for(int b=0;b<=min(x-a,z);b++){
    int c=x-a-b;
    if(c>w)continue;
    int extra=x-(a>0)-(b>0)-(c>0);
    v.push_back({a,b,c,extra,desc(y-a,z-b,w-c)});
   }
  sort(v.begin(),v.end(),[](const Move& l, const Move& r){
   return (l.extra==r.extra)? l.left<r.left : l.extra<r.extra;
  });
 }
 return v;
}
static inline List omit(const List& O,int n,int idx) {
 assert(0<=idx && idx<n && n<=MAXN);
 List R{};
 memcpy(R.data(),O.data(),idx);
 memcpy(R.data()+idx,O.data()+idx+1,n-idx-1);
 return R;
}
// O contains m-3 further degrees. H is the residual sum.
bool solve(Tri T, const List& O,int m,int H,int b){
 const int n=m-3;
 if(H>6*m-12+2*b || T[0]>m-1+b || (n && O[0]>m-1+b)) return false;
 if(!n){
  int a=H/2-T[2], d=H/2-T[1], c=H/2-T[0];
  if(c<0 || H/2-(a>0)-(d>0)-(c>0)>b) return false;
  path[m]={0,T[0],T[1],T[2],a,d,c}; return true;
 }
 uint64_t code=b+65;
 for(int u:T) code=code*41+u;
 for(int i=0;i<n;i++) code=code*0x9e3779b97f4a7c15ULL+O[i];
 code^=code>>26;
 Memo& mem=memo[code&((1<<20)-1)];
 if(code!=0 && code==mem.code){
  Step s=mem.move;
  if(s.x<0)return false;
  for(int j=0;j<n;j++) if(O[j]==s.w && desc(s.x,s.y,s.z)==T){
   int e=s.x-(s.a>0)-(s.b>0)-(s.c>0);
   if(b>=e && solve(desc(s.y-s.a,s.z-s.b,s.w-s.c),
                    omit(O,n,j),m-1,H-2*s.x,b-e)){
    path[m]=s; return true;
   }
   break;
  }
 }
 for(int i=2;i>=0;i--){
  int x=T[i], y=T[i==0?1:0], z=T[i==2?1:2];
  if(x>b+3 || (i<2 && T[i]==T[i+1])) continue;
  for(int j=0;j<n;j++){
   const int w=O[j];
   if((j && w==O[j-1]) || x>y+z+w) continue;
   auto other=omit(O,n,j);
   for(const auto& t:options(x,y,z,w)){
    if(t.extra>b) break;
    if(solve(t.left,other,m-1,H-2*x,b-t.extra)){
     path[m]={x,y,z,w,t.a,t.b,t.c}; mem={code,path[m]}; return true;
    }
   }
  }
 }
 mem={code,{-1,0,0,0,0,0,0}}; return false;
}
bool generate(const List& h,int n){
 const int b=(n-4)/2;
 for(int i=n-1;i>=0;i--){
  int x=h[i];
  if((i<n-1 && x==h[i+1])|| x>b+3) continue;
  auto rem=omit(h,n,i);
  for(int j=0;j<n-1;j++){
   if(j && rem[j]==rem[j-1])continue;
   for(int k=j+1;k<n-1;k++){
    if(k>j+1 && rem[k]==rem[k-1])continue;
    for(int l=k+1;l<n-1;l++){
     if(l>k+1 && rem[l]==rem[l-1])continue;
     int y=rem[j],z=rem[k],w=rem[l];
     List other=omit(omit(omit(rem,n-1,l),n-2,k),n-3,j);
     for(const auto& t:options(x,y,z,w)){
      if(t.extra>b)break;
      if(solve(t.left,other,n-1,6*n-12-2*x,b-t.extra)){
       path[n]={x,y,z,w,t.a,t.b,t.c}; return true;
      }
     }
    }
   }
  }
 }
 return false;
}
// Independent replay. Grow a triangle, keeping the three labels of a facial
// triangle available at every step. All weights, including zero, assigned
// before deleting edges and replacing duplicates by degree-two paths.
void check(const List& h,int n){
 int d[MAXN]={},cost=0;
 auto add=[&](int i,int j,int k){
  assert(i>=0 && j>=0 && i<n && j<n && i!=j && k>=0);
  d[i]+=k;d[j]+=k;cost+=max(0,k-1);
 };
 add(0,1,path[3].a);add(0,2,path[3].b);add(1,2,path[3].c);
 Tri face={0,1,2};
 for(int m=3;m<n;m++){
  auto s=path[m+1];
  bool ok=false;
  sort(face.begin(),face.end());
  do {
   if(d[face[0]]+s.a==s.y && d[face[1]]+s.b==s.z && d[face[2]]+s.c==s.w){
    ok=true;break;
   }
  }while(next_permutation(face.begin(),face.end()));
  assert(ok);
  add(m,face[0],s.a); add(m,face[1],s.b); add(m,face[2],s.c);
  assert(d[m]==s.x);
  face[2]=m; // The new vertex and the first two old vertices bound a face.
 }
 sort(d,d+n,greater<int>());
 assert(equal(d,d+n,h.begin()) && cost<=(n-4)/2);
}
#ifndef HALF_BUDGET_LIBRARY
long long count_dp(int p){
 long long counts[MAXN+1][MAXN*6+1]={};
 counts[0][0]=1;
 for(int d=3;d<p;d++)
  for(int k=1;k<=p;k++)
   for(int s=d;s<=6*p-12;s++)counts[k][s]+=counts[k-1][s-d];
 return counts[p][6*p-12];
}
List h,prevH;
long long cases,special;
void visit(int p,int i,int sum,int upper){
 if(i==p) {
  assert(sum==0);
  int s=0;
  for(int j=0;j<p;j++){s+=h[j];assert(h[j]>=3 && h[j]<p && (!j || h[j]<=h[j-1]));}
  assert(s==6*p-12 && (!cases || lexicographical_compare(h.begin(),h.begin()+p,prevH.begin(),prevH.begin()+p)));
  prevH=h;
  cases++;
  if(h[2]==p-1 && h[3]==3) { special++; return; }
  if(!generate(h,p)){
   fprintf(stderr,"No certificate:");
   for(int j=0;j<p;j++)fprintf(stderr," %d",int(h[j]));
   fprintf(stderr,"\n");abort();
  }
  check(h,p);
  return;
 }
 for(int d=min(upper,sum-3*(p-i-1));d>=3 && d*(p-i)>=sum;d--){
  h[i]=d;visit(p,i+1,sum-d,d);
 }
}
int main(int argc,char**argv){
 assert(argc==3);
 auto arg=[](const char *ptr) {
  int val=0;
  for(;*ptr;ptr++){assert(*ptr>='0' && *ptr<='9'); val=val*10+*ptr-'0';assert(val<=31);}
  return val;
 };
 int lo=arg(argv[1]),hi=arg(argv[2]);assert(lo>=8 && lo<=hi && hi<=31);
 puts("p lists checked_stacked explicit_g_p seconds");
 for(int p=lo;p<=hi;p++){
  auto t=chrono::steady_clock::now();
  cases=special=0;
  visit(p,0,6*p-12,p-1);
  assert(special==1 && cases==count_dp(p));
  printf("%d %lld %lld %lld %.3f\n",p,cases,cases-special,special,
   chrono::duration<double>(chrono::steady_clock::now()-t).count()); fflush(stdout);
 }
}
#endif
