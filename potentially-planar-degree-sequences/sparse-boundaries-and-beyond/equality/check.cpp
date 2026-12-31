// Independent forward replay. Does not link the finder.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <cassert>
#include <array>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using List=vector<int>;
long long seen=0, seeds=0,offset=0;
int get(){
 int x=getchar();
 assert(33<=x && x<=126); offset++;
 return x-33;
}
void check(const List& h) {
 ++seen;
 int p=h.size();
 int a=get();
 if(a==93){
   assert(p<=13); ++seeds;
   for(int i=1;i<p;++i)assert(get()==0);
   for(int d:h)cout<<d<<" ";
   cout<<"\n";return;
 }
 int b=get(),c=get();
 int d[48]={},cost=0;
 auto edge=[&](int u,int v,int w){
   assert(0<=u && 0<=v && u<p && v<p && u!=v && w>=0);
   d[u]+=w;d[v]+=w;cost+=max(0,w-1);
 };
 edge(0,1,a);edge(0,2,b);edge(1,2,c);
 const int orders[6][3]={{0,1,2},{1,0,2},{2,0,1},{2,1,0},{1,2,0},{0,2,1}};
 array<int,3> f={0,1,2};
 for(int i=3;i<p;i++){
    int k=get(),perm;
    if(k<48){perm=k/8;a=(k/4)%2;b=(k/2)%2;c=k%2;}
    else{assert(66<=k && k<=71);perm=k-66;a=get();b=get();c=get();}
    auto t=orders[perm];
    edge(i,f[t[0]],a);edge(i,f[t[1]],b);edge(i,f[t[2]],c);
    f={f[t[1]],f[t[2]],i};
 }
 sort(d,d+p,greater<int>());
 assert(equal(h.begin(),h.end(),d) && cost<=(p-6)/2);
}
// Enumerate all suffixes. A separate coefficient calculation counts each batch.
long long batches=0;
void walk(List& h,const List& tail,int k,int s,int lo,int hi){
 if(k==0){
   if(s!=0)return;
   ++batches;
   if(tail.empty() && h.size()<=15){
     int p=h.size();
     if(p>=10 && p-2*(count(h.begin(),h.end(),3)/2)<6)return;
     if(p<=9){
       List g(p,3);g[0]=g[1]=g[2]=p-1;
       if(h==g || h==List{8,8,7,4,3,3,3,3,3} || h==List{6,6,6,6,6,3,3,3,3})return;
     }
   }
   h.insert(h.end(),tail.begin(),tail.end());
   check(h);h.resize(h.size()-tail.size());return;
 }
 int upper=min(hi,s-(k-1)*lo),lower=max(lo,(s+k-1)/k);
 for(int j=upper;j>=lower;--j){
   h.push_back(j); walk(h,tail,k-1,s-j,lo,j); h.pop_back();
 }
}
long long countWays(int k,int s,int gap){
 if(s<0 || k*gap<s)return 0;
 vector<vector<long long>> a(k+1,vector<long long>(s+1));
 a[0][0]=1;
 for(int v=0;v<=min(s,gap);v++)
  for(int i=1;i<=k;i++)
   for(int u=v;u<=s;u++)a[i][u]+=a[i-1][u-v];
 return a[k][s];
}
void batch(int p,int lo,int n3=0,int n4=0,int n5=0){
 List tail(n5,5),h;
 tail.insert(tail.end(),n4,4);tail.insert(tail.end(),n3,3);
 int k=p-n3-n4-n5,s=6*p-12-3*n3-4*n4-5*n5;
 assert(0<=k && k<=p && p<=48);
 batches=0;
 walk(h,tail,k,s,lo,p-1);
 assert(batches==countWays(k,s-k*lo,p-1-lo));
}
int main(int argc,char**argv){
 assert(argc==2);
 for(int p=8;p<=15;p++){
   auto start=seen;
   batch(p,3);
   cerr<<"p="<<p<<" all="<<batches<<" required="<<seen-start<<" end="<<offset<<"\n";
 }
 long long small=seen;
 cerr<<"First part "<<small<<" markers "<<seeds<<" bytes "<<offset<<"\n";
 set<array<int,4>> keys;
 ifstream in(argv[1]);assert(in);
 int N,x,b,y,largest=0;
 while(in>>N>>x>>b>>y){
    assert(keys.insert({N,x,b,y}).second);
    int p=N+2*x+b+2*y;
    assert(16<=p && p<=48 && N+b+2*y>=6);
    largest=max(largest,p);
    for(int i:{0,1})for(int j:{0,1})batch(p,6,2*x+i,b,2*y+j);
 }
 assert(in.eof() && getchar()==EOF && !ferror(stdin));
 cerr<<"Groups "<<keys.size()<<" lists "<<seen-small<<" largest order "<<largest<<"\n";
 cerr<<"Checked "<<seen-seeds<<" chains. Check "<<seeds<<" seed markers separately.\n";
 assert(small==11055 && keys.size()==2823 && seen-small==2934493 && seeds==27);
}
