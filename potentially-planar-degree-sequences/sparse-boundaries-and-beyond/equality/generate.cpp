// Untrusted witness producer. Usage: ./generate groups.txt > stream.bin
#include "finder.hpp"
#include <fstream>
static List h;
static long long total,miss;
static void emit(int n){
 ++total;
 if(!generate(h,n)){
   putchar(126);for(int j=1;j<n;j++)putchar(33); ++miss;
   fprintf(stderr,"external witness:");
   for(int i=0;i<n;i++)fprintf(stderr," %d",int(h[i]));
   fprintf(stderr,"\n"); return;
 }
 Step s=path[3];
 putchar(33+s.a); putchar(33+s.b); putchar(33+s.c);
 Tri face={s.a+s.b,s.a+s.c,s.b+s.c};
 for(int i=4;i<=n;i++){
   s=path[i];
   Tri p={0,1,2}; int perm=0;
   while(face[p[0]]+s.a!=s.y || face[p[1]]+s.b!=s.z || face[p[2]]+s.c!=s.w){
     bool ok=next_permutation(p.begin(),p.end());assert(ok);++perm;
   }
   // The dropped corner comes first in the serialized permutation.
   constexpr int code[6]={2,1,3,0,4,5};
   perm=code[perm];
   if(max({s.a,s.b,s.c})<=1)putchar(33+8*perm+4*s.c+2*s.a+s.b);
   else {putchar(33+66+perm);putchar(33+s.c);putchar(33+s.a);putchar(33+s.b);}
   face={s.y,s.z,s.a+s.b+s.c};
 }
}
static void visit(int n,int len,int start,int rem,int low,int cap){
 if(start==len){
   if(rem!=0)return;
   if(n<16){
     if(n>=10 && n-2*(count(h.begin(),h.begin()+n,3)/2)<=5)return;
     if(n<=9 && h[2]==n-1)return;
     if(n==9 && ((h[1]==8 && h[2]==7 && h[3]==4) ||
                  (h[0]==6 && h[4]==6)))return;
   }
   emit(n);return;
 }
 for(int d=min(cap,rem-low*(len-start-1));d>=low && d*(len-start)>=rem;d--){
   h[start]=d;
   visit(n,len,start+1,rem-d,low,d);
 }
}
int main(int argc,char**argv){
 assert(argc==2);
 for(int n=8;n<=15;n++)visit(n,n,0,6*n-12,3,n-1);
 fprintf(stderr,"Small orders: %lld records, %lld markers\n",total,miss);
 ifstream in(argv[1]);assert(in);
 int N,x,b,y;
 while(in>>N>>x>>b>>y){
   int n=N+2*x+b+2*y;
   assert(n>=16 && n<=MAXN);
   for(int a=2*x;a<=2*x+1;a++)for(int c=2*y;c<=2*y+1;c++){
     int z=n-a-b-c; assert(z>=0);
     fill(h.begin()+z,h.begin()+z+c,5);
     fill(h.begin()+z+c,h.begin()+n-a,4);
     fill(h.begin()+n-a,h.begin()+n,3);
     visit(n,z,0,6*n-12-3*a-4*b-5*c,6,n-1);
   }
 }
 assert(in.eof() && !fflush(stdout) && !ferror(stdout));
 fprintf(stderr,"All orders: %lld records, %lld markers\n",total,miss);
}
