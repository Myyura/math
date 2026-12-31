// Generate certificates for the Lean checker, in descending lexicographic
// order. Compile this file by itself with C++17 and assertions enabled.
// The finder is not trusted. Lean compares every decoded result with its
// own enumeration. No C++ function is linked into the checker.
#define HALF_BUDGET_LIBRARY
#include "check_fast.cpp"
#include <fstream>
#include <string>
using namespace std;

using StepData = array<int,4>;
constexpr int perms[6][3] = {
  {0,1,2},{1,0,2},{2,0,1},{2,1,0},{1,2,0},{0,2,1}
};
static void putByte(string& out, int k) {
  assert(0<=k && k<=90);
  out.push_back(char(k+33));
}
static void putStep(string& out, int p, int x,int y,int z) {
  // Bits 0,1,2 of a small opcode are the three edge multiplicities.
  if (max(x,max(y,z))<=1) {
    putByte(out,8*p+4*x+2*y+z);
  } else if (x==2 && y==1 && z==1) putByte(out,48+3*p);
  else if (x==1 && y==2 && z==1) putByte(out,49+3*p);
  else if (x==1 && y==1 && z==2) putByte(out,50+3*p);
  else {
    putByte(out,66+p);putByte(out,x);putByte(out,y);putByte(out,z);
  }
}
static void record(string& out,int n){
  const auto seed=path[3];
  putByte(out,seed.a);putByte(out,seed.b);putByte(out,seed.c);
  Tri t={seed.a+seed.b,seed.a+seed.c,seed.b+seed.c};
  for(int m=4;m<=n;m++){
    const Step& s=path[m];
    int p=0;
    // The next face retains the old vertices that receive s.a and s.b.
    while(p<6 && !(t[perms[p][0]]+s.c==s.w && t[perms[p][1]]+s.a==s.y &&
                   t[perms[p][2]]+s.b==s.z))p++;
    assert(p<6);
    putStep(out,p,s.c,s.a,s.b);
    t={s.y,s.z,s.a+s.b+s.c};
  }
}
static List target;
static long long total,skip;
static void lists(int n,int i,int sum,int maxVal,string& out){
  if(i==n){
    assert(sum==0);
    if(target[2]==n-1 && target[3]==3){skip++;return;}
    if(!generate(target,n)){fprintf(stderr,"missing certificate in order %d\n",n);abort();}
    check(target,n);
    record(out,n);
    total++;
    return;
  }
  for(int d=min(maxVal,sum-3*(n-i-1));d>=3 && d*(n-i)>=sum;d--){
    target[i]=d;
    lists(n,i+1,sum-d,d,out);
  }
}

static void high(int p,int z,int i,int sum,int maxVal,string& out){
  if(i==z){
    if(sum!=0)return;
    if(!generate(target,p)){fprintf(stderr,"missing certificate in order %d\n",p);abort();}
    check(target,p);
    record(out,p);
    total++;
    return;
  }
  for(int d=min(maxVal,sum-6*(z-i-1));d>=6 && d*(z-i)>=sum;d--){
    target[i]=d;
    high(p,z,i+1,sum-d,d,out);
  }
}
static int groups(const string& filename,bool extra=false){
  ifstream f(filename);assert(f);
  ofstream dest(extra ? "Extra.txt" : "Groups.txt",ios::binary); assert(dest);
  int count=0,N,x,b,y;
  while(f>>N>>x>>b>>y){
    const int p=N+2*x+b+2*y; assert(8<=p && p<=MAXN);
    string out;
    for(int alpha=0;alpha<=1;alpha++)for(int gamma=0;gamma<=1;gamma++){
      int z=N-alpha-gamma,c=2*y+gamma,a=2*x+alpha;
      if(z<0)continue;
      assert(z+c+b+a==p);
      fill(target.begin()+z,target.begin()+z+c,5);
      fill(target.begin()+z+c,target.begin()+z+c+b,4);
      fill(target.begin()+z+c+b,target.begin()+p,3);
      high(p,z,0,6*p-12-3*a-4*b-5*c,p-1,out);
    }
    dest.write(out.data(),out.size());assert(dest);count++;
  }
  assert(f.eof());
  if(extra)assert(count==1045 && total==8293049);
  else assert(count==793 && total==10054319);
  printf("groups=%d checked=%lld bytes=%lld\n",count,total,(long long)dest.tellp());
  dest.close(); assert(dest);
  return 0;
}
int main(int argc,char**argv){
  assert(argc==3);
  if(string(argv[1])=="--extra")return groups(argv[2],true);
  if(string(argv[1])=="--groups")return groups(argv[2]);
  int lo=stoi(argv[1]), hi=stoi(argv[2]);
  assert(lo>=8 && lo<=hi && hi<=31);
  for(int n=lo;n<=hi;n++){
    string out;total=skip=0;
    lists(n,0,6*n-12,n-1,out);
    assert(skip==1);
    ofstream f("Order"+to_string(n)+".txt",ios::binary);
    f.write(out.data(),out.size());f.close();assert(f);
    printf("p=%d checked=%lld symmetric=%lld bytes=%zu\n",n,total,skip,out.size());
    fflush(stdout);
  }
}

