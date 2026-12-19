// Third problem. External certificate generator only. The proofs recompute
// every outgoing edge from the official move and the relaxed board.
#include <vector>
#include <unordered_map>
#include <stdexcept>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_set>
using namespace std;
using Byte = unsigned char;
constexpr int cell(int x,int y){return 10+10*x+y;}
constexpr int S=cell(1,4), F=cell(2,4), U=cell(4,2), L=cell(3,4),
              A=cell(5,2), X=cell(4,4), B=cell(5,4), N=128;
constexpr int pool=0, dead=1, early=4;
constexpr int gate(int v){return v==U ? 1 : v==L ? 2 : 0;}
constexpr bool east(int v){return v>=cell(5,0)||v==X;}
constexpr bool board(int v){return east(v)||gate(v);}
constexpr bool beyond(int v){return east(v)&&v!=X&&v!=A&&v!=B;}
int delta[]={10,-1,1,-10,0};
bool legal[N],frag[N];
int goal[N],V[N],sizeV,adj[N][5];
int dist0(int p,int q){return abs(p/10-q/10)+abs(p%10-q%10);}
int H=34;


// Lower bound from unpaid visits and four kinds of writes.
// The last particle read is one additional tick.
constexpr int W=2; // western cells 2..5
bool zone(int p){return p>=W&&p<W+4;}
int proj(int v){return board(v)?v:W-1+min(4,dist0(v,U));}
int nbr[N][6];
int got(int v,int w){return (zone(v)?gate(w):zone(w)?gate(v):0)|(w==W+3?early:0);}
int D[8][N][8][4][4][4][4];
void init(){
 for(int x=0;x<11;x++)for(int y=0;y<8;y++){
  int v=cell(x,y);
  if((x==4&&y!=2&&y!=4)||(x==7&&(y==2||y==3||y==5)))continue;
  legal[v]=true;
  if(board(v))V[sizeV++]=v;
 }
 for(int p:{U,L,F,A,B,cell(6,4),cell(5,6),cell(6,6)})frag[p]=true;
 goal[cell(9,1)]=1;goal[cell(9,4)]=2;goal[cell(9,6)]=4;
 for(int v=0;v<N;v++)if(legal[v])
  for(int k=0;k<5;k++)if(legal[v+delta[k]])adj[v][k]=v+delta[k];
 for(int i=0;i<4;i++)V[sizeV++]=W+i;
 for(int v=0;v<N;v++)if(legal[v])for(int w:adj[v])if(w){
   auto &list=nbr[proj(v)];
   int q=proj(w);
   if(find(list,list+6,q)==list+6){
     int* e=find(list,list+6,0);if(e==list+6)throw "over";
     *e=q;
   }
 }

 // Shortest paths of length <= H use at most H transitions.
 for(int f=0;f<8;f++)for(int i=0;i<sizeV;i++){
  int v=V[i];
  for(auto &m:D[f][v])for(auto &a:m)for(auto &b:a)for(auto &c:b)for(int &e:c)e=100;
  D[0][v][0][0][0][0][0]=0;
 }
 for(int r=0;r<H;r++)for(int f=0;f<8;f++)for(int i=0;i<sizeV;i++)for(int w:nbr[V[i]]){
  int v=V[i];
  if(!w)continue;
  for(int m=0;m<8;m++)for(int u=0;u<4;u++)for(int a=0;a<4;a++)
   for(int l=0;l<4;l++)for(int b=0;b<4;b++){
    int &d=D[f][v][m][u][a][l][b];
    int deadline=0;
    if((u&&v==U&&w==A)||(a&&v==A&&beyond(w))||(l&&v==L&&w==X)||(b&&v==B&&beyond(w))){
      deadline=min({dist0(w,101),dist0(w,104),dist0(w,106)});
    }
    d=min(d,1+max(deadline,D[f&~got(v,w)][w][m&~goal[w]][u-(u&&v==U&&w==A)]
     [a-(a&&v==A&&beyond(w))][l-(l&&v==L&&w==X)][b-(b&&v==B&&beyond(w))]));
   }
 }
}

struct State{
 Byte v=S,m=7,hit=0,flags=0;
 array<Byte,3> p{};                  // sorted after each complete tick
 array<Byte,N> mark{};
 bool operator==(const State&)const=default;
};
void advance(State &s,bool relaxed){
 for(Byte &p:s.p){
  int q=s.mark[p];if(!q)continue;
  if(frag[p])s.mark[p]=0;
  if(goal[q]&~s.hit){s.hit|=goal[q];p=dead;}
  else p=(relaxed&&(gate(q)&s.flags))?pool:q;
 }
}
void moveTo(State &s,int w){
 if(w!=s.v)s.mark[s.v]=w;
 s.v=w;s.m&=~goal[w];
}

// Full key equality, never hash-only. Cache replacement can only cause recomputation.
uint64_t hashState(const State &s){
 uint64_t h=0;
 for(int p:s.p)h=h*131+p;
 for(int i=0;i<sizeV;i++)if(s.mark[V[i]])h=h*65537+V[i]*131+s.mark[V[i]];
 h=((h*131+s.v)*8+s.m)*8+s.hit;
 h=(h*8+s.flags)*0x9e3779b97f4a7c15ULL;
 h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;
 return h^(h>>27);
}

struct Hash {
 size_t operator()(const State& s) const {
    uint64_t h=hashState(s);
    for(int i=10;i<60;i++) if(s.mark[i]) h=h*65537+i*128+s.mark[i];
    return h;
 }
};

bool fit(const State& s,int t){
 int n=0,a=0,b=0,atU=0,atL=0;
 for(int p:s.p){
   if(p!=dead&&!beyond(p))n++;
   if(p==A)a++;
   if(p==B||p==X)b++;
   if(p==U)atU++;
   if(p==L)atL++;
 }
 for(int x=0;x<=n;x++){
   int u=max(0,x-a),l=max(0,n-x-b);
   int need=(s.flags&early) | ((u>atU&&!(s.flags&1))?1:0) | ((l>atL&&!(s.flags&2))?2:0);
   if(D[need][s.v][s.m][max(0,u-(s.mark[U]==A))][max(0,x-beyond(s.mark[A]))]
        [max(0,l-(s.mark[L]==X))][max(0,n-x-beyond(s.mark[B]))] < H-t) return true;
 }
 return false;
}

// Visit order matches Shadow.eastSucc, including the empty release first.
template<class Fcn>
bool eastEach(State s,Fcn visit) {
 int stock=count(s.p.begin(),s.p.end(),pool);
 advance(s,true);
 if(s.hit==7)return true;
 int opt=((s.mark[U]==A?1:0)|(s.mark[L]==X?2:0))&s.flags;
 for(int mask=0;mask<4;mask++){
   if((mask&opt)!=mask||((mask==3)?2:mask!=0)>stock)continue;
   State r=s;
   for(int g:{U,L})if(mask&gate(g)){
      *find(r.p.begin(),r.p.end(),pool)=r.mark[g];
      r.mark[g]=0;
   }
   int v=r.v;
   for(int w:nbr[v])if(w){
     State q=r;
     if(zone(v)||zone(w)){
       q.v=w;q.mark[v]=0;q.flags|=got(v,w)&3;
       if(w==W+3)q.flags&=~early;
       for(Byte &p:q.p)if(gate(p)&q.flags)p=pool;
     }else moveTo(q,w);
     sort(q.p.begin(),q.p.end());
     if(visit(q))return true;
   }
 }
 return false;
}

template<class Fcn>
void exactEach(const State& s,Fcn visit){
 for(int add=0;add<2;add++){
   if(add&&(s.p[0]!=pool||find(s.p.begin(),s.p.end(),S)!=s.p.end()))continue;
   State r=s;
   if(add)r.p[0]=S;
   advance(r,false);
   sort(r.p.begin(),r.p.end());
   for(int w:adj[s.v])if(w){
     State q=r;
     moveTo(q,w);
     if(board(s.v)!=board(w))q.flags|=gate(s.v)|gate(w);
     visit(q);
   }
 }
}

State project(State s){
 int captive=count(s.p.begin(),s.p.end(),S)+count(s.p.begin(),s.p.end(),F)
     +count(s.p.begin(),s.p.end(),pool);
 if(s.v!=S && s.v!=F && (s.mark[S]==0||s.mark[S]==F) && captive>(s.mark[F]!=0))
   s.flags|=early;
 s.v=proj(s.v);
 for(int i=0;i<60;i++)if(!board(i)||!board(s.mark[i]))s.mark[i]=0;
 for(Byte& p:s.p)if(p!=dead&&(!board(p)||(gate(p)&s.flags)))p=pool;
 sort(s.p.begin(),s.p.end());
 return s;
}

struct Val{int no=99,yes=-1,id=0;};
using Cache=unordered_map<State,Val,Hash>;
Cache saved,actual;
bool solve(const State& s,int t){
 if(s.hit==7)return true;
 if(t>=H||!fit(s,t))return false;
 Val& e=saved[s];
 if(e.no<=t)return false;
 if(e.yes>=t)return true;
 bool result=eastEach(s,[&](const State& q){return solve(q,t+1);});
 if(result)e.yes=max(e.yes,t);else e.no=min(e.no,t);
 return result;
}

bool late(const State& s,int t){
 return !s.flags && t+dist0(s.v,U)>=7 && t+dist0(s.v,L)>=8;
}

bool expandExact(const State& s,int t){
 if(s.hit==7)throw runtime_error("found a short win");
 if(t>=H||late(s,t))return false;
 if(s.flags && !solve(project(s),t))return false;
 auto& a=actual[s];
 if(a.no>t){
   a.no=t;
   exactEach(s,[&](const State& q){expandExact(q,t+1);});
 }
 return true;
}

// Allocate only states reachable along failure justifications. A reference
// may use a larger proved budget. The soundness proof inducts on actual time.
struct Book{
 Cache& cache;
 const char* stem;
 vector<const Cache::value_type*> nodes;
 long long pointers=0, cuts=0;
 int insert(const State& s,int t){
   auto it=cache.find(s);
   if(it==cache.end()||it->second.no>t)throw runtime_error("missing child");
   if(!it->second.id){
     nodes.push_back(&*it);
     it->second.id=int(nodes.size());
     if(nodes.size()>=0x7fffff)throw runtime_error("index overflow");
   }
   ++pointers;
   return it->second.id;
 }
 void row(ofstream& labels,ofstream& refs,size_t i,bool real,Book* right){
   auto& [s,e]=*nodes[i]; int t=e.no;
   array<Byte,128> raw=s.mark;
   raw[0]=H-t;raw[1]=s.m+8*(3^(s.flags&3))+8*(s.flags&4);
   raw[2]=s.v;raw[3]=real?count(s.p.begin(),s.p.end(),pool):0;
   raw[4]=7^s.hit;
   int at=5;
   for(int p:s.p)if(p>dead)raw[at++]=p;
   labels.write((char*)raw.data(),128);
   vector<int> out;
   if(real){
     exactEach(s,[&](const State& q){
       int k=t+1;
       if(q.hit==7)throw runtime_error("exact won");
       if(k>=H||late(q,k)){out.push_back(0);return;}
       auto j=actual.find(q);
       if(j!=actual.end() && j->second.no<=k){out.push_back(insert(q,k));return;}
       State r=project(q);
       if(!fit(r,k)){out.push_back(0);return;}
       out.push_back(0x800000|right->insert(r,k));
     });
   }else{
     bool win=eastEach(s,[&](const State& q){
       if(t+1>=H||!fit(q,t+1)){out.push_back(0);++cuts;}
       else out.push_back(insert(q,t+1));
       return false;
     });
     if(win)throw runtime_error("projected win");
   }
   if(out.empty()||out.size()>20)throw runtime_error("invalid arity");
   refs.put(char(out.size()));
   for(unsigned k:out)for(int j=0;j<3;j++)refs.put(char(k>>(8*j)));
 }
 void dump(Book* right=nullptr){
   ofstream labels(string(stem)+".bin",ios::binary), refs(string(stem)+".links",ios::binary);
   for(size_t i=0;i<nodes.size();i++)row(labels,refs,i,right!=nullptr,right);
   if(!labels||!refs)throw runtime_error("write failed");
   cout<<stem<<" records "<<nodes.size()<<", references "<<pointers<<", cuts "<<cuts<<endl;
 }
};

int main(){
 init();
 for(int v:{U,L}){
   State s;s.v=v;s.flags=gate(v);
   if(solve(s,v==U?7:8))throw runtime_error("late first arrival");
 }
 expandExact(State{},0);
 cout<<"candidate exact "<<actual.size()<<", east "<<saved.size()<<endl;
 Book left{actual,"Exact"},right{saved,"East"};
 for(int v:{U,L}){
   State s;s.v=v;s.flags=gate(v);
   right.insert(s,v==U?7:8);
 }
 left.insert(State{},0);
 left.dump(&right);
 right.dump();
}
