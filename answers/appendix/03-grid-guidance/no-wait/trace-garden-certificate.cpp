// C++17. Trace Garden, level 3. See the accompanying reference answer for the completeness proof.
// The depth-first search has no transposition table, hashing, or time limit.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

using Triple = std::array<int,3>;
constexpr int N=79, H=36, INF=100;
constexpr char witness[]="UERURRRURRRRLLLDLLEREUURDDLLRRURRRDDDDDU";

struct Board {
    int index[88], neighbor[N][4], flower[N]{}, distance[N][N], nearest[N];
    bool fragile[N]{};
    int source;
    Triple goals;
    Board() {
        std::fill_n(index,88,-1);
        int count=0;
        for(int y=0;y<8;y++) for(int x=0;x<11;x++) {
            if((x==4 && y!=2 && y!=4) || (x==7 && (y==2 || y==3 || y==5))) continue;
            index[11*y+x]=count++;
        }
        if(count!=N) std::abort();
        for(int z=0;z<88;z++) if(index[z]>=0) {
            int p=index[z],x=z%11,y=z/11;
            neighbor[p][0]=y>0?index[z-11]:-1; neighbor[p][1]=x<10?index[z+1]:-1;
            neighbor[p][2]=y<7?index[z+11]:-1; neighbor[p][3]=x>0?index[z-1]:-1;
        }
        source=index[45]; goals={index[20],index[53],index[75]};
        for(int i=0;i<3;i++) flower[goals[i]]=1<<i;
        for(int z:{46,47,26,27,49,50,71,72}) fragile[index[z]]=true;
        for(int p=0;p<N;p++) {
            std::fill_n(distance[p],N,INF); distance[p][p]=0;
            for(int q:neighbor[p]) if(q>=0) distance[p][q]=1;
        }
        for(int k=0;k<N;k++) for(int p=0;p<N;p++) for(int q=0;q<N;q++)
            distance[p][q]=std::min(distance[p][q],distance[p][k]+distance[k][q]);
        for(int p=0;p<N;p++)
            nearest[p]=std::min({distance[p][goals[0]],distance[p][goals[1]],distance[p][goals[2]]});
    }
} b;

// Reverse BFS for the abstract transport problem. The first 'bound' markers must
// follow every departure from their cell, except on flowers or if a fragile arrow is taken.
struct Table {
    int bound;
    std::vector<int> rank;
    std::vector<Triple> triples;
    std::vector<uint8_t> remaining;
    static int index(Triple v) { return (v[0]*N+v[1])*N+v[2]; }
    int state(int p, Triple v) const { return N*rank[index(v)]+p; }
    int cost(int p, Triple v) const { return remaining[state(p,v)]; }

    explicit Table(int k):bound(k),rank(N*N*N,-1) {
        for(int i=0;i<N;i++) for(int j=0;j<N;j++) for(int l=0;l<N;l++) {
            Triple v={i,j,l};
            std::sort(v.begin(),v.begin()+k);
            std::sort(v.begin()+k,v.end());
            int canonical=index(v);
            if(rank[canonical]<0) {
                rank[canonical]=int(triples.size()); triples.push_back(v);
            }
            rank[index({i,j,l})]=rank[canonical];
        }
        remaining.assign(N*triples.size(),255);
        std::vector<int> queue;
        auto add=[&](int p, Triple v, int d) {
            int id=state(p,v);
            if(remaining[id]==255) {
                if(d>=255) std::abort();
                remaining[id]=uint8_t(d); queue.push_back(id);
            }
        };
        Triple goal=b.goals;
        do { for(int p=0;p<N;p++) add(p,goal,0); }
        while(std::next_permutation(goal.begin(),goal.end()));
        for(size_t head=0;head<queue.size();head++) {
            int id=queue[head],p=id%N;
            Triple v=triples[id/N];
            int eligible=0;
            for(int i=0;i<3;i++) if(v[i]==p) eligible|=1<<i;
            for(int q:b.neighbor[p]) if(q>=0) {
                // Reverse the player edge q -> p.
                bool stayed=false;
                for(int i=0;i<k;i++) if(v[i]==q && !b.flower[q]) stayed=true;
                for(int mask=eligible;;mask=(mask-1)&eligible) {
                    bool capacity=!b.fragile[q] || (mask & (mask-1))==0;
                    if(capacity && (!stayed || (b.fragile[q] && mask))) {
                        Triple prev=v;
                        for(int i=0;i<3;i++) if(mask & (1<<i)) prev[i]=q;
                        add(q,prev,remaining[id]+1);
                    }
                    if(!mask) break;
                }
            }
        }
    }
};

struct Marker {
    int pos=b.source, hops=0, write=0, low=1, high=H;
    bool intact=false; // skipped a still-unconsumed fragile write made while parked here
    int latest() const { return std::max(write+1,high+hops-1); }
};
struct Witness {
    std::vector<int> direction, masks;
    bool check() {
        int p=b.source,arrow[N],places[3]={-1,-1,-1},count=0,flowers=0;
        std::fill_n(arrow,N,-1);
        for(char action:witness) {
            if(!action) break;
            if(action=='E') {
                if(count==3 || std::find(places,places+3,b.source)!=places+3) return false;
                places[count++]=b.source; continue;
            }
            int d=action=='U'?0:action=='R'?1:action=='D'?2:3;
            int q=b.neighbor[p][d]; if(q<0) return false;
            for(int i=0;i<count;i++) {
                int s=places[i]; if(s<0 || arrow[s]<0) continue;
                int w=arrow[s]; masks[w]|=1<<i;
                if(b.fragile[s]) arrow[s]=-1;
                s=b.neighbor[s][direction[w]]; places[i]=s;
                if(b.flower[s] && !(flowers & b.flower[s])) {
                    flowers|=b.flower[s]; places[i]=-1;
                    std::printf("bloom at move %zu\n",direction.size()+1);
                }
            }
            arrow[p]=int(direction.size()); direction.push_back(d); masks.push_back(0); p=q;
        }
        return count==3 && flowers==7 && direction.size()==37;
    }
};
using Markers=std::array<Marker,3>;
struct Search {
    const std::vector<Table>& tables;
    const int horizon;
    const int prefix;
    const Witness* pin;
    Triple oldHops[N]{}; // zero if this token did not use the last write here
    uint64_t nodes=0,terminals=0;
    void visit(int used,int player,Markers a) {
        nodes++;
        Triple v; int count=0,tail=2,flowers=0;
        for(auto m:a) {
            flowers|=b.flower[m.pos];
            if(m.hops && m.latest()<=used+1) v[count++]=m.pos;
            else v[tail--]=m.pos;
        }
        if(flowers==7) { terminals++; return; }
        // One final physical tick is required after the last write that a spark reads.
        if(tables[count].cost(player,v)>horizon-1-used || used>=horizon-1) return;
        int t=used+1,eligible=0;
        Triple previous=oldHops[player];
        for(int i=0;i<3;i++) {
            if(previous[i]) a[i].high=std::min(a[i].high,t-previous[i]+1);
            if(a[i].high<a[i].low) return;
            if(a[i].pos==player) eligible|=1<<i;
        }
        for(int mask=eligible;;mask=(mask-1)&eligible) {
            bool ok=!b.fragile[player] || (mask & (mask-1))==0;
            if(pin && pin->masks[used]!=mask) ok=false;
            bool skipped=false;
            for(int i=0;i<3;i++) if(!a[i].hops) {
                if(!(mask & (1<<i))) skipped=true;
                else if(skipped) ok=false; // first source writes are nondecreasing in release order
            }
            if(ok) {
                Markers after=a; Triple written{};
                for(int i=0;i<3;i++) {
                    Marker& m=after[i];
                    if(mask & (1<<i)) {
                        if(!m.hops) m.low=std::max(m.low,t+1);
                        m.write=t; written[i]=++m.hops; m.intact=false;
                    } else if(m.pos==player && m.hops) m.intact=(mask==0);
                }
                oldHops[player]=written;
                for(int d=0;d<4;d++) {
                    int q=b.neighbor[player][d];
                    if(q<0 || (pin && pin->direction[used]!=d)) continue;
                    if(prefix>=0 && ((used==0 && prefix/4!=d)||(used==1 && prefix%4!=d))) continue;
                    Markers next=after; bool feasible=true;
                    for(int i=0;i<3;i++) {
                        Marker& m=next[i]; if(mask & (1<<i)) m.pos=q;
                        if(!m.hops) continue;
                        int deadline=horizon-b.nearest[m.pos];
                        if(m.write+1>deadline) feasible=false;
                        m.high=std::min(m.high,deadline-m.hops+1);
                        if(!b.flower[m.pos] && (!b.fragile[m.pos] || m.intact)) {
                            int earliest=t+b.distance[q][m.pos]+1;
                            if(m.write+1<earliest) m.low=std::max(m.low,earliest-m.hops+1);
                        }
                    }
                    for(int i=1;i<3;i++) if(next[i].hops)
                        next[i].low=std::max(next[i].low,next[i-1].low+1);
                    for(int i=1;i>=0;i--) if(next[i+1].hops)
                        next[i].high=std::min(next[i].high,next[i+1].high-1);
                    for(auto m:next) if(m.low>m.high) feasible=false;
                    if(feasible) visit(t,q,next);
                }
                oldHops[player]=previous;
            }
            if(!mask) break;
        }
    }
    void run() {
        Marker initial; initial.high=horizon;
        visit(0,b.source,{initial,initial,initial});
    }
};

int main() {
    Witness witness37;
    if(!witness37.check()) return 1;
    std::vector<Table> tables; tables.reserve(4);
    for(int k=0;k<=3;k++) tables.emplace_back(k);
    Search positive{tables,37,-1,&witness37}; positive.run();
    if(positive.terminals!=1) return 2;
    std::puts("37-move witness passed replay and lower-bound search checks.");
    std::array<uint64_t,16> nodes{},terminals{};
    std::atomic<int> next{0}; std::vector<std::thread> workers;
    unsigned threads=std::max(1u,std::min(16u,std::thread::hardware_concurrency()));
    for(unsigned n=0;n<threads;n++) workers.emplace_back([&] {
        for(;;) {
            int id=next++; if(id>=16) break;
            Search run{tables,H,id,nullptr}; run.run();
            nodes[id]=run.nodes; terminals[id]=run.terminals;
        }
    });
    for(auto& worker:workers) worker.join();
    uint64_t total=0,candidates=0;
    for(int id=0;id<16;id++) {
        std::printf("prefix %c%c  nodes %llu  terminals %llu\n","URDL"[id/4],"URDL"[id%4],
            (unsigned long long)nodes[id],(unsigned long long)terminals[id]);
        total+=nodes[id]; candidates+=terminals[id];
    }
    std::printf("H=%d  nodes=%llu  terminals=%llu\n",H,(unsigned long long)total,(unsigned long long)candidates);
    if(candidates) return 3;
    std::puts("Optimal move count: 37."); return 0;
}
