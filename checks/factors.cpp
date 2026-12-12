// Alternative cycle test. Do not assign pairs to the cycle's labelled edges.
// Look instead for six partial parallel classes of four triples each.
// Each class covers twelve points. Its four omitted points must form two
// of the six distinguished pairs. We deliberately ignore the cyclic order.
#include <algorithm>
#include <array>
#include <map>
#include <set>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using Bits = unsigned;
using Wide = __uint128_t;
using Word = uint64_t;
struct Factor { Wide edges; Bits omissions; };
array<Bits,16> adj;
array<Bits,6> pairs6;
array<array<Wide,16>,16> E;
vector<Factor> factors;
long long systems, produced, nodes, hits, types, skipped;
int largest;
void require(bool v){ if(!v)throw runtime_error("inconsistent input or enumeration"); }
int pop(Bits &s){ int i=countr_zero(s); s &= s-1; return i; }
int low(Wide m){return Word(m) ? countr_zero(Word(m)) : 64+countr_zero(Word(m>>64));}

void factor(Bits freepts, Wide selected, Bits omissions){
    if(!freepts){factors.push_back({selected,omissions});return;}
    int x=pop(freepts);
    Bits rest=freepts&adj[x];
    while(rest){
        int y=pop(rest);
        Bits zset=rest&adj[y];
        while(zset){
            int z=pop(zset);
            factor(freepts^(1u<<y)^(1u<<z),selected|E[x][y]|E[x][z]|E[y][z],omissions);
        }
    }
}

// Bit sets of classes through each residual edge. An edge can be covered
// only once. Each distinguished pair is omitted in exactly two classes.
vector<Word> byEdge, compatible, avoidPair, scratch;
int stride;
array<Bits,6> links;
long long solutions=0, connected=0;
map<array<int,3>,int> counts;
void show(){
    ++solutions;
    // Each of the six pair labels must have degree two. Each class
    // connects its two labels. A valid packing demands a single 6-cycle.
    Bits unvisited=63;
    array<int,3> sizes{};
    int n=0;
    for(int i=0;i<6;i++) {
        int uses=0;
        for(Bits m:links)uses+=((m>>i)&1);
        require(uses==2);
    }
    while(unvisited) {
        Bits visited=unvisited&-unvisited;
        for(int k=0;k<6;k++)for(Bits x:links)if(x&visited)visited|=x;
        require(n<3);
        sizes[n++]=popcount(visited);
        unvisited&=~visited;
    }
    if(n==1)++connected;
    sort(sizes.begin(),sizes.end());
    ++counts[sizes];
}
bool cover(Wide remaining, Bits once, Bits twice, int depth){
    nodes++;
    if(!remaining) {
        require(depth==6 && twice==63);
        show();
        return true;
    }
    bool found=false;
    Word *ok=&scratch[depth*stride];
    int best=1000000,chosen=-1;
    for(Wide w=remaining;w;w&=w-1){
        int e=low(w),n=0;
        for(int i=0;i<stride && n<best;i++)n+=popcount(ok[i]&byEdge[e*stride+i]);
        if(!n)return false;
        if(n<best){best=n;chosen=e;}
    }
    for(int i=0;i<stride;i++){
        Word choices=ok[i]&byEdge[chosen*stride+i];
        while(choices){
            int j=i*64+countr_zero(choices); choices&=choices-1;
            const auto &f=factors[j];
            Bits done=f.omissions&once;
            Word *next=ok+stride;
            for(int k=0;k<stride;k++)next[k]=ok[k]&compatible[j*stride+k];
            Bits d=done;
            while(d){
                int t=pop(d);
                for(int k=0;k<stride;k++)next[k]&=avoidPair[t*stride+k];
            }
            links[depth]=f.omissions;

            if(cover(remaining^f.edges,once|f.omissions,twice|done,depth+1))found=true;
        }
    }
    return found;
}

bool test(){
    ++systems; int n=0;
    for(int x=0;x<16;x++)for(int y=0;y<x;y++)if((adj[x]>>y)&1)
        E[x][y]=E[y][x]=Wide(1)<<n++;
    require(n==72);
    factors.clear();
    for(int a=0;a<6;a++)for(int b=0;b<a;b++)if(!(pairs6[a]&pairs6[b]))
        factor(65535^pairs6[a]^pairs6[b],0,(1u<<a)|(1u<<b));
    int count=factors.size();
    produced+=count;largest=max(largest,count);
    Wide all=(Wide(1)<<72)-1,available=0;
    for(auto f:factors)available|=f.edges;
    if(all!=available){++skipped;return false;}
    stride=(count+63)/64;
    byEdge.assign(72*stride,0);
    avoidPair.assign(6*stride,~Word(0));
    compatible.assign(count*stride,~Word(0));
    scratch.assign(7*stride,~Word(0));
    for(int i=0;i<count;i++){
        Word b=Word(1)<<(i%64);
        for(Wide e=factors[i].edges;e;e&=e-1)byEdge[low(e)*stride+i/64]|=b;
        Bits p=factors[i].omissions;
        while(p)avoidPair[pop(p)*stride+i/64]&=~b;
    }
    for(int j=0;j<count;j++){
        for(Wide e=factors[j].edges;e;e&=e-1){
            auto pos=low(e)*stride;
            for(int k=0;k<stride;k++)compatible[j*stride+k]&=~byEdge[pos+k];
        }
    }
    return cover(all,0,0,0);
}

// A point with q appearances among the seven ordinary 4-lines must be
// in q-1 distinguished pairs. Pair deficits are filled in increasing order.
void matchPairs(array<int,16>& need,int t,int lo){
    if(t==6){if(test())++hits;return;}
    int x=0;while(x<16&&!need[x])++x;
    require(x<16);
    for(int y=max(x+1,lo);y<16;y++){
        if(!need[y] || !(adj[x]&(1u<<y)))continue;
        pairs6[t]=(1u<<x)|(1u<<y);
        --need[x];--need[y];
        adj[x]^=1u<<y; adj[y]^=1u<<x;
        matchPairs(need,t+1,need[x]?y+1:0);
        adj[x]^=1u<<y; adj[y]^=1u<<x;
        ++need[x];++need[y];
    }
}
int main(int argc,char**argv){
    require(argc==2); ifstream f(argv[1]);
    // Only the 1134 seven-line systems are input. No solver decisions,
    // positional assignments, impossibility certificates or pivot order.
    int q,t,g;
    while(f>>q>>t>>g){
        ++types;
        array<Bits,16> pt;array<int,16> need;
        for(auto& m:pt){f>>m;require(m>0 && m<128);}
        for(int i=0;i<16;i++){
            need[i]=popcount(pt[i])-1;
            adj[i]=0;for(int j=0;j<16;j++)if(!(pt[i]&pt[j]))adj[i]|=1u<<j;
        }
        matchPairs(need,0,0);
    }
    cout<<"types "<<types<<", pair systems "<<systems<<", factors "<<produced
        <<", largest list "<<largest<<", missing edge "<<skipped
        <<", cover nodes "<<nodes<<", feasible systems "<<hits<<", solutions "<<solutions<<", connected "<<connected<<"\n";
    for(auto [parts,n]:counts){
        cout<<n<<" decompositions with component sizes";
        for(int k:parts)if(k)cout<<" "<<k;
        cout<<"\n";
    }
    require(types==1134 && systems==17298 && solutions>0 && connected==0);
}
