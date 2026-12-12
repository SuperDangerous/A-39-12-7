// Check every root of the cycle certificate, separately from pivot replay.
// Count labelled systems by growing the seven lines in order. Points with
// identical histories are exchangeable. No data from the producer used here.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using Points = array<unsigned char,16>;
using Cycle = array<unsigned,6>;
void demand(bool ok) { if(!ok) throw runtime_error("invalid certificate census"); }
long long countLines(Points &p, int line, int start=0, int left=4, int used=0) {
    if (left==0) {
        if (line==6) return count(p.begin(),p.end(),0)==0;
        // The remaining lines must touch every still-unused point.
        if (count(p.begin(),p.end(),0)>4*(6-line)) return 0;
        return countLines(p,line+1);
    }
    long long n=0;
    for(int i=start;i<=16-left;i++) {
        if ((used&p[i]) || popcount(p[i])==4) continue;
        // In each class of identical previous histories pick an initial
        // segment. The classes stay consecutive after every line.
        if(i>start && p[i-1]==p[i]) continue;
        int old=p[i];
        p[i]|=1<<line;
        n+=countLines(p,line,i+1,left-1,used|old);
        p[i]=old;
    }
    return n;
}
using Perm = array<int,7>;
set<Points> canonical;
long long labelled=0, roots=0;
void checkRepresentative(const Points& p) {
    for(int i=0;i<16;++i){
        demand(p[i]>0 && p[i]<128 && popcount(p[i])<=4);
        for(int j=0;j<i;++j) demand(popcount(unsigned(p[i]&p[j]))<=1);
    }
    for(int i=0;i<7;++i){
        int n=0; for(int x:p) n+=(x>>i)&1;
        demand(n==4);
    }
    Perm perm{0,1,2,3,4,5,6};
    vector<Points> orbit;
    do{
        Points image{};
        for(int i=0;i<16;++i)
            for(int j=0;j<7;++j) if(p[i]&(1<<j)) image[i]|=1<<perm[j];
        sort(image.begin(),image.end());
        orbit.push_back(image);
    }while(next_permutation(perm.begin(),perm.end()));
    sort(orbit.begin(),orbit.end());
    demand(canonical.insert(orbit.front()).second);
    labelled+=unique(orbit.begin(),orbit.end())-orbit.begin();
}
// Generate six edges as a simple graph with degrees q-1, in increasing
// endpoint order. Try all 720 orders and quotient the dihedral action.
void graphs(const Points& p,array<int,16>& d,Cycle edges,int t,
            int low,vector<Cycle>& out){
    if(t==6){
        sort(edges.begin(),edges.end());
        do{
            if(edges[0]!=*min_element(edges.begin(),edges.end()) || edges[1]>edges[5])
                continue;
            bool ok=true;
            for(int i=0;i<6;++i) if(edges[i]&edges[(i+1)%6]) ok=false;
            if(ok)out.push_back(edges);
        }while(next_permutation(edges.begin(),edges.end()));
        return;
    }
    int x=0;
    while(x<16 && !d[x]) ++x;
    demand(x<16);
    for(int y=max(x+1,low);y<16;++y){
        if(!d[y] || (p[x]&p[y]))continue;
        d[x]--; d[y]--;
        edges[t]=(1u<<x)|(1u<<y);
        graphs(p,d,edges,t+1,d[x]?y+1:0,out);
        d[x]++; d[y]++;
    }
}
int main(int argc,char**argv){
    demand(argc==2);
    ifstream in(argv[1], ios::binary);
    demand(bool(in));
    while(in.peek()==255){
        in.get();
        Points p;
        for(auto& x:p)x=in.get();
        checkRepresentative(p);
        vector<Cycle> given,required;
        while(in.peek()==254){
            in.get();
            Cycle c;
            for(auto& x:c){ int lo=in.get(), hi=in.get(); demand(hi>=0); x=lo+256*hi; }
            given.push_back(c);
            demand(in.peek()>=0 && in.peek()<231);
            while(in.peek()>=0 && in.peek()<231) in.get();
        }
        array<int,16> degrees{};
        for(int i=0;i<16;++i) degrees[i]=popcount(p[i])-1;
        graphs(p,degrees,{},0,0,required);
        sort(given.begin(),given.end()); sort(required.begin(),required.end());
        demand(given==required);
        roots+=given.size();
    }
    demand(in.get()==253 && in.get()==EOF);
    Points blank{};
    auto all=countLines(blank,0);
    cout<<"Direct count "<<all<<", orbit sum "<<labelled<<", types "<<canonical.size()
        <<", roots "<<roots<<".\n";
    demand(all==labelled);
    cout<<"Census passed.\n";
}
