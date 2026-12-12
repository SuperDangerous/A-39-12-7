// Verify the orbit census on the particular input used by factors.cpp.
// Use the earlier census code but supply the representatives alone.
#include "census_part.h"
int main(int argc,char** argv){
    demand(argc==2);
    ifstream in(argv[1]);
    int q,t,g;
    while(in>>q>>t>>g){
        Points p;
        for(auto& x:p){
            int m;
            demand(bool(in>>m) && 0<m && m<128); x=m;
        }
        checkRepresentative(p);
    }
    Points blank{};
    auto all=countLines(blank,0);
    demand(canonical.size()==1134 && all==labelled);
    cout<<"Input verified. "<<canonical.size()<<" orbits of total size "<<labelled
        <<" match the direct count "<<all<<".\n";
    return 0;
}
