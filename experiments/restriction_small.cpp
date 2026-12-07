// Independent, exhaustive generic verifier for a target restricted to at most six
// variables with at most one auxiliary direction. No use of the main closure code.
// c++ -std=c++17 -O3 experiments/restriction_small.cpp -o /tmp/rsmall
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using W=uint64_t;
using V=std::vector<W>;
W rem(W x,const V& r){for(auto a:r)x=std::min(x,x^a);return x;}
bool add(W x,V& r){x=rem(x,r);if(!x)return false;r.push_back(x);std::sort(r.rbegin(),r.rend());return true;}
V span(const V& rows){V t{0};for(auto a:rows){const auto n=t.size();for(size_t i=0;i<n;i++)t.push_back(a^t[i]);}return t;}
int matrix(int w){
    const int a=w&1,b=w>>1&1,c=w>>2&1,d=w>>3&1,e=w>>4&1,f=w>>5&1,g=w>>6&1,h=w>>7&1;
    return ((a*e)^(b*g)) | (((a*f)^(b*h))<<1) | (((c*e)^(d*g))<<2) | (((c*f)^(d*h))<<3);
}
// Grow S within E. Here the product set is enumerated literally; no subspace
// hashing, symmetry assumptions, quotient projection, or linear kernel solve.
void close(V& S,const V& E){
    bool changed=true;
    while(changed && S.size()<E.size()){
        changed=false;
        V t=span(S); // includes constants
        for(size_t i=1;i<t.size()&&!changed;i++)
            for(size_t j=1;j<i&&!changed;j++){
                const W v=t[i]&t[j];
                if(!rem(v,E)&&add(v,S))changed=true;
            }
    }
}
// An independent faster exploration mode. The default literal enumeration above
// is used for the published certificate. Keep row equations uncompressed.
void close_fast(V& S,const V& E){
    while(S.size()<E.size()){
      V t=span(S);
      W lo[16][16]{};
      for(unsigned i=0;i<S.size();i++)for(unsigned j=0;j<S.size();j++)
        lo[i][j]=rem(S[i]&S[j],E);
      bool grew=false;W cols[16]{};
      for(size_t i=1;i<t.size()&&!grew;i++){
        unsigned flip=__builtin_ctz(i),u=i^(i>>1);
        W piv[64]{};unsigned coeff[64]{};
        for(unsigned j=0;j<S.size();j++)cols[j]^=lo[flip][j];
        for(unsigned j=0;j<S.size()&&!grew;j++){
          W w=cols[j];unsigned v=1u<<j;
          while(w){int k=63-__builtin_clzll(w);
            if(!piv[k]){piv[k]=w;coeff[k]=v;break;}
            w^=piv[k];v^=coeff[k];
          }
          if(!w&&add(t[u]&t[v],S))grew=true;
        }
      }
      if(!grew)break;
    }
}
int main(int argc,char** argv){
    if(argc<3||argc>7)return 2;
    std::vector<int> normals;
    for(int i=1;i<argc;i++){int v=atoi(argv[i]);if(v<1||v>255)return 2;normals.push_back(v);}
    std::vector<int> domain;
    for(int x=0;x<256;x++){
        bool ok=true;for(int h:normals)if(__builtin_parity(x&h))ok=false;
        if(ok)domain.push_back(x);
    }
    if(domain.size()>64)return 2;
    W one=(domain.size()==64)?~W(0):((W(1)<<domain.size())-1);
    std::array<W,8> inputs{}; std::array<W,4> out{};
    for(size_t j=0;j<domain.size();j++){
        int x=domain[j],t=matrix(x);
        for(int i=0;i<8;i++)if(x>>i&1)inputs[i]|=W(1)<<j;
        for(int i=0;i<4;i++)if(t>>i&1)out[i]|=W(1)<<j;
    }
    V S{one};for(W x:inputs)add(x,S);
    V E=S;for(W f:out)add(f,E);
    auto shut = std::getenv("FAST") ? close_fast : close;
    int n=S.size()-1,r=E.size()-S.size();shut(S,E);
    std::set<W> reps;V t=span(S);
    for(size_t i=0;i<t.size();i++)for(size_t j=0;j<i;j++){
        W q=rem(t[i]&t[j],E);if(q)reps.insert(q);
    }
    bool possible=S.size()==E.size();
    for(W q:reps){
        V extended=E;add(q,extended);
        V reachable=S;shut(reachable,extended);
        if(std::all_of(out.begin(),out.end(),[&](W x){return rem(x,reachable)==0;})){possible=true;break;}
    }
    for (int normal : normals) std::cout << normal << " ";
    std::cout<<"n="<<n<<" r="<<r<<" initial="<<S.size()-n-1<<" envelopes="<<reps.size()<<" possible="<<possible<<"\n";
}
