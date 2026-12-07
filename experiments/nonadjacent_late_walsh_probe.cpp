// Bounded falsification probe for a joint Walsh-peak gate inequality.
// This tests actual unrestricted functions, not only their quadratic parts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
struct Gate { unsigned x,y,u,v; };
unsigned parity(unsigned x){return __builtin_parity(x);}
int main(){
 std::mt19937 rng(20261206);
 for(unsigned k:{3u,4u}){
  unsigned n=2*k,N=1u<<n,outputs=1u<<k;
  uint64_t threshold=uint64_t(N)*N*N/(uint64_t(1)<<(2*k));
  uint64_t best=~uint64_t(0),total=0;unsigned bestc=0,bestd=0;std::vector<Gate> bestg;
  double maxentropy=0;unsigned ec=0,ed=0;std::vector<Gate> eg;
  unsigned skeletons=1u<<(k*(k-1));
  for(unsigned mode=0;mode<2;++mode){
   unsigned count=mode?20000:skeletons;
   for(unsigned code=0;code<count;++code){
    unsigned rest=code;std::vector<Gate> gates;
    for(unsigned i=0;i<k;++i){
     unsigned low=(1u<<i)-1;
     unsigned u=mode?(rng()&low):(rest&low);rest>>=i;
     unsigned v=mode?(rng()&low):(rest&low);rest>>=i;
     gates.push_back({mode?(rng()&(N-1)):(1u<<(2*i)),
                      mode?(rng()&(N-1)):(1u<<(2*i+1)),u,v});
    }
    std::vector<unsigned> wires(N);
    for(unsigned x=0;x<N;++x){
     unsigned w=0;
     for(unsigned i=0;i<k;++i){auto g=gates[i];
      unsigned a=parity(x&g.x)^parity(w&g.u),b=parity(x&g.y)^parity(w&g.v);
      w|=(a&b)<<i;
     }wires[x]=w;
    }
    std::vector<unsigned> peak(outputs);std::vector<double> entropy(outputs);
    for(unsigned out=1;out<outputs;++out){
     std::vector<int> a(N);for(unsigned x=0;x<N;++x)a[x]=1-2*int(parity(out&wires[x]));
     for(unsigned d=1;d<N;d*=2)for(unsigned b=0;b<N;b+=2*d)for(unsigned j=b;j<b+d;++j){int x=a[j],y=a[j+d];a[j]=x+y;a[j+d]=x-y;}
     for(int z:a){peak[out]=std::max(peak[out],unsigned(std::abs(z)));
      if(z){double p=double(z)*z/(double(N)*N);entropy[out]-=p*std::log2(p);}}
    }
    for(unsigned c=1;c<outputs;++c)for(unsigned d=c+1;d<outputs;++d)if((c^d)>d){
     auto p=uint64_t(peak[c])*peak[d]*peak[c^d];
     if(p<best){best=p;bestg=gates;bestc=c;bestd=d;}
     double h=entropy[c]+entropy[d]+entropy[c^d];
     if(h>maxentropy){maxentropy=h;ec=c;ed=d;eg=gates;}
     ++total;
    }
    if(best<threshold)break;
   }
   if(best<threshold)break;
  }
  std::cout<<"gates="<<k<<" variables="<<n<<" pairs_checked="<<total<<" min_peak_product="<<best<<" proposed_min="<<threshold<<" output_masks="<<bestc<<","<<bestd<<" gates=";
  for(auto g:bestg)std::cout<<"("<<g.x<<","<<g.y<<","<<g.u<<","<<g.v<<")";
  std::cout<<"\n";
  std::cout<<"max_entropy_sum="<<maxentropy<<" proposed_max="<<4*k<<" output_masks="<<ec<<","<<ed<<" gates=";
  for(auto g:eg)std::cout<<"("<<g.x<<","<<g.y<<","<<g.u<<","<<g.v<<")";
  std::cout<<"\n";
 }
}
