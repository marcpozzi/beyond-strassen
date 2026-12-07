// Exact five-gate feedback-rank screen. Only formal expansion mass is tested.
#include <array>
#include <cstdint>
#include <iostream>
#include <algorithm>
struct Gate{unsigned u,v;};
int main(){
 constexpr unsigned k=5, total=1u<<(k*(k-1)), maxmass=1u<<(2*k);
 std::array<unsigned,5> best{}, fullbest{}, outbest{}, codebest{};
 for(unsigned code=0;code<total;++code){
  unsigned rem=code,rank=0;std::array<unsigned,5> basis{};std::array<Gate,k> gs{};
  for(unsigned i=0;i<k;++i){unsigned lim=(1u<<i)-1;gs[i]={rem&lim,(rem>>i)&lim};rem>>=2*i;
   for(unsigned v:{gs[i].u,gs[i].v})for(int j=k-1;j>=0;--j)if(v>>j&1){if(basis[j])v^=basis[j];else{basis[j]=v;++rank;break;}}
  }
  std::array<unsigned,32> mass{};mass[0]=1;
  for(unsigned i=0;i<k;++i){unsigned sz=1u<<i;auto old=mass;
   for(unsigned m=0;m<sz;++m){mass[m]=2*old[m];mass[m+sz]=old[m]+old[m^gs[i].u]+old[m^gs[i].v]+old[m^gs[i].u^gs[i].v];}
  }
  for(unsigned m=0;m<32;++m)if(mass[m]>best[rank]){best[rank]=mass[m];outbest[rank]=m;codebest[rank]=code;}
  fullbest[rank]=std::max(fullbest[rank],mass[31]);
 }
 for(unsigned r=0;r<k;++r){
  std::cout<<"rank="<<r<<" max="<<best[r]<<" denominator="<<maxmass<<" full_decoder_max="<<fullbest[r]<<" decoder="<<outbest[r]<<" gates=";
  unsigned code=codebest[r];for(unsigned i=0;i<k;++i){unsigned lim=(1u<<i)-1;std::cout<<"("<<(code&lim)<<","<<((code>>i)&lim)<<")";code>>=2*i;}std::cout<<"\n";
 }
}
