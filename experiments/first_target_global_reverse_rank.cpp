// Exact audit of reverse phase-expansion mass and its equality cases.
// Exhausts paid-wire dependency skeletons through four gates. Raw/public
// coefficients do not affect this formal mass.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
struct Gate { unsigned u,v; };
std::array<Gate,4> gates;
uint64_t mass(unsigned mask,int i) {
  if(i<0)return 1;
  unsigned bit=1u<<i;
  if(!(mask&bit))return 4*mass(mask,i-1);
  unsigned tail=mask^bit;
  return 2*(mass(tail,i-1)+mass(tail^gates[i].u,i-1)+
            mass(tail^gates[i].v,i-1)+mass(tail^gates[i].u^gates[i].v,i-1));
}
int main(){
 for(int k=0;k<=4;++k){
  uint64_t skeletons=uint64_t(1)<<(k*(k-1));
  uint64_t cases=0,maximal=0,stars=0,threshold=0;std::array<uint64_t,5> rankmax{};
  for(uint64_t code=0;code<skeletons;++code){
   uint64_t c=code;unsigned dependencies=0;
   for(int i=0;i<k;++i){unsigned m=(1u<<i)-1;gates[i]={unsigned(c)&m,unsigned(c>>i)&m};c>>=2*i;dependencies|=gates[i].u|gates[i].v;}
   unsigned basis[4]={},rank=0;
   for(int i=0;i<k;++i)for(unsigned v:{gates[i].u,gates[i].v})for(int j=k-1;j>=0;--j)if(v>>j&1){if(basis[j])v^=basis[j];else{basis[j]=v;++rank;break;}}
   for(unsigned out=0;out<(1u<<k);++out){
    ++cases;uint64_t m=mass(out,k-1),maximum=uint64_t(1)<<(3*k);
    if(m>rankmax[rank])rankmax[rank]=m;
    bool no_feedback=(dependencies==0&&out==((1u<<k)-1));
    bool star=(dependencies&&!(dependencies&(dependencies-1))&&
      (out|dependencies)==((1u<<k)-1));
    assert(m<=maximum);
    assert((m==maximum)==no_feedback);
    assert((4*m==3*maximum)==star);
    assert((4*m>=3*maximum)==(no_feedback||star));
    maximal+=no_feedback;stars+=star;threshold+=(4*m>=3*maximum);
   }
  }
  std::cout<<"k="<<k<<" skeletons="<<skeletons<<" decoder_cases="<<cases
           <<" maximal="<<maximal<<" exact_three_quarters="<<stars
           <<" at_least_three_quarters="<<threshold<<"\n";
  for(int r=0;r<k;++r)std::cout<<"rank="<<r<<" max="<<rankmax[r]<<" denominator="<<(uint64_t(1)<<(3*k))<<"\n";
 }
}
