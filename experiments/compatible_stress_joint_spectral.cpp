// Stress the joint scalar Walsh L1 conjecture; arbitrary Boolean outputs.
// A counterexample here need not refute any quadratic-output theorem.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
#include <chrono>
int main(){
 std::mt19937 rng(127639);uint64_t tested=0;auto started=std::chrono::steady_clock::now();
 for(auto[n,k]:std::vector<std::pair<int,int>>{{6,3},{6,4},{8,4},{8,5},{8,6}}){
  uint64_t maxproduct=0;int N=1<<n;uint64_t bound=uint64_t(1)<<(2*k+3*n);
  for(unsigned trial=0;trial<100000;++trial){
   std::vector<std::pair<unsigned,unsigned>> gates;
   for(int i=0;i<k;++i){unsigned mod=(1u<<(n+i))-1;unsigned a=1+rng()%mod,b=1+rng()%mod;gates.push_back({a,b});}
   std::vector<unsigned> values(N);
   for(int x=0;x<N;++x){unsigned state=x;for(int i=0;i<k;++i){auto[a,b]=gates[i];state|=(__builtin_parity(state&a)&__builtin_parity(state&b))<<(n+i);}values[x]=state>>n;}
   std::vector<unsigned> norms(1<<k);norms[0]=N;
   for(int a=1;a<(1<<k);++a){std::array<int,256>w{};for(int x=0;x<N;++x)w[x]=1-2*__builtin_parity(unsigned(a)&values[x]);
    for(int step=1;step<N;step*=2)for(int i=0;i<N;i+=2*step)for(int j=0;j<step;++j){int u=w[i+j],v=w[i+j+step];w[i+j]=u+v;w[i+j+step]=u-v;}
    for(int i=0;i<N;++i)norms[a]+=std::abs(w[i]);
   }
   ++tested;
   for(int a=1;a<(1<<k);++a)for(int b=a+1;b<(1<<k);++b)if(b<(a^b)){
    uint64_t product=uint64_t(norms[a])*norms[b]*norms[a^b];maxproduct=std::max(maxproduct,product);
    if(product>bound){std::cout<<"{\"found\":true,\"n\":"<<n<<",\"k\":"<<k<<",\"trial\":"<<trial<<",\"tested_circuits\":"<<tested<<",\"gates\":[";
      for(int i=0;i<k;++i){if(i)std::cout<<",";std::cout<<"["<<gates[i].first<<","<<gates[i].second<<"]";}
      std::cout<<"],\"output_masks\":["<<a<<","<<b<<","<<(a^b)<<"],\"walsh_l1_numerators\":["<<norms[a]<<","<<norms[b]<<","<<norms[a^b]<<"],\"denominator\":"<<N<<",\"product_numerator\":"<<product<<",\"bound_numerator\":"<<bound<<"}\n";return 0;
    }
   }
  }
  std::cout<<"{\"found\":false,\"n\":"<<n<<",\"k\":"<<k<<",\"trials\":100000,\"max_product_numerator\":"<<maxproduct<<",\"bound_numerator\":"<<bound<<"}\n";
 }
}
