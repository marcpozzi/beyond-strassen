// Exhaust one extra unrestricted AND after canonical disjoint-product prefix.
// Tests max-Walsh product for (q_c+uv, q_c+uv+q_all, q_all).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
int main(int argc,char**argv){
 unsigned n=argc>1?std::stoul(argv[1]):6;assert(n==6||n==8);unsigned r=n/2,N=1u<<n,D=1u<<(n+r);
 std::vector<int>W(D*N);
 for(unsigned a=0;a<D;++a)for(unsigned omega=0;omega<N;++omega){int value=1;unsigned linear=(a&(N-1))^omega,quad=a>>n;
  for(unsigned i=0;i<r;++i){unsigned bits=linear>>(2*i)&3;if(quad>>i&1)value*=bits==3?-2:2;else if(bits)value=0;else value*=4;}
  W[a*N+omega]=value;
 }
 unsigned all=((1u<<r)-1)<<n,minimum=1u<<r;uint64_t threshold=uint64_t(1)<<(3*r-2),planes=0,pairs=0,best=~uint64_t(0);
 unsigned ba=0,bb=0,bc=0,bm1=0,bm2=0;
 for(unsigned a=1;a<D;++a)for(unsigned b=a+1;b<D;++b)if(b<(a^b)){
  ++planes;
  for(unsigned c=0;c<(1u<<r);++c){unsigned cm=c<<n,cp=cm^all;if(cm>cp)continue;++pairs;
   unsigned m1=minimum,m2=minimum;
   for(unsigned omega=0;omega<N;++omega){int v1=W[cm*N+omega]+W[(cm^a)*N+omega]+W[(cm^b)*N+omega]-W[(cm^a^b)*N+omega];
    int v2=W[cp*N+omega]+W[(cp^a)*N+omega]+W[(cp^b)*N+omega]-W[(cp^a^b)*N+omega];
    assert(v1%2==0&&v2%2==0);m1=std::max(m1,unsigned(std::abs(v1/2)));m2=std::max(m2,unsigned(std::abs(v2/2)));
    if(uint64_t(m1)*m2>=threshold)break;
   }
   uint64_t product=uint64_t(m1)*m2;
   if(product<best){best=product;ba=a;bb=b;bc=c;bm1=m1;bm2=m2;}
   if(product<threshold){std::cout<<"{\"found\":true,\"n\":"<<n<<",\"prefix\":"<<r<<",\"operands\":["<<a<<","<<b<<"],\"readout_prefix\":"<<c<<",\"max_walsh\":["<<m1<<","<<m2<<","<<minimum<<"],\"pair_product_threshold\":"<<threshold<<",\"planes\":"<<planes<<",\"pairs\":"<<pairs<<"}"<<std::endl;return 0;}
  }
 }
 std::cout<<"{\"found\":false,\"n\":"<<n<<",\"prefix\":"<<r<<",\"planes\":"<<planes<<",\"readout_pairs\":"<<pairs<<",\"pair_product_threshold\":"<<threshold<<",\"best_lower_product\":"<<best<<",\"best_partial_maxima\":["<<bm1<<","<<bm2<<"],\"best_operands\":["<<ba<<","<<bb<<"],\"best_prefix_readout\":"<<bc<<"}"<<std::endl;
}
