// Test simultaneous linear replacement of TWO bottom products on st=0.
// Later products may involve both hidden signals, including their product.
// This is a normal-form test, not unrestricted twelve-gate enumeration.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error "Assertions are required"
#endif
using U=uint64_t;
struct Basis{
  std::array<U,64>p{};
  U reduce(U z)const{for(int i=63;i>=0;--i)if((z>>i&1)&&p[i])z^=p[i];return z;}
  void add(U z){z=reduce(z);if(z)p[63-__builtin_clzll(z)]=z;}
};
struct Kernel{
  std::array<U,64>p{};std::array<unsigned,64>coeff{};std::vector<unsigned>ker;
  void add(U z,unsigned m){for(int i=63;i>=0;--i)if(z>>i&1){if(p[i]){z^=p[i];m^=coeff[i];}else{p[i]=z;coeff[i]=m;return;}}assert(m);ker.push_back(m);}
};
int main(){
  std::array<U,6>x{};U one=0;unsigned n=0;std::array<unsigned,64>pos{};
  for(unsigned z=0;z<64;++z)if((z&3)!=3){pos[z]=n;U bit=U(1)<<n++;one|=bit;for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=bit;}
  assert(n==48);Basis aff;aff.add(one);for(U t:x)aff.add(t);Basis quad=aff;
  std::vector<std::pair<unsigned,unsigned>>edges;
  for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j)if(i||j!=1){quad.add(x[i]&x[j]);edges.emplace_back(i,j);}
  auto coords=[&](U f){unsigned r=0;unsigned c=(f>>pos[0])&1;for(unsigned e=0;e<edges.size();++e){auto[i,j]=edges[e];unsigned b=((f>>pos[(1u<<i)|(1u<<j)])^(f>>pos[1u<<i])^(f>>pos[1u<<j])^c)&1;r|=b<<e;}return r;};
  std::array<U,64>lin{};for(unsigned m=1;m<64;++m){unsigned i=__builtin_ctz(m);lin[m]=lin[m^(1u<<i)]^x[i];}
  std::array<std::array<unsigned,64>,64>wedge{};for(unsigned a=0;a<64;++a)for(unsigned b=0;b<64;++b)wedge[a][b]=coords(lin[a]&lin[b]);
  std::map<U,std::pair<unsigned,unsigned>>bottom;
  for(unsigned a=1;a<64;++a)for(unsigned b=a+1;b<64;++b)if(b<(a^b)){U w=lin[a]&lin[b];U k=aff.reduce(w);if(k)bottom.emplace(k,std::make_pair(a,b));}
  assert(bottom.size()==605);
  std::array<std::pair<unsigned,unsigned>,3>first={{{1,4},{3,4},{4,8}}};
  unsigned cases=0,failed=0;
  for(unsigned orbit=0;orbit<3;++orbit){
    auto[a,b]=first[orbit];U w=lin[a]&lin[b];unsigned wq=wedge[a][b];
    for(const auto&[key,cd]:bottom){
      if(key==aff.reduce(w))continue;auto[c,d]=cd;U z=lin[c]&lin[d];unsigned zq=wedge[c][d];++cases;
      std::array<U,13>terms{};Kernel k;
      for(unsigned i=0;i<6;++i){terms[i]=w&x[i];terms[6+i]=z&x[i];}terms[12]=w&z;
      for(unsigned i=0;i<13;++i)k.add(quad.reduce(terms[i]),1u<<i);
      struct Equation{unsigned l,m,e,q;};std::vector<Equation>eqs;
      for(unsigned coeff:k.ker){U f=0;for(unsigned i=0;i<13;++i)if(coeff>>i&1)f^=terms[i];assert(!quad.reduce(f));eqs.push_back({coeff&63,(coeff>>6)&63,coeff>>12,coords(f)});}
      bool found=false;unsigned chosen_d=0,chosen_e=0;
      for(unsigned dl=0;dl<64&&!found;++dl)for(unsigned el=0;el<64&&!found;++el){
        bool ok=true;
        for(auto t:eqs){unsigned q=t.q^wedge[dl][t.l]^wedge[el][t.m]^(t.e?wedge[dl][el]:0);if(q&&q!=wq&&q!=zq&&q!=(wq^zq)){ok=false;break;}}
        if(ok){found=true;chosen_d=dl;chosen_e=el;}
      }
      if(!found){
        ++failed;
        assert(eqs.size()<=12);unsigned size=1u<<eqs.size(),words=(size+63)/64;
        auto free_reduce=[&](unsigned q){unsigned p=wq,r=zq;if(p<r)std::swap(p,r);if(r>>(31-__builtin_clz(p))&1)r^=p;if(q>>(31-__builtin_clz(p))&1)q^=p;if(q>>(31-__builtin_clz(r))&1)q^=r;return q;};
        std::set<std::vector<U>>kernels;
        for(unsigned dl=0;dl<64;++dl)for(unsigned el=0;el<64;++el){
          std::vector<unsigned>images(size);std::vector<unsigned>bas;
          for(auto t:eqs)bas.push_back(free_reduce(t.q^wedge[dl][t.l]^wedge[el][t.m]^(t.e?wedge[dl][el]:0)));
          std::vector<U>bits(words);bits[0]=1;
          for(unsigned j=1;j<size;++j){unsigned i=__builtin_ctz(j);images[j]=images[j^(1u<<i)]^bas[i];if(!images[j])bits[j/64]|=U(1)<<(j%64);}
          kernels.insert(bits);
        }
        std::vector<std::vector<U>>cover(size,std::vector<U>(words));
        for(const auto&bits:kernels)for(unsigned u=1;u<size;++u)if(bits[u/64]>>(u%64)&1)for(unsigned j=0;j<words;++j)cover[u][j]|=bits[j];
        unsigned badu=0,badv=0;
        for(unsigned u=1;u<size&&!badu;++u)for(unsigned v=u+1;v<size;++v)if(!(cover[u][v/64]>>(v%64)&1)){badu=u;badv=v;break;}
        if(badu){
          std::cout<<"{\"success\":false,\"two_outputs_fail\":true,\"orbit\":"<<orbit<<",\"first\":["<<a<<","<<b<<"],\"second\":["<<c<<","<<d<<"],\"kernel_dimension\":"<<eqs.size()<<",\"distinct_replacement_kernels\":"<<kernels.size()<<",\"bad_coefficient_vectors\":["<<badu<<","<<badv<<"],\"equations\":[";
          for(unsigned i=0;i<eqs.size();++i){auto t=eqs[i];if(i)std::cout<<",";std::cout<<"["<<t.l<<","<<t.m<<","<<t.e<<","<<t.q<<"]";}
          std::cout<<"]}\n";return 0;
        }
      }
      (void)chosen_d;(void)chosen_e;
    }
  }
  std::cout<<"{\"success\":true,\"two_output_replacement\":true,\"cases\":"<<cases<<",\"all_output_replacement_failures\":"<<failed<<"}\n";
}
