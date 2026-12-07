// Exhaustive unrestricted three-gate promise test for a six-variable pencil.
// The dimension argument in the companion note removes no legitimate circuit:
// after affine reduction the first quadratic gate is outside the target plane,
// so all three generators must lie in that plane plus the first generator.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#ifdef NDEBUG
#error "This verifier requires active assertions."
#endif
using U=uint64_t;
struct Basis {
  std::array<U,64> piv{};
  U reduce(U z) const {for(int i=63;i>=0;--i) if((z>>i&1)&&piv[i])z^=piv[i];return z;}
  bool add(U z) {z=reduce(z);if(!z)return false;piv[63-__builtin_clzll(z)]=z;return true;}
};
std::vector<std::pair<unsigned,unsigned>> planes(int n){
  std::vector<std::pair<unsigned,unsigned>> p;
  for(unsigned a=1;a<(1u<<n);++a)for(unsigned b=a+1;b<(1u<<n);++b)
    if(b<(a^b))p.emplace_back(a,b);
  return p;
}
std::vector<U> span(const std::vector<U>&g){std::vector<U>s(1u<<g.size());for(unsigned m=1;m<s.size();++m){unsigned bit=__builtin_ctz(m);s[m]=s[m^(1u<<bit)]^g[bit];}return s;}
int main(int argc,char**argv){
  if(argc!=2&&argc!=3){std::cerr<<"usage: pair-promise6 second-operand-mask [--control]\n";return 2;}
  bool control=argc==3;assert(!control||std::string(argv[2])=="--control");
  unsigned vm=std::strtoul(argv[1],nullptr,0);assert(vm>1&&vm<64);
  const auto p6=planes(6),p7=planes(7),p8=planes(8);
  std::array<U,6>x{};U one=0,f=0,g=0;unsigned points=0;
  for(unsigned z=0;z<64;++z)if(!((z&1)&&__builtin_parity(z&vm))){
    U bit=U(1)<<points++;one|=bit;
    for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=bit;
    unsigned a=z&7,b=z>>3;
    unsigned mb=((b>>2)&1)|((((b&1)^((b>>2)&1)))<<1)|(((b>>1)&1)<<2);
    bool fv=__builtin_parity(a&b),gv=__builtin_parity(a&mb);
    if(control){
      fv=((z>>0&1)&(z>>2&1))^((z>>1&1)&(z>>3&1));
      gv=((z>>0&1)&(z>>3&1))^((z>>1&1)&(z>>4&1));
    }
    if(fv)f|=bit;if(gv)g|=bit;
  }
  assert(points==48);
  Basis aff;assert(aff.add(one));for(U t:x)assert(aff.add(t));
  f=aff.reduce(f);g=aff.reduce(g);assert(f&&g&&f!=g);
  std::vector<U> initial(x.begin(),x.end());auto s6=span(initial);
  std::map<U,std::pair<unsigned,unsigned>> first;
  for(auto [a,b]:p6){U w=aff.reduce(s6[a]&s6[b]);if(w)first.emplace(w,std::make_pair(a,b));}
  assert(first.size()==605);
  // This also checks the premise for the dimension reduction directly.
  assert(!first.count(f)&&!first.count(g)&&!first.count(f^g));
  uint64_t second_tests=0,third_tests=0;unsigned feasible_second_spaces=0;
  for(const auto&[w,ab]:first){
    auto gs=initial;gs.push_back(w);auto s7=span(gs);
    std::map<U,std::pair<unsigned,unsigned>> second;
    for(auto [a,b]:p7){
      ++second_tests;U v=aff.reduce(s7[a]&s7[b]);v=std::min(v,v^w);
      if(v==std::min(f,f^w)||v==std::min(g,g^w)||v==std::min(f^g,f^g^w))
        second.emplace(v,std::make_pair(a,b));
    }
    for(const auto&[v,cd]:second){
      ++feasible_second_spaces;auto hs=gs;hs.push_back(v);auto s8=span(hs);
      Basis have=aff;assert(have.add(w));assert(have.add(v));
      U wanted=have.reduce(f);if(!wanted)wanted=have.reduce(g);assert(wanted);
      for(auto [a,b]:p8){
        ++third_tests;U z=have.reduce(s8[a]&s8[b]);
        if(z==wanted){
          std::cout<<"{\"v\":"<<vm<<",\"control\":"<<(control?"true":"false")<<",\"found\":true,\"first\":["<<ab.first<<","<<ab.second
            <<"],\"second\":["<<cd.first<<","<<cd.second<<"],\"third\":["<<a<<","<<b
            <<"],\"first_normalized\":"<<w<<",\"second_normalized\":"<<v
            <<",\"second_tests\":"<<second_tests<<",\"third_tests\":"<<third_tests<<"}\n";return 0;
        }
      }
    }
  }
  std::cout<<"{\"v\":"<<vm<<",\"control\":"<<(control?"true":"false")<<",\"found\":false,\"first_classes\":"<<first.size()
    <<",\"second_tests\":"<<second_tests<<",\"feasible_second_spaces\":"<<feasible_second_spaces
    <<",\"third_tests\":"<<third_tests<<"}\n";
}
