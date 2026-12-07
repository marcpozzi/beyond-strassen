// Exact search for a three-gate counterexample to a GENERIC quadratic-pair
// promise inequality on six inputs. This is not a search for twelve gates
// on eighteen inputs. For each fixed third operand, the required high part
// is a linear system in the coefficients of the other operand. Both output
// coefficients of the second gate and every quadratic output plane are tested.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error "Assertions must remain enabled."
#endif
using U=uint64_t;
struct Basis{
  std::array<U,64> p{};
  U reduce(U z)const{for(int i=63;i>=0;--i)if((z>>i&1)&&p[i])z^=p[i];return z;}
  void add(U z){z=reduce(z);if(z)p[63-__builtin_clzll(z)]=z;}
};
struct Solve{
  std::array<U,64> p{};
  std::array<unsigned,64> labels{};
  std::vector<unsigned> kernel;
  void add(U z,unsigned a){for(int i=63;i>=0;--i)if(z>>i&1){if(p[i]){z^=p[i];a^=labels[i];}else{p[i]=z;labels[i]=a;return;}}assert(a);kernel.push_back(a);}
  bool solve(U z,unsigned &a)const{a=0;for(int i=63;i>=0;--i)if(z>>i&1){if(!p[i])return false;z^=p[i];a^=labels[i];}return true;}
};
std::vector<U> span(const std::vector<U>&g){std::vector<U>s(1u<<g.size());for(unsigned m=1;m<s.size();++m){unsigned i=__builtin_ctz(m);s[m]=s[m^(1u<<i)]^g[i];}return s;}
unsigned rank(std::array<unsigned,6> rows){unsigned r=0;for(int b=5;b>=0;--b){unsigned i=r;while(i<6&&!(rows[i]>>b&1))++i;if(i==6)continue;std::swap(rows[i],rows[r]);for(i=r+1;i<6;++i)if(rows[i]>>b&1)rows[i]^=rows[r];++r;}return r;}
int main(){
  std::array<U,6>x{};U one=0;unsigned points=0;
  for(unsigned z=0;z<64;++z)if((z&3)!=3){U bit=U(1)<<points++;one|=bit;for(unsigned i=0;i<6;++i)if(z>>i&1)x[i]|=bit;}
  assert(points==48);Basis aff;aff.add(one);for(U z:x)aff.add(z);Basis quad=aff;
  std::vector<U> terms;std::vector<std::pair<unsigned,unsigned>> edges;
  for(unsigned i=0;i<6;++i)for(unsigned j=i+1;j<6;++j)if(i||j!=1){terms.push_back(x[i]&x[j]);edges.emplace_back(i,j);quad.add(terms.back());}
  auto qspace=span(terms);std::unordered_map<U,unsigned> qrank;
  for(unsigned m=0;m<qspace.size();++m){std::array<unsigned,6>rows{};for(unsigned i=0;i<14;++i)if(m>>i&1){auto[a,b]=edges[i];rows[a]^=1u<<b;rows[b]^=1u<<a;}unsigned r=rank(rows);rows[0]^=2;rows[1]^=1;r=std::min(r,rank(rows));assert(qrank.emplace(aff.reduce(qspace[m]),r).second);}
  std::vector<U> inputs(x.begin(),x.end());auto initial=span(inputs);
  const std::array<std::pair<unsigned,unsigned>,3> first={{{1,4},{3,4},{4,8}}};
  for(unsigned orbit=0;orbit<first.size();++orbit){
    auto[a0,b0]=first[orbit];U w=aff.reduce(initial[a0]&initial[b0]);assert(w&&!quad.reduce(w));
    auto g7=inputs;g7.push_back(w);auto s7=span(g7);std::map<U,std::pair<unsigned,unsigned>> seconds;
    for(unsigned a=1;a<128;++a)for(unsigned b=a+1;b<128;++b)if(b<(a^b)){
      U z=aff.reduce(s7[a]&s7[b]);z=std::min(z,z^w);if(z)seconds.emplace(z,std::make_pair(a,b));
    }
    uint64_t solves=0,solutions=0,quadratic_returns=0;unsigned nonquadratic_seconds=0;
    for(const auto&[z,ab]:seconds){
      U hz=quad.reduce(z);if(hz)++nonquadratic_seconds;auto g8=g7;g8.push_back(z);auto s8=span(g8);
      for(unsigned a=1;a<256;++a){
        ++solves;Solve system;for(unsigned j=0;j<8;++j)system.add(quad.reduce(s8[a]&g8[j]),1u<<j);
        for(unsigned delta=0;delta<2;++delta){
        unsigned particular;if(!system.solve(delta?hz:0,particular))continue;
        std::vector<unsigned> coeffs{particular};for(unsigned k:system.kernel){unsigned n=coeffs.size();for(unsigned i=0;i<n;++i)coeffs.push_back(coeffs[i]^k);}
        for(unsigned b:coeffs){
          ++solutions;U q=aff.reduce((delta?z:0)^(s8[a]&s8[b]));auto it=qrank.find(q);assert(it!=qrank.end());
          if(!q||q==w)continue;++quadratic_returns;
          bool violation=false;unsigned target_r=1,target_offset=0;
          if(hz){violation=it->second+qrank.at(q^w)+2>12;}
          else{
            std::array<U,4> prefix={0,w,z,w^z};
            std::array<unsigned,4> pr{},qr{};
            for(unsigned i=0;i<4;++i){pr[i]=qrank.at(prefix[i]);qr[i]=qrank.at(q^prefix[i]);}
            assert(pr[1]+pr[2]+pr[3]<=8);
            for(unsigned r=1;r<4&&!violation;++r)for(unsigned off=0;off<4;++off)
              if(pr[r]+qr[off]+qr[off^r]>12){violation=true;target_r=r;target_offset=off;break;}
          }
          if(violation){
            std::cout<<"{\"found\":true,\"orbit\":"<<orbit<<",\"first\":["<<a0<<","<<b0<<"],\"second\":["<<ab.first<<","<<ab.second<<"],\"third\":["<<a<<","<<b<<"],\"second_readout_bit\":"<<delta<<",\"target_first\":"<<target_r<<",\"target_second\":"<<(4^target_offset^(delta?2:0))<<",\"first_function\":"<<w<<",\"second_function\":"<<z<<",\"quadratic_output\":"<<q<<"}\n";return 0;
          }
        }
        }
      }
    }
    std::cout<<"{\"found\":false,\"orbit\":"<<orbit<<",\"second_classes\":"<<seconds.size()<<",\"nonquadratic_second_classes\":"<<nonquadratic_seconds<<",\"linear_systems\":"<<solves<<",\"right_hand_sides\":"<<2*solves<<",\"solutions\":"<<solutions<<",\"nontrivial_quadratic_returns\":"<<quadratic_returns<<"}\n";
  }
}
