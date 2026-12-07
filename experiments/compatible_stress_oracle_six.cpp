// Exact six-of-eight public-state ORACLE stress test; may admit nonlinear public selectors.
// This is a small oracle lower bound, not the eighteen-variable promise13 theorem.
// Enumerates fixed circuit coefficients; A-only offsets are arbitrary selectors.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <chrono>
#include <algorithm>
#include <cassert>
#include <set>
#include <tuple>
struct Gate { int u,v; }; // v=0: line; otherwise canonical basis of a plane.
std::vector<Gate> gates(int dim) {
  std::vector<Gate> out;
  for(int u=1;u<(1<<dim);++u) out.push_back({u,0});
  for(int u=1;u<(1<<dim);++u) for(int v=u+1;v<(1<<dim);++v)
    if(v<(u^v)) out.push_back({u,v});
  return out;
}
struct State { std::array<uint8_t,3> gs; };
std::array<uint8_t,64> span(const State&s,int n) {
  std::array<uint8_t,64> t{};
  std::array<uint8_t,6> base{0xaa,0xcc,0xf0,s.gs[0],s.gs[1],s.gs[2]};
  for(int i=1;i<(1<<(3+n));++i) {
    int j=__builtin_ctz(unsigned(i));
    t[i]=t[i^(1<<j)] ^ base[j];
  }
  return t;
}
std::vector<State> extend(const std::vector<State>&states,Gate g,int n) {
  std::vector<State> out;
  for(auto s:states) {
    auto t=span(s,n); auto u=t[g.u],v=t[g.v];
    if(!g.v) { s.gs[n]=0;out.push_back(s);s.gs[n]=u;out.push_back(s); }
    else for(int b=0;b<4;++b) {s.gs[n]=(u&v)^((b&1)?u:0)^((b&2)?v:0);out.push_back(s);}
  }
  // Repeated program settings with the same normalized gates are equivalent.
  std::sort(out.begin(),out.end(),[](auto&a,auto&b){return a.gs<b.gs;});
  out.erase(std::unique(out.begin(),out.end(),[](auto&a,auto&b){return a.gs==b.gs;}),out.end());
  return out;
}
int positive_control(const std::vector<std::pair<int,int>>&wt,int rows,
                     const std::array<int,256>&linear) {
  std::array<uint8_t,8> raw{};
  for(int i=0;i<8;++i)raw[i]=((i&1)?0xaa:0)^((i&2)?0xcc:0)^((i&4)?0xf0:0);
  std::vector<std::pair<int,int>> planes;
  for(auto [w,t]:wt) {
    std::vector<int> plane;
    for(int u=1;u<8;++u)if(!__builtin_parity(unsigned(u&t)))plane.push_back(u);
    planes.push_back({plane[0],plane[1]});
  }
  std::set<int> reached;
  for(int p=0;p<(1<<(2*wt.size()));++p) {
    std::array<uint8_t,3> ys{};
    for(int i=0;i<int(wt.size());++i) {
      auto [a,b]=planes[i];uint8_t u=raw[a],v=raw[b];
      uint8_t f=(u&v)^((p>>(2*i)&1)?u:0)^((p>>(2*i+1)&1)?v:0);
      for(int r=0;r<rows;++r)if(wt[i].first>>r&1)ys[r]^=f;
    }
    int matrix=0;
    for(int r=0;r<rows;++r){assert(linear[ys[r]]>=0);matrix|=linear[ys[r]]<<(3*r);}
    reached.insert(matrix);
  }
  return int(reached.size());
}
int main(int argc,char**argv) {
  bool complete=argc>1 && std::string(argv[1])=="--complete";
  auto start=std::chrono::steady_clock::now();
  std::array<int,256> linear;linear.fill(-1);
  for(int a=0;a<8;++a)linear[((a&1)?0xaa:0)^((a&2)?0xcc:0)^((a&4)?0xf0:0)]=a;
  int control2=positive_control({{3,4},{1,2},{2,1},{1,6},{2,5}},2,linear);
  int control3=positive_control({{3,4},{5,2},{6,1},{1,6},{2,5},{4,3}},3,linear);
  assert(control2==64 && control3==512);
  std::cout<<"positive_control_2x3="<<control2<<" positive_control_3x3="<<control3<<"\n";
  auto G2=gates(4),G3=gates(5),G4=gates(6);
  std::vector<std::tuple<int,int,uint64_t>> required;
  for (int T=0;T<512;++T) {
    auto applyT=[&](int a){int b=0;for(int i=0;i<3;++i)b|=__builtin_parity(unsigned(((T>>(3*i))&7)&a))<<i;return b;};
    bool valid=true;for(int a=1;a<8;++a)if(!applyT(a)||applyT(a)==a)valid=false;
    if(!valid)continue;
    for(int c=0;c<8;++c){uint64_t req=0;for(int a=0;a<8;++a)req|=uint64_t(1)<<(8*a+(applyT(a)^c));required.emplace_back(T,c,req);}
  }
  std::cout<<"required_masks="<<required.size()<<"\n";
  uint64_t prefixes=0,scalar_universal=0,enough_states=0,tested=0,full=0;
  std::array<uint64_t,65> hist{}, coverage{};
  int maximum=0;
  for(Gate g1:std::vector<Gate>{{1,0},{1,2}}) {
    auto st1=extend({State{}},g1,0);
    for(auto g2:G2) {
      auto st2=extend(st1,g2,1);
      for(auto g3:G3) {
        ++prefixes;auto st3=extend(st2,g3,2);
        std::vector<std::array<uint8_t,64>> values;
        for(auto&s:st3)values.push_back(span(s,3));
        for(int s=1;s<8;++s) {
          std::array<int,8> counts{};
          std::vector<int> valid,first;
          for(int j=0;j<int(values.size());++j) {
            int a=linear[values[j][s<<3]];
            if(a>=0){++counts[a];valid.push_back(j);first.push_back(a);}
          }
          if(std::count_if(counts.begin(),counts.end(),[](int n){return n>0;})<6)continue;
          ++scalar_universal; ++hist[valid.size()];

          ++enough_states;
          if(!complete)continue;
          int pivot=1<<(31-__builtin_clz(unsigned(s)));
          for(auto g4:G4)for(int t=0;t<8;++t)if(!(t&pivot)){
            ++tested;uint64_t seen=0;
            for(int l=0;l<int(valid.size());++l){
              auto&tab=values[valid[l]];uint8_t u=tab[g4.u],v=tab[g4.v],z=tab[t<<3];
              if(!g4.v){
                for(uint8_t h:std::array<uint8_t,2>{z,uint8_t(z^u)})if(linear[h]>=0)seen|=uint64_t(1)<<(8*first[l]+linear[h]);
              }else{
                uint8_t h=(u&v)^z;
                for(int b=0;b<4;++b){uint8_t f=h^((b&1)?u:0)^((b&2)?v:0);if(linear[f]>=0)seen|=uint64_t(1)<<(8*first[l]+linear[f]);}
              }
            }
            int reached=__builtin_popcountll(seen);++coverage[reached];
            if(reached>maximum){maximum=reached;}
            for(auto [T,c,req]:required) if (__builtin_popcountll(seen&req)>=6) {
              std::cout<<"ORACLE_PAIR_FOUND "<<g1.u<<","<<g1.v<<" "<<g2.u<<","<<g2.v<<" "<<g3.u<<","<<g3.v<<" "<<g4.u<<","<<g4.v<<" outputs "<<s<<","<<t<<" T="<<T<<" offset="<<c<<" seen="<<seen<<"\n";return 0;
            }
            if(seen==UINT64_MAX){
              ++full;std::cout<<"FOUND "<<g1.u<<","<<g1.v<<" "<<g2.u<<","<<g2.v<<" "<<g3.u<<","<<g3.v<<" "<<g4.u<<","<<g4.v<<" outputs "<<s<<","<<t<<"\n";
            }
          }
        }
      }
    }
  }
  std::cout<<"prefixes="<<prefixes<<" scalar_universal="<<scalar_universal<<" enough_states="<<enough_states<<" final_candidates="<<tested<<" universal_four_gate="<<full<<"\n";
  std::cout<<"valid_states_hist=";for(int i=0;i<65;++i)if(hist[i])std::cout<<i<<":"<<hist[i]<<",";std::cout<<"\n";
  std::cout<<"maximum_coverage="<<maximum<<" coverage_hist=";for(int i=0;i<65;++i)if(coverage[i])std::cout<<i<<":"<<coverage[i]<<",";std::cout<<"\n";
  std::cout<<"complete="<<complete<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
