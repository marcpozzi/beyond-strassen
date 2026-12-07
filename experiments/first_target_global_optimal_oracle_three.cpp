// Exact three-private-variable, three-AND scalar oracle rigidity screen.
// Selectors may vary arbitrarily with the public input. This is finite evidence,
// not an unrestricted theorem in arbitrary dimension.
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

int main(){
 std::array<int,256> linear;linear.fill(-1);
 for(int a=0;a<8;++a)linear[((a&1)?0xaa:0)^((a&2)?0xcc:0)^((a&4)?0xf0:0)]=a;
 auto G2=gates(4),G3=gates(5);
 uint64_t universal=0,with_cubic=0,cubic_states=0,valid_states=0,variable_polar=0;
 for(Gate g1:std::vector<Gate>{{1,0},{1,2}}){auto st1=extend({State{}},g1,0);
  for(auto g2:G2){auto st2=extend(st1,g2,1);
   for(auto g3:G3){auto st3=extend(st2,g3,2);
    std::vector<std::array<uint8_t,64>> values;for(auto&s:st3)values.push_back(span(s,3));
    for(int mask=1;mask<8;++mask){unsigned covered=0;std::vector<unsigned>valid;
     for(unsigned i=0;i<values.size();++i){int a=linear[values[i][mask<<3]];if(a>=0){covered|=1u<<a;valid.push_back(i);}}
     if(covered!=255)continue;++universal;bool any=false;
     std::array<std::set<int>,3> polars;
     for(unsigned i:valid)for(int j=0;j<3;++j){unsigned t=st3[i].gs[j];for(int b=0;b<3;++b)for(int z=0;z<8;++z)if(z>>b&1)t^=((t>>(z^(1<<b)))&1)<<z;polars[j].insert(t&104);}
     if(polars[0].size()>1||polars[1].size()>1||polars[2].size()>1){++variable_polar;if(variable_polar<=5)std::cout<<"VARIABLE "<<g1.u<<","<<g1.v<<" "<<g2.u<<","<<g2.v<<" "<<g3.u<<","<<g3.v<<" out="<<mask<<" polar_sizes="<<polars[0].size()<<","<<polars[1].size()<<","<<polars[2].size()<<"\n";}
     for(unsigned i:valid){++valid_states;auto state=st3[i];bool cubic=false;
      for(auto g:state.gs)if(__builtin_parity(unsigned(g)))cubic=true;
      if(cubic){++cubic_states;any=true;std::cout<<"CUBIC "<<g1.u<<","<<g1.v<<" "<<g2.u<<","<<g2.v<<" "<<g3.u<<","<<g3.v<<" out="<<mask<<" gates="<<int(state.gs[0])<<","<<int(state.gs[1])<<","<<int(state.gs[2])<<" label="<<linear[values[i][mask<<3]]<<"\n";}
     }if(any)++with_cubic;
    }
   }
  }
 }
 std::cout<<"universal="<<universal<<" cubic_skeletons="<<with_cubic<<" cubic_states="<<cubic_states<<" variable_polar="<<variable_polar<<" valid_states="<<valid_states<<"\n";
}
