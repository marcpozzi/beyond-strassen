// Bounded random walk on depth-one quadratic Boolean decompositions.
// Operands are linear forms on 18 inputs; linear output corrections are free.
// All moves preserve sum (u wedge v) tensor w exactly over F_2.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
struct Term {uint32_t u,v,w;};
using Scheme=std::vector<Term>;
using Tensor=std::array<uint16_t,153>;
Tensor coefficients(const Scheme&s) {
  Tensor t{}; int pos=0;
  for(int i=0;i<18;++i) for(int j=i+1;j<18;++j,++pos)
    for(auto m:s) if((((m.u>>i)&(m.v>>j))^((m.u>>j)&(m.v>>i)))&1) t[pos]^=m.w;
  return t;
}
std::array<uint32_t,9> linear(const Scheme&s) {
  std::array<uint32_t,9> a{};
  for(auto m:s) for(int i=0;i<9;++i) if(m.w&(1<<i)) a[i]^=m.u&m.v;
  return a;
}
uint32_t common(const Term&a,const Term&b) {
  for(auto x:{a.u,a.v,a.u^a.v}) for(auto y:{b.u,b.v,b.u^b.v}) if(x&&x==y)return x;
  return 0;
}
void use_common(Term&t,uint32_t a) {if(t.u==a)return;if(t.v==a)std::swap(t.u,t.v);else t.u=a;}
uint64_t plane(Term t) {
  std::array<uint32_t,3> a{t.u,t.v,t.u^t.v};std::sort(a.begin(),a.end());
  return (uint64_t(a[0])<<32)|a[1];
}
bool reduce(Scheme&s) {
  bool changed=false,again=true;
  while(again) {
    again=false;
    for(size_t i=0;i<s.size();++i) {
      if(!s[i].w||!s[i].u||!s[i].v||s[i].u==s[i].v) {s.erase(s.begin()+i);changed=again=true;break;}
      for(size_t j=i+1;j<s.size();++j) {
        if(plane(s[i])==plane(s[j])) {s[i].w^=s[j].w;s.erase(s.begin()+j);changed=again=true;break;}
        if(s[i].w==s[j].w) if(auto a=common(s[i],s[j])) {
          use_common(s[i],a);use_common(s[j],a);s[i].v^=s[j].v;
          s.erase(s.begin()+j);changed=again=true;break;
        }
      }
      if(again)break;
    }
  }
  return changed;
}
int main(int argc,char**argv) {
  if(argc!=8&&argc!=9) {std::cerr<<"input output seed restarts steps cap stagnation [projection]\n";return 2;}
  bool projection=argc==9;
  auto project=[](int w) {int z=0,k=0;for(int j:{1,2,3,5,6,7})z|=((w>>j)&1)<<(k++);
    z|=(((w>>0)^(w>>4))&1)<<6;z|=(((w>>4)^(w>>8))&1)<<7;return z;};
  std::ifstream input(argv[1]);Scheme initial;Term t;
  while(input>>t.u>>t.v>>t.w)initial.push_back(t);
  assert(initial.size()==21);
  Tensor expected{};int p=0;
  for(int i=0;i<18;++i)for(int j=i+1;j<18;++j,++p)
    if(i<9&&j>=9&&i%3==(j-9)/3)expected[p]=1<<((i/3)*3+(j-9)%3);
  assert(coefficients(initial)==expected);
  if(projection) {for(auto &m:initial)m.w=project(m.w);for(auto &x:expected)x=project(x);reduce(initial);}
  uint32_t seed=std::stoul(argv[3]);int restarts=std::stoi(argv[4]),steps=std::stoi(argv[5]);
  int cap=std::stoi(argv[6]),stagnation=std::stoi(argv[7]);std::mt19937 rng(seed);
  Scheme best=initial;uint64_t tried=0,moves=0,bumps=0,checks=0,frozen=0;
  auto start=std::chrono::steady_clock::now();
  int goal=projection?16:20;
  for(int r=0;r<restarts&&int(best.size())>goal;++r) {
    Scheme s=initial;int stagnant=0;
    for(int step=0;step<steps&&int(best.size())>goal;++step) {
      if(stagnant>=20*stagnation&&int(s.size())>=cap) {++frozen;break;}
      ++tried;
      if(stagnant>=stagnation&&int(s.size())<cap) {
        int i=rng()%s.size(),j=rng()%s.size();
        if(i!=j) {
          if(rng()&1) {
            auto w=s[j].w;if(w!=s[i].w) {Term n=s[i];n.w^=w;s[i].w=w;s.push_back(n);++bumps;}
          } else {
            auto v=(rng()&1)?s[j].u:s[j].v;
            if(v&&v!=s[i].v) {Term n{s[i].u,v,s[i].w};s[i].v^=v;s.push_back(n);++bumps;}
          }
        }
        stagnant=0;
      }
      int i=rng()%s.size(),j=rng()%s.size();if(i==j)continue;
      bool moved=false;
      if(auto a=common(s[i],s[j])) {
        use_common(s[i],a);use_common(s[j],a);if(rng()&1)std::swap(i,j);
        s[i].v^=s[j].v;s[j].w^=s[i].w;moved=true;
      } else if(s[i].w==s[j].w) {
        if(rng()&1)std::swap(s[i].u,s[i].v);if(rng()&1)s[i].v^=s[i].u;
        if(rng()&1)std::swap(s[j].u,s[j].v);if(rng()&1)s[j].v^=s[j].u;
        s[i].v^=s[j].u;s[j].v^=s[i].u;moved=true;
      }
      if(moved) {++moves;bool reduced=reduce(s);if(reduced)stagnant=0;else ++stagnant;}
      else ++stagnant;
      if(step%4096==0||s.size()<best.size()) {assert(coefficients(s)==expected);++checks;}
      if(s.size()<best.size()) {best=s;std::cerr<<"best "<<best.size()<<" at "<<tried<<"\n";}
    }
    assert(coefficients(s)==expected);++checks;
  }
  assert(coefficients(best)==expected);++checks;
  double elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
  std::ofstream out(argv[2]);
  out<<"{\"projection\":"<<(projection?"true":"false")<<",\"seed\":"<<seed<<",\"restarts\":"<<restarts<<",\"steps_per_restart\":"<<steps
     <<",\"term_cap\":"<<cap<<",\"stagnation\":"<<stagnation<<",\"attempts\":"<<tried
     <<",\"moves\":"<<moves<<",\"bumps\":"<<bumps<<",\"frozen_restarts\":"<<frozen<<",\"exact_anf_checks\":"<<checks
     <<",\"elapsed_seconds\":"<<elapsed<<",\"best_gate_count\":"<<best.size()<<",\"gates\":[";
  for(size_t i=0;i<best.size();++i) {if(i)out<<',';out<<'['<<best[i].u<<','<<best[i].v<<','<<best[i].w<<']';}
  out<<"],\"output_affine_masks\":[";auto a=linear(best);
  for(int i=0;i<9;++i){if(i)out<<',';out<<a[i];}out<<"]}\n";
  std::cout<<"seed="<<seed<<" attempts="<<tried<<" best="<<best.size()<<" elapsed="<<elapsed<<"s\n";
}
