// Exhaust the output-subspace recurrence for unrestricted Boolean 3x3 matmul.
// Symmetries: row/column GL(3,2), and transpose with exchange of the inputs.
// This searches a sound lower-bound recurrence, NOT the space of circuits.
// c++ -std=c++17 -O3 three_by_three_lower.cpp -o /tmp/three-lower
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using Key = unsigned __int128;
struct Hash {
  size_t operator()(Key x) const {
    uint64_t z = uint64_t(x) ^ (uint64_t(x >> 64) * 0x9e3779b97f4a7c15ULL);
    z ^= z >> 30; z *= 0xbf58476d1ce4e5b9ULL;
    z ^= z >> 27; z *= 0x94d049bb133111ebULL; return z ^ (z >> 31);
  }
};
struct Space {
  std::array<uint16_t,9> rows{};
  int reduce(int x) const { for(int i=8;i>=0;--i) if(x&(1<<i)) x^=rows[i]; return x; }
  void add(int x) {
    x=reduce(x); if(!x) return; int p=31-__builtin_clz(unsigned(x));
    for(auto &r:rows) if(r&(1<<p)) r^=x; rows[p]=x;
  }
  int dim() const { int d=0; for(auto r:rows) d+=bool(r); return d; }
  Key key() const { Key k=0; for(int i=8;i>=0;--i) k=(k<<9)|rows[i]; return k; }
  static Space unpack(Key k) { Space s; for(auto &r:s.rows) {r=int(k&511); k>>=9;} return s; }
  std::vector<int> gens() const {std::vector<int> g; for(auto r:rows) if(r) g.push_back(r); return g;}
};
int maps[5][512];
Space transform(const Space&s,int g) {Space t; for(auto r:s.rows) if(r) t.add(maps[g][r]); return t;}
void init() {
  for(int x=0;x<512;++x) for(int g=0;g<5;++g) {
    int y=0;
    for(int i=0;i<3;++i) for(int j=0;j<3;++j) if(x&(1<<(3*i+j))) {
      if(g==0) y^=1<<(3*((i+1)%3)+j);
      if(g==1) {y^=1<<(3*i+j); if(i==1) y^=1<<j;}
      if(g==2) y^=1<<(3*i+(j+1)%3);
      if(g==3) {y^=1<<(3*i+j); if(j==1) y^=1<<(3*i);}
      if(g==4) y^=1<<(3*j+i);
    }
    maps[g][x]=y;
  }
}
struct Record {Space space; int cost=-1,choice=0; size_t orbit=0; std::vector<int> children;};
std::unordered_map<Key,int,Hash> ids;
std::vector<Record> records;
int identify(const Space&s) {
  auto it=ids.find(s.key()); if(it!=ids.end()) return it->second;
  int id=int(records.size()); records.push_back({s});
  std::vector<Key> todo{s.key()}; ids.emplace(s.key(),id);
  for(size_t i=0;i<todo.size();++i) {
    Space a=Space::unpack(todo[i]);
    for(int g=0;g<5;++g) {
      Key k=transform(a,g).key();
      auto p=ids.emplace(k,id); if(p.second) todo.push_back(k); else assert(p.first->second==id);
    }
  }
  records[id].orbit=todo.size();
  return id;
}
Space hyper(const Space&s,int normal) {
  auto b=s.gens(); int p=__builtin_ctz(unsigned(normal)); Space h;
  for(int i=0;i<int(b.size());++i) if(i!=p) h.add(b[i]^((normal&(1<<i))?b[p]:0));
  return h;
}
// q_M(A,B)=sum M_ij A_ik B_kj. Row/column supports repeated at each k.
struct Supports {Space left,right,leftKernel;};
int act(int mask,int a) {
  int b=0;
  for(int i=0;i<3;++i) for(int j=0;j<3;++j) if(mask&(1<<(3*i+j)))
    for(int k=0;k<3;++k) if(a&(1<<(3*i+k))) b^=1<<(3*k+j);
  return b;
}
Supports support(const Space&s) {
  Supports t;
  for(int m:s.gens()) {
    for(int i=0;i<9;++i) t.right.add(act(m,1<<i));
    for(int j=0;j<9;++j) {
      int a=0; for(int i=0;i<9;++i) if(act(m,1<<i)&(1<<j)) a|=1<<i;
      t.left.add(a);
    }
  }
  for(int a=1;a<512;++a) {
    bool ok=true; for(int r:t.left.rows) if(__builtin_parity(unsigned(a&r))) {ok=false;break;}
    if(ok) t.leftKernel.add(a);
  }
  return t;
}
int gain(const Space&s,const Space&h) {
  auto a=support(s),b=support(h); int f=0;
  for(int r:s.rows) if(h.reduce(r)) {f=r;break;}
  assert(f); Space cross;
  for(int x:b.leftKernel.rows) if(x) cross.add(b.right.reduce(act(f,x)));
  return a.left.dim()-b.left.dim()+a.right.dim()-b.right.dim()-cross.dim();
}
int solve(int id) {
  if(records[id].cost>=0) return records[id].cost;
  Space s=records[id].space; int d=s.dim(),best=0,choice=0,minimum=100;
  std::vector<int> children;
  for(int h=1;h<(1<<d);++h) {
    Space child=hyper(s,h); int cid=identify(child); children.push_back(cid);
    int c=solve(cid); minimum=std::min(minimum,c); int b=c+gain(s,child);
    if(b>best) {best=b;choice=h;}
  }
  if(d && minimum+1>best) {best=minimum+1;choice=-1;}
  records[id].cost=best; records[id].choice=choice; records[id].children=children;
  std::cerr<<"orbit "<<id<<" dim "<<d<<" lower "<<best<<" spaces "<<ids.size()<<"\n";
  return best;
}
void basis(std::ostream&o,const Space&s) {o<<'[';bool first=true;for(int x:s.gens()){if(!first)o<<',';first=false;o<<x;}o<<']';}
int main(int argc,char**argv) {
  init(); ids.reserve(8500000); records.reserve(1024);
  Space full; for(int i=0;i<9;++i) full.add(1<<i);
  int root=identify(full),cost=solve(root);
  std::cout<<"full_lower="<<cost<<" orbits="<<records.size()<<" subspaces="<<ids.size()<<"\n";
  std::array<int,32> hist{};
  for(int h=1;h<512;++h) ++hist[records[identify(hyper(full,h))].cost];
  for(int c=0;c<32;++c) if(hist[c]) std::cout<<"hyperplane_lower="<<c<<" count="<<hist[c]<<"\n";
  if(argc==2) {
    std::ofstream o(argv[1]); o<<"{\"model\":\"unrestricted Boolean XOR-AND\",\"root\":0,\"records\":[\n";
    for(size_t i=0;i<records.size();++i) {
      if(i)o<<",\n"; auto&r=records[i];
      o<<"{\"basis\":";basis(o,r.space);o<<",\"bound\":"<<r.cost<<",\"choice\":"<<r.choice<<",\"orbit_size\":"<<r.orbit<<",\"children\":[";
      for(size_t j=0;j<r.children.size();++j){if(j)o<<',';o<<r.children[j];}o<<"]}";
    }
    o<<"\n]}\n"; if(!o) return 2;
  }
}
