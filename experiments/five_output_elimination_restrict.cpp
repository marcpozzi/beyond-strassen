// Exact private-direction/last-gate recurrence on a specified input hyperplane
// of the five-output H5 projection. All intermediate circuit degrees allowed.
#include <array>
#include <vector>
#include <unordered_map>
#include <iostream>
#include <algorithm>
#include <cstdint>
#include <cassert>
struct Basis {std::array<unsigned,18> r{}; int d=0; unsigned reduce(unsigned x) const {for(int i=17;i>=0;--i)if(x>>i&1)x^=r[i];return x;} void add(unsigned x){x=reduce(x);if(!x)return;int p=31-__builtin_clz(x);for(auto&y:r)if(y>>p&1)y^=x;r[p]=x;++d;} std::vector<unsigned> gens() const {std::vector<unsigned>v;for(auto x:r)if(x)v.push_back(x);return v;}};
using Rows=std::array<unsigned,17>;
Rows polar[32];
unsigned coeff[5]={12,53,66,151,259};
int q(unsigned mask,unsigned x){unsigned A=x&511,B=x>>9;int z=0;for(int i=0;i<3;++i)for(int j=0;j<3;++j)if(mask>>(3*i+j)&1)for(int k=0;k<3;++k)z^=((A>>(3*i+k))&(B>>(3*k+j)))&1;return z;}
void init(unsigned normal){for(auto& rows:polar)rows.fill(0);int pivot=__builtin_ctz(normal);unsigned v[17];for(int i=0,j=0;i<18;++i)if(i!=pivot){v[j++]=(1u<<i)^((normal>>i&1)?1u<<pivot:0);}
for(int a=0;a<32;++a){unsigned m=0;for(int i=0;i<5;++i)if(a>>i&1)m^=coeff[i];for(int i=0;i<17;++i)for(int j=0;j<17;++j)polar[a][i]|=unsigned(q(m,v[i]^v[j])^q(m,v[i])^q(m,v[j]))<<j;}}
struct Out {std::array<unsigned char,8>r{};int d()const{int z=0;for(auto x:r)z+=!!x;return z;}unsigned red(unsigned x)const{for(int i=7;i>=0;--i)if(x>>i&1)x^=r[i];return x;}void add(unsigned x){x=red(x);if(!x)return;int p=31-__builtin_clz(x);for(auto&y:r)if(y>>p&1)y^=x;r[p]=x;}uint64_t key()const{uint64_t z=0;for(auto x:r)z=(z<<8)|x;return z;}std::vector<unsigned>gens()const{std::vector<unsigned>v;for(auto x:r)if(x)v.push_back(x);return v;}};
struct Bound {int cost;std::vector<unsigned>rad;};
std::unordered_map<uint64_t,Bound>cache;
std::vector<unsigned> radical(const Out&s){Basis constraints;for(unsigned m:s.r)if(m)for(auto r:polar[m]){constraints.add(r);if(constraints.d==17)return{};}std::vector<unsigned>v;for(int j=0;j<17;++j)if(!constraints.r[j]){unsigned x=1u<<j;for(int i=0;i<17;++i)if(constraints.r[i]>>j&1)x|=1u<<i;v.push_back(x);}return v;}
int pairing(unsigned m,unsigned a,unsigned b){int z=0;for(int i=0;i<17;++i)if(a>>i&1)z^=__builtin_parity(polar[m][i]&b);return z;}
const Bound& solve(const Out&s){auto it=cache.find(s.key());if(it!=cache.end())return it->second;Bound res{0,radical(s)};int mn=100;auto bs=s.gens();for(int h=1;h<(1<<bs.size());++h){Out child;int p=__builtin_ctz(unsigned(h));for(int i=0;i<int(bs.size());++i)if(i!=p)child.add(bs[i]^((h>>i&1)?bs[p]:0));const Bound&b=solve(child);mn=std::min(mn,b.cost);int gain=int(b.rad.size())-int(res.rad.size());if(gain){Basis r;for(unsigned x:b.rad){unsigned row=0;for(int j=0;j<int(b.rad.size());++j)row|=unsigned(pairing(bs[p],x,b.rad[j]))<<j;r.add(row);}assert(!(r.d&1));gain-=r.d/2;}res.cost=std::max(res.cost,b.cost+gain);}if(s.d())res.cost=std::max(res.cost,1+mn);return cache.emplace(s.key(),std::move(res)).first->second;}
int main(int argc,char**argv){
  cache.reserve(400);Out full;for(int i=0;i<5;++i)full.add(1<<i);
  auto run=[&](unsigned normal){assert(normal&&normal<(1u<<18));cache.clear();init(normal);std::cout<<"normal="<<normal<<" lower="<<solve(full).cost<<" spaces="<<cache.size()<<"\n";};
  if(argc>1){run(std::stoul(argv[1]));return 0;}
  unsigned normal;while(std::cin>>normal)run(normal);
}
